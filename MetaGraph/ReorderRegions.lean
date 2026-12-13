import MetaGraph.Reorder
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Reordering inside loops and groups (issue #68)

`MetaGraph/Reorder.lean` covers straight-line code. Here the program has
regions: loops and groups, each an entry node and an exit node, as in
`bench/regions.py` and `MetaGraph/AllocLoops.lean`.

In a numbered graph, swapping two instructions inside a loop body moves
more than two nodes: the `carry` nodes made at first reads and the `latch`
nodes at the loop end change places too. So this file names nodes instead
of numbering them. Every token of the program carries a tag, and a node is
named after what produced it:

* `instr t`: the instruction with tag `t`;
* `entry t`, `exit t`: the two ends of the region opened by the token `t`;
* `carry t r`, `latch t r`: the carried value of location `r` in the loop
  `t`, and its latch.

A graph is then a multiset of named nodes (`name, label, operands`), and an
isomorphism that respects names is equality of multisets.

* `runN` is the translation, with a stack of open regions. A group is a
  region that is not a loop: no carries. The exit of a region takes its
  operands from `Syn.sinks`, a function of the multiset of the region's
  nodes; since it is given a multiset, the order the members were emitted
  in cannot matter, which is the commutative exit node.
* `Reorder`: adjacent independent instructions are swapped, anywhere in the
  program (at top level, inside a loop body at any depth, or among the
  members of a group), and an instruction is moved across a whole block of
  loops and groups whose instructions are all independent of it.
* `reorder_graphN`: the graphs are equal, node for node by name.

Not covered: swapping two whole regions with each other (two loops, or two
group members that are loops); the correspondence between this named
translation and the numbered one of `AllocLoops.lean` (they are separate
definitions).
-/

namespace MetaGraph.Named

open MetaGraph

variable {T L Loc : Type*}

/-- What produced a node. -/
inductive Name (T Loc : Type*) where
  | instr (t : T)
  | entry (t : T)
  | carry (t : T) (r : Loc)
  | latch (t : T) (r : Loc)
  | exit (t : T)
  | start
  | fin
  deriving DecidableEq

/-- A named node: name, label, operands. -/
abbrev NNode (T L Loc : Type*) := Name T Loc × L × List (Option (Name T Loc))

/-- A token: a tagged instruction, the opening of a region (a loop when
`loop` is true, a group otherwise) with its label, or the end of a region. -/
inductive Tok (T L Loc : Type*) where
  | instr (t : T) (i : Instr L Loc)
  | openR (t : T) (loop : Bool) (c : L)
  | close

/-- Does the rest of the enclosing region (at nesting depth `d`) write `r`? -/
def writes [DecidableEq Loc] : List (Tok T L Loc) → ℕ → Loc → Bool
  | [], _, _ => false
  | .instr _ i :: p, d, r => decide (i.dst = r) || writes p d r
  | .openR _ _ _ :: p, d, r => writes p (d + 1) r
  | .close :: _, 0, _ => false
  | .close :: p, d + 1, r => writes p d r

/-- An open region. -/
structure Fr (T Loc : Type*) where
  tag : Option T
  loop : Bool
  W : Loc → Bool

def Fr.ent (f : Fr T Loc) : Name T Loc :=
  match f.tag with
  | some t => .entry t
  | none => .start

def Fr.cy (f : Fr T Loc) (r : Loc) : Name T Loc :=
  match f.tag with
  | some t => .carry t r
  | none => .start

def Fr.lt (f : Fr T Loc) (r : Loc) : Name T Loc :=
  match f.tag with
  | some t => .latch t r
  | none => .start

def Fr.ex (f : Fr T Loc) : Name T Loc :=
  match f.tag with
  | some t => .exit t
  | none => .fin

/-- The state: for each location and each depth of the stack, the current
definition; the carried locations per depth with the value before the loop;
the nodes emitted in each open region. -/
@[ext]
structure St (T L Loc : Type*) [DecidableEq T] [DecidableEq Loc] where
  loc : Loc → ℕ → Option (Name T Loc)
  carried : Finset (ℕ × Loc × Option (Name T Loc))
  members : ℕ → Multiset (NNode T L Loc)

variable [DecidableEq T] [DecidableEq Loc]

/-- The definition of `r` seen from the top of the stack, as a function of
`r`'s column alone: the result, the new column, and the new carries. -/
def lookCol (r : Loc) : List (Fr T Loc) → (ℕ → Option (Name T Loc)) →
    Option (Name T Loc) × (ℕ → Option (Name T Loc)) × Finset (ℕ × Option (Name T Loc))
  | [], col => (none, col, ∅)
  | f :: fs, col =>
    match col fs.length with
    | some x => (some x, col, ∅)
    | none =>
      if f.loop && f.W r then
        (some (f.cy r), Function.update (lookCol r fs col).2.1 fs.length (some (f.cy r)),
          insert (fs.length, (lookCol r fs col).1) (lookCol r fs col).2.2)
      else lookCol r fs col

theorem lookCol_ge (r : Loc) : ∀ (s : List (Fr T Loc)) (col : ℕ → Option (Name T Loc)) (k : ℕ),
    s.length ≤ k → (lookCol r s col).2.1 k = col k := by
  intro s
  induction s with
  | nil => intros; rfl
  | cons f fs ih =>
    intro col k hk
    have hk' : fs.length ≤ k := by simp at hk; omega
    have hne : k ≠ fs.length := by simp at hk; omega
    cases h : col fs.length with
    | some x => simp [lookCol, h]
    | none =>
      by_cases hc : (f.loop && f.W r) = true
      · simp [lookCol, h, hc, Function.update_of_ne hne, ih col k hk']
      · simp [lookCol, h, hc, ih col k hk']

/-- Looking a location up twice is the same as once. -/
theorem lookCol_idem (r : Loc) : ∀ (s : List (Fr T Loc)) (col : ℕ → Option (Name T Loc)),
    lookCol r s (lookCol r s col).2.1 = ((lookCol r s col).1, (lookCol r s col).2.1, ∅) := by
  intro s
  induction s with
  | nil => intro col; rfl
  | cons f fs ih =>
    intro col
    cases h : col fs.length with
    | some x => simp [lookCol, h]
    | none =>
      by_cases hc : (f.loop && f.W r) = true
      · simp [lookCol, h, hc]
      · have hn : (lookCol r fs col).2.1 fs.length = none := by
          rw [lookCol_ge r fs col _ le_rfl]; exact h
        simp [lookCol, h, hc, hn, ih col]

/-- Look `r` up in the state. -/
def look (s : List (Fr T Loc)) (r : Loc) (σ : St T L Loc) : Option (Name T Loc) × St T L Loc :=
  ((lookCol r s (σ.loc r)).1,
    { σ with
      loc := Function.update σ.loc r (lookCol r s (σ.loc r)).2.1
      carried := σ.carried ∪ (lookCol r s (σ.loc r)).2.2.image fun p => (p.1, r, p.2) })

/-- `τ` does not disturb a lookup of `r`. -/
def Comm (s : List (Fr T Loc)) (r : Loc) (τ : St T L Loc → St T L Loc) : Prop :=
  ∀ σ, look s r (τ σ) = ((look s r σ).1, τ (look s r σ).2)

theorem comm_look (s : List (Fr T Loc)) (r r' : Loc) :
    Comm (L := L) s r' (fun σ => (look s r σ).2) := by
  intro σ
  by_cases h : r' = r
  · subst h
    simp only [look, Function.update_self, lookCol_idem, Function.update_idem,
      Finset.image_empty, Finset.union_empty]
  · have h' : r ≠ r' := fun e => h e.symm
    simp only [look, Function.update_of_ne h, Function.update_of_ne h']
    refine Prod.ext rfl (St.ext ?_ ?_ rfl)
    · dsimp only; exact Function.update_comm h' _ _ _
    · dsimp only; exact Finset.union_right_comm _ _ _

/-- Record a write of `d` at depth `k`. -/
def put (d : Loc) (k : ℕ) (x : Name T Loc) (σ : St T L Loc) : St T L Loc :=
  { σ with loc := fun r k' => if r = d ∧ k' = k then some x else σ.loc r k' }

/-- Emit a node in the region at depth `k`. -/
def emit (k : ℕ) (nd : NNode T L Loc) (σ : St T L Loc) : St T L Loc :=
  { σ with members := fun k' => if k' = k then σ.members k' + {nd} else σ.members k' }

theorem comm_put (s : List (Fr T Loc)) {r d : Loc} (h : r ≠ d) (k : ℕ) (x : Name T Loc) :
    Comm (L := L) s r (put d k x) := by
  intro σ
  have hcol : (put (L := L) d k x σ).loc r = σ.loc r := by
    funext k'; simp [put, h]
  simp only [look, hcol]
  refine Prod.ext rfl (St.ext ?_ rfl rfl)
  funext r0 k0
  by_cases h0 : r0 = r
  · subst h0; simp [put, h]
  · simp [put, Function.update_of_ne h0]

theorem comm_emit (s : List (Fr T Loc)) (r : Loc) (k : ℕ) (nd : NNode T L Loc) :
    Comm s r (emit k nd) := by
  intro σ; rfl

theorem Comm.comp {s : List (Fr T Loc)} {r : Loc} {τ τ' : St T L Loc → St T L Loc}
    (h : Comm s r τ) (h' : Comm s r τ') : Comm s r (τ ∘ τ') := by
  intro σ
  simp only [Function.comp, h (τ' σ), h' σ]

/-- Look up a list of sources, in order. -/
def looks (s : List (Fr T Loc)) : List Loc → St T L Loc →
    List (Option (Name T Loc)) × St T L Loc
  | [], σ => ([], σ)
  | r :: rs, σ => ((look s r σ).1 :: (looks s rs (look s r σ).2).1, (looks s rs (look s r σ).2).2)

theorem looks_comm (s : List (Fr T Loc)) (τ : St T L Loc → St T L Loc) :
    ∀ rs : List Loc, (∀ r ∈ rs, Comm s r τ) →
      ∀ σ, looks s rs (τ σ) = ((looks s rs σ).1, τ (looks s rs σ).2) := by
  intro rs
  induction rs with
  | nil => intro _ σ; rfl
  | cons r rs ih =>
    intro h σ
    have hr := h r (List.mem_cons_self ..)
    have ih' := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    simp only [looks, hr σ, ih' (look s r σ).2]

theorem comm_looks (s : List (Fr T Loc)) (r : Loc) :
    ∀ rs : List Loc, Comm (L := L) s r (fun σ => (looks s rs σ).2) := by
  intro rs
  induction rs with
  | nil => intro σ; rfl
  | cons r' rs ih =>
    have : (fun σ : St T L Loc => (looks s (r' :: rs) σ).2) =
        (fun σ => (looks s rs σ).2) ∘ (fun σ => (look s r' σ).2) := rfl
    rw [this]
    exact ih.comp (comm_look s r' r)

/-- The entry of the innermost open region. -/
def top (s : List (Fr T Loc)) : Name T Loc :=
  match s with
  | f :: _ => f.ent
  | [] => .start

/-- One instruction: look up the sources, record the write, emit the node. -/
def instrStep (s : List (Fr T Loc)) (t : T) (i : Instr L Loc) (σ : St T L Loc) : St T L Loc :=
  emit (s.length - 1) (.instr t, i.lab, some (top s) :: (looks s i.srcs σ).1)
    (put i.dst (s.length - 1) (.instr t) (looks s i.srcs σ).2)

/-- **Two independent instructions commute**, in any stack of open regions. -/
theorem instrStep_comm (s : List (Fr T Loc)) (t t' : T) {i j : Instr L Loc} (hI : Indep i j)
    (σ : St T L Loc) :
    instrStep s t' j (instrStep s t i σ) = instrStep s t i (instrStep s t' j σ) := by
  obtain ⟨hd, hij, hji⟩ := hI
  -- the step of `i` with its node fixed does not disturb the lookups of `j`
  have key : ∀ (a b : Instr L Loc) (nd : NNode T L Loc) (x : Name T Loc), a.dst ∉ b.srcs →
      ∀ σ, looks s b.srcs (emit (s.length - 1) nd (put a.dst (s.length - 1) x (looks s a.srcs σ).2)) =
        ((looks s b.srcs σ).1,
          emit (s.length - 1) nd (put a.dst (s.length - 1) x (looks s a.srcs (looks s b.srcs σ).2).2)) := by
    intro a b nd x hab σ
    have h1 := looks_comm s
      ((emit (s.length - 1) nd ∘ put a.dst (s.length - 1) x) ∘ fun σ => (looks s a.srcs σ).2) b.srcs
      (fun r hr => ((comm_emit s r _ nd).comp
        (comm_put s (fun e : r = a.dst => hab (e ▸ hr)) _ x)).comp (comm_looks s r a.srcs)) σ
    simpa [Function.comp] using h1
  have sw : ∀ σ : St T L Loc, (looks s i.srcs (looks s j.srcs σ).2).2 =
      (looks s j.srcs (looks s i.srcs σ).2).2 := by
    intro σ
    have := looks_comm s (fun σ => (looks s j.srcs σ).2) i.srcs
      (fun r _ => comm_looks s r j.srcs) σ
    rw [this]
  simp only [instrStep]
  rw [key i j _ _ hij σ, key j i _ _ hji σ, sw σ]
  refine St.ext ?_ rfl ?_
  · funext r k
    simp only [emit, put]
    by_cases h1 : r = j.dst ∧ k = s.length - 1
    · have h2 : ¬ (r = i.dst ∧ k = s.length - 1) := fun h => hd (h.1.symm.trans h1.1)
      simp [h1, Ne.symm hd]
    · simp [h1]
  · funext k
    simp only [emit, put]
    by_cases hk : k = s.length - 1
    · simp only [hk, ite_true]; rw [add_assoc, add_assoc, add_comm ({_} : Multiset _)]
    · simp [hk]

/-- The labels of the synthetic nodes, and the sinks of a region as a
function of the multiset of its nodes. -/
structure Syn (T L Loc : Type*) where
  carry : L
  latch : L
  exit : Bool → L
  start : L
  fin : L
  sinks : Multiset (NNode T L Loc) → Name T Loc → List (Option (Name T Loc))

/-- Close the region `f` at depth `d`: its carries and latches, its exit
node, and its definitions and nodes handed to the region around it. -/
def closeStep (S : Syn T L Loc) (f : Fr T Loc) (d : ℕ) (σ : St T L Loc) : St T L Loc :=
  let cs := (σ.carried.filter fun e => e.1 = d).val
  let inner := σ.members d +
    cs.map (fun e => ((f.cy e.2.1, S.carry, [some f.ent, e.2.2]) : NNode T L Loc)) +
    cs.map (fun e => ((f.lt e.2.1, S.latch, [some (f.cy e.2.1), σ.loc e.2.1 d]) : NNode T L Loc))
  { loc := fun r k =>
      if k = d then none
      else if k = d - 1 then (σ.loc r d).orElse fun _ => σ.loc r (d - 1)
      else σ.loc r k
    carried := σ.carried.filter fun e => e.1 ≠ d
    members := fun k =>
      if k = d then 0
      else if k = d - 1 then
        σ.members (d - 1) + inner + {(f.ex, S.exit f.loop, S.sinks inner f.ent)}
      else σ.members k }

/-- The translation, from a given stack and state. -/
def runN (S : Syn T L Loc) : List (Tok T L Loc) → List (Fr T Loc) → St T L Loc → St T L Loc
  | [], _, σ => σ
  | .instr t i :: p, s, σ => runN S p s (instrStep s t i σ)
  | .openR t lp c :: p, s, σ =>
    runN S p (⟨some t, lp, writes p 0⟩ :: s) (emit s.length (.entry t, c, [some (top s)]) σ)
  | .close :: p, f :: f2 :: s, σ => runN S p (f2 :: s) (closeStep S f (s.length + 1) σ)
  | .close :: p, [f], σ => runN S p [f] σ
  | .close :: p, [], σ => runN S p [] σ

/-! ## Moving an instruction across a whole region -/

/-- The columns of `cols` are empty from depth `n` up. -/
def Empty (cols : List Loc) (n : ℕ) (σ : St T L Loc) : Prop :=
  ∀ r ∈ cols, ∀ k, n ≤ k → σ.loc r k = none

/-- `τ` does not disturb a lookup of `r`, on states satisfying `P`. -/
def CommOn (P : St T L Loc → Prop) (s : List (Fr T Loc)) (r : Loc)
    (τ : St T L Loc → St T L Loc) : Prop :=
  ∀ σ, P σ → look s r (τ σ) = ((look s r σ).1, τ (look s r σ).2)

theorem Comm.on {s : List (Fr T Loc)} {r : Loc} {τ : St T L Loc → St T L Loc}
    (h : Comm s r τ) (P : St T L Loc → Prop) : CommOn P s r τ := fun σ _ => h σ

theorem CommOn.comp {P : St T L Loc → Prop} {s : List (Fr T Loc)} {r : Loc}
    {τ τ' : St T L Loc → St T L Loc} (h : CommOn P s r τ) (h' : CommOn P s r τ')
    (hP : ∀ σ, P σ → P (τ' σ)) : CommOn P s r (τ ∘ τ') := by
  intro σ hσ
  simp only [Function.comp, h (τ' σ) (hP σ hσ), h' σ hσ]

theorem looks_commOn (P : St T L Loc → Prop) (s : List (Fr T Loc))
    (τ : St T L Loc → St T L Loc) :
    ∀ rs : List Loc, (∀ r ∈ rs, ∀ σ, P σ → P (look s r σ).2) → (∀ r ∈ rs, CommOn P s r τ) →
      ∀ σ, P σ → looks s rs (τ σ) = ((looks s rs σ).1, τ (looks s rs σ).2) := by
  intro rs
  induction rs with
  | nil => intro _ _ σ _; rfl
  | cons r rs ih =>
    intro hP h σ hσ
    have hr := h r (List.mem_cons_self ..) σ hσ
    have ih' := ih (fun r' hr' => hP r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) (look s r σ).2
      (hP r (List.mem_cons_self ..) σ hσ)
    simp only [looks, hr, ih']

theorem looks_pres (P : St T L Loc → Prop) (s : List (Fr T Loc)) :
    ∀ rs : List Loc, (∀ r ∈ rs, ∀ σ, P σ → P (look s r σ).2) →
      ∀ σ, P σ → P (looks s rs σ).2 := by
  intro rs
  induction rs with
  | nil => intro _ σ h; exact h
  | cons r rs ih =>
    intro hP σ hσ
    exact ih (fun r' hr' => hP r' (List.mem_cons_of_mem _ hr')) _
      (hP r (List.mem_cons_self ..) σ hσ)

theorem commOn_looks (P : St T L Loc → Prop) (s s2 : List (Fr T Loc)) (r : Loc) :
    ∀ rs : List Loc, (∀ r' ∈ rs, ∀ σ, P σ → P (look s2 r' σ).2) →
      (∀ r' ∈ rs, CommOn P s r (fun σ => (look s2 r' σ).2)) →
      CommOn P s r (fun σ => (looks s2 rs σ).2) := by
  intro rs
  induction rs with
  | nil => intro _ _ σ _; rfl
  | cons r' rs ih =>
    intro hP h
    have : (fun σ : St T L Loc => (looks s2 (r' :: rs) σ).2) =
        (fun σ => (looks s2 rs σ).2) ∘ (fun σ => (look s2 r' σ).2) := rfl
    rw [this]
    exact (ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))).comp (h r' (List.mem_cons_self ..))
      (hP r' (List.mem_cons_self ..))

/-- Lookups of different locations commute, from any two stacks. -/
theorem look_look_ne (s s2 : List (Fr T Loc)) {r r' : Loc} (h : r' ≠ r) (σ : St T L Loc) :
    look s r' (look s2 r σ).2 = ((look s r' σ).1, (look s2 r (look s r' σ).2).2) := by
  have h' : r ≠ r' := fun e => h e.symm
  simp only [look, Function.update_of_ne h, Function.update_of_ne h']
  refine Prod.ext rfl (St.ext ?_ ?_ rfl)
  · dsimp only; exact Function.update_comm h' _ _ _
  · dsimp only; exact Finset.union_right_comm _ _ _

/-- Frames that do not write `r`, above a column that is empty there, are
invisible to a lookup of `r`. -/
theorem lookCol_ext (r : Loc) (s : List (Fr T Loc)) :
    ∀ (e : List (Fr T Loc)) (col : ℕ → Option (Name T Loc)), (∀ f ∈ e, f.W r = false) →
      (∀ k, s.length ≤ k → col k = none) → lookCol r (e ++ s) col = lookCol r s col := by
  intro e
  induction e with
  | nil => intros; rfl
  | cons f e ih =>
    intro col hW hE
    have hn : col (e ++ s).length = none := hE _ (by simp)
    have hf : f.W r = false := hW f (List.mem_cons_self ..)
    simp only [List.cons_append, lookCol, hn, hf, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ih col (fun g hg => hW g (List.mem_cons_of_mem _ hg)) hE

theorem look_ext (r : Loc) (s e : List (Fr T Loc)) (σ : St T L Loc)
    (hW : ∀ f ∈ e, f.W r = false) (hE : ∀ k, s.length ≤ k → σ.loc r k = none) :
    look (e ++ s) r σ = look s r σ := by
  simp only [look, lookCol_ext r s e (σ.loc r) hW hE]

theorem look_loc_ge (s : List (Fr T Loc)) (r : Loc) (σ : St T L Loc) (r0 : Loc) (k : ℕ)
    (hk : s.length ≤ k) : (look s r σ).2.loc r0 k = σ.loc r0 k := by
  by_cases h : r0 = r
  · subst h; simp [look, lookCol_ge r0 s _ k hk]
  · simp [look, Function.update_of_ne h]

theorem lookCol_fst_lt (r : Loc) : ∀ (s : List (Fr T Loc)) (col : ℕ → Option (Name T Loc)),
    ∀ p ∈ (lookCol r s col).2.2, p.1 < s.length := by
  intro s
  induction s with
  | nil => intro col p hp; simp [lookCol] at hp
  | cons f fs ih =>
    intro col p hp
    cases h : col fs.length with
    | some x => simp [lookCol, h] at hp
    | none =>
      by_cases hc : (f.loop && f.W r) = true
      · simp only [lookCol, h, hc, ite_true, Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · simp
        · have := ih col p hp; simp; omega
      · simp only [lookCol, h, hc] at hp
        have := ih col p hp; simp; omega

section move

variable (s : List (Fr T Loc)) (cols : List Loc)

theorem empty_look (r : Loc) (σ : St T L Loc) (h : Empty cols s.length σ) :
    Empty cols s.length (look s r σ).2 := fun r0 hr0 k hk => by
  rw [look_loc_ge s r σ r0 k hk]; exact h r0 hr0 k hk

theorem empty_look2 (e : List (Fr T Loc)) (hW : ∀ f ∈ e, ∀ r ∈ cols, f.W r = false) (r : Loc)
    (σ : St T L Loc) (h : Empty cols s.length σ) : Empty cols s.length (look (e ++ s) r σ).2 := by
  by_cases hr : r ∈ cols
  · rw [look_ext r s e σ (fun f hf => hW f hf r hr) (h r hr)]
    exact empty_look s cols r σ h
  · intro r0 hr0 k hk
    have hne : r0 ≠ r := fun e' => hr (e' ▸ hr0)
    simp only [look, Function.update_of_ne hne]
    exact h r0 hr0 k hk

theorem empty_put {d : Loc} {k : ℕ} (x : Name T Loc) (σ : St T L Loc)
    (hd : d ∉ cols ∨ k < s.length) (h : Empty cols s.length σ) :
    Empty cols s.length (put d k x σ) := by
  intro r hr k' hk'
  have : ¬ (r = d ∧ k' = k) := by
    rintro ⟨rfl, rfl⟩
    rcases hd with hd | hd
    · exact hd hr
    · omega
  simp only [put, this, ite_false]
  exact h r hr k' hk'

omit s in
theorem empty_emit (n k : ℕ) (nd : NNode T L Loc) (σ : St T L Loc) (h : Empty cols n σ) :
    Empty cols n (emit k nd σ) := h

/-- A lookup from `s` and a lookup of the same location from a taller
stack whose extra frames do not write it. -/
theorem commOn_look2_a (e : List (Fr T Loc)) (hW : ∀ f ∈ e, ∀ r ∈ cols, f.W r = false)
    (r r' : Loc) (hr : r ∈ cols ∨ r' ≠ r) :
    CommOn (L := L) (Empty cols s.length) s r' (fun σ => (look (e ++ s) r σ).2) := by
  intro σ hσ
  by_cases h : r' = r
  · subst h
    have hrc : r' ∈ cols := hr.resolve_right (fun h => h rfl)
    have h1 := look_ext r' s e σ (fun f hf => hW f hf r' hrc) (hσ r' hrc)
    have h2 := look_ext r' s e (look s r' σ).2 (fun f hf => hW f hf r' hrc)
      (empty_look s cols r' σ hσ r' hrc)
    simp only [h1, h2]
    exact comm_look s r' r' σ
  · exact look_look_ne s (e ++ s) h σ

theorem commOn_look2_b (e : List (Fr T Loc)) (hW : ∀ f ∈ e, ∀ r ∈ cols, f.W r = false)
    (r r' : Loc) (hr : r ∈ cols ∨ r' ≠ r) :
    CommOn (L := L) (Empty cols s.length) (e ++ s) r' (fun σ => (look s r σ).2) := by
  intro σ hσ
  by_cases h : r' = r
  · subst h
    have hrc : r' ∈ cols := hr.resolve_right (fun h => h rfl)
    have h1 := look_ext r' s e σ (fun f hf => hW f hf r' hrc) (hσ r' hrc)
    have h2 := look_ext r' s e (look s r' σ).2 (fun f hf => hW f hf r' hrc)
      (empty_look s cols r' σ hσ r' hrc)
    simp only [h1, h2]
    exact comm_look s r' r' σ
  · exact look_look_ne (e ++ s) s h σ

theorem emit_put_swap (k1 k2 : ℕ) (n1 n2 : NNode T L Loc) {d1 d2 : Loc} (hd : d1 ≠ d2)
    (x1 x2 : Name T Loc) (σ : St T L Loc) :
    emit k1 n1 (put d1 k1 x1 (emit k2 n2 (put d2 k2 x2 σ))) =
      emit k2 n2 (put d2 k2 x2 (emit k1 n1 (put d1 k1 x1 σ))) := by
  refine St.ext ?_ rfl ?_
  · funext r k
    simp only [emit, put]
    by_cases h1 : r = d1 ∧ k = k1
    · have h2 : ¬ (r = d2 ∧ k = k2) := fun h => hd (h1.1.symm.trans h.1)
      simp [h1, hd]
    · simp [h1]
  · funext k
    simp only [emit, put]
    split_ifs <;> first | rfl | exact add_right_comm _ _ _ | (exfalso; omega)

/-- **An instruction at `s` commutes with an independent instruction inside
regions opened above `s`** that do not write its locations. -/
theorem instrStep_comm2 (hs : s ≠ []) (e : List (Fr T Loc)) (t t' : T) {i j : Instr L Loc}
    (hI : Indep i j) (hW : ∀ f ∈ e, ∀ r ∈ j.dst :: j.srcs, f.W r = false) (σ : St T L Loc)
    (hσ : Empty (j.dst :: j.srcs) s.length σ) :
    instrStep (e ++ s) t' i (instrStep s t j σ) = instrStep s t j (instrStep (e ++ s) t' i σ) := by
  obtain ⟨hd, hij, hji⟩ := hI
  have hlt : s.length - 1 < s.length := by
    cases s with
    | nil => exact absurd rfl hs
    | cons => simp
  have q1 : ∀ (r : Loc) (σ : St T L Loc), Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (look s r σ).2 := fun r σ h => empty_look s _ r σ h
  have q2 : ∀ (r : Loc) (σ : St T L Loc), Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (look (e ++ s) r σ).2 := fun r σ h =>
    empty_look2 s _ e hW r σ h
  have pJ : ∀ σ : St T L Loc, Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (looks s j.srcs σ).2 := fun σ h =>
    looks_pres _ s j.srcs (fun r _ => q1 r) σ h
  have pI : ∀ σ : St T L Loc, Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (looks (e ++ s) i.srcs σ).2 := fun σ h =>
    looks_pres _ (e ++ s) i.srcs (fun r _ => q2 r) σ h
  have a2 : ∀ r ∈ j.srcs, ∀ r' : Loc,
      CommOn (L := L) (Empty (j.dst :: j.srcs) s.length) s r (fun σ => (look (e ++ s) r' σ).2) := by
    intro r hr r'
    by_cases hc : r = r'
    · subst hc
      exact commOn_look2_a s _ e hW r r (Or.inl (List.mem_cons_of_mem _ hr))
    · exact commOn_look2_a s _ e hW r' r (Or.inr hc)
  -- the lookups of `i` pass the step of `j`
  have keyI : ∀ (nd : NNode T L Loc) (x : Name T Loc) σ, Empty (j.dst :: j.srcs) s.length σ →
      looks (e ++ s) i.srcs (emit (s.length - 1) nd (put j.dst (s.length - 1) x (looks s j.srcs σ).2)) =
        ((looks (e ++ s) i.srcs σ).1, emit (s.length - 1) nd
          (put j.dst (s.length - 1) x (looks s j.srcs (looks (e ++ s) i.srcs σ).2).2)) := by
    intro nd x σ h
    have h1 := looks_commOn (Empty (j.dst :: j.srcs) s.length) (e ++ s)
      ((emit (s.length - 1) nd ∘ put j.dst (s.length - 1) x) ∘ fun σ => (looks s j.srcs σ).2)
      i.srcs (fun r _ => q2 r)
      (fun r hr => (((comm_emit (e ++ s) r _ nd).on _).comp
          ((comm_put (e ++ s) (fun e' : r = j.dst => hji (e' ▸ hr)) _ x).on _)
          (fun σ h => empty_put s _ x σ (Or.inr hlt) h)).comp
        (commOn_looks _ (e ++ s) s r j.srcs (fun r' _ => q1 r')
          (fun r' hr' => commOn_look2_b s _ e hW r' r (Or.inl (List.mem_cons_of_mem _ hr'))))
        pJ) σ h
    simpa [Function.comp] using h1
  -- the lookups of `j` pass the step of `i`
  have keyJ : ∀ (nd : NNode T L Loc) (x : Name T Loc) σ, Empty (j.dst :: j.srcs) s.length σ →
      looks s j.srcs (emit ((e ++ s).length - 1) nd
          (put i.dst ((e ++ s).length - 1) x (looks (e ++ s) i.srcs σ).2)) =
        ((looks s j.srcs σ).1, emit ((e ++ s).length - 1) nd
          (put i.dst ((e ++ s).length - 1) x (looks (e ++ s) i.srcs (looks s j.srcs σ).2).2)) := by
    intro nd x σ h
    have h1 := looks_commOn (Empty (j.dst :: j.srcs) s.length) s
      ((emit ((e ++ s).length - 1) nd ∘ put i.dst ((e ++ s).length - 1) x) ∘
        fun σ => (looks (e ++ s) i.srcs σ).2)
      j.srcs (fun r _ => q1 r)
      (fun r hr => (((comm_emit s r _ nd).on _).comp
          ((comm_put s (fun e' : r = i.dst => hij (e' ▸ hr)) _ x).on _)
          (fun σ h => empty_put s _ x σ
            (Or.inl (by
              simp only [List.mem_cons, not_or]
              exact ⟨hd, hij⟩)) h)).comp
        (commOn_looks _ s (e ++ s) r i.srcs (fun r' _ => q2 r') (fun r' _ => a2 r hr r'))
        pI) σ h
    simpa [Function.comp] using h1
  have sw : (looks s j.srcs (looks (e ++ s) i.srcs σ).2).2 =
      (looks (e ++ s) i.srcs (looks s j.srcs σ).2).2 := by
    have := looks_commOn (Empty (j.dst :: j.srcs) s.length) s
      (fun σ => (looks (e ++ s) i.srcs σ).2) j.srcs (fun r _ => q1 r)
      (fun r hr => commOn_looks _ s (e ++ s) r i.srcs (fun r' _ => q2 r')
        (fun r' _ => a2 r hr r')) σ hσ
    rw [this]
  simp only [instrStep]
  rw [keyI _ _ σ hσ, keyJ _ _ σ hσ, sw]
  exact emit_put_swap _ _ _ _ hd _ _ _

end move

/-- An instruction at `s` commutes with the closing of a region above `s`. -/
theorem closeStep_comm (S : Syn T L Loc) (s : List (Fr T Loc)) (hs : s ≠ []) (f : Fr T Loc)
    (d : ℕ) (hd : s.length ≤ d) (t : T) (j : Instr L Loc) (σ : St T L Loc)
    (hσ : Empty (j.dst :: j.srcs) s.length σ) :
    closeStep S f d (instrStep s t j σ) = instrStep s t j (closeStep S f d σ) := by
  have hpos : 0 < s.length := List.length_pos_of_ne_nil hs
  have hd1 : ¬ (d - 1 = d) := by omega
  have e1 : ¬ (d = s.length - 1) := by omega
  have q1 : ∀ (r : Loc) (σ : St T L Loc), Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (look s r σ).2 := fun r σ h => empty_look s _ r σ h
  have cP : ∀ σ : St T L Loc, Empty (j.dst :: j.srcs) s.length σ →
      Empty (j.dst :: j.srcs) s.length (looks s j.srcs σ).2 := fun σ h =>
    looks_pres _ s j.srcs (fun r _ => q1 r) σ h
  -- a lookup passes the close
  have cl : ∀ r ∈ j.srcs, CommOn (Empty (j.dst :: j.srcs) s.length) s r (closeStep S f d) := by
    intro r hr σ hσ
    have hrc : r ∈ j.dst :: j.srcs := List.mem_cons_of_mem _ hr
    have hcol : (closeStep S f d σ).loc r = σ.loc r := by
      funext k
      have h0 : σ.loc r d = none := hσ r hrc d hd
      by_cases hk : k = d
      · simp [closeStep, hk, h0]
      · by_cases hk' : k = d - 1
        · simp [closeStep, hk', hd1, h0]
        · simp [closeStep, hk, hk']
    have hge : ∀ k, s.length ≤ k → (lookCol r s (σ.loc r)).2.1 k = none := fun k hk => by
      rw [lookCol_ge r s _ k hk]; exact hσ r hrc k hk
    have hK : ∀ p ∈ (lookCol r s (σ.loc r)).2.2.image (fun p => (p.1, r, p.2)), p.1 ≠ d := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := lookCol_fst_lt r s _ q hq
      show q.1 ≠ d
      omega
    have hc1 : Finset.filter (fun e : ℕ × Loc × Option (Name T Loc) => e.1 = d)
        (σ.carried ∪ (lookCol r s (σ.loc r)).2.2.image (fun p => (p.1, r, p.2))) =
        Finset.filter (fun e => e.1 = d) σ.carried := by
      rw [Finset.filter_union, Finset.filter_false_of_mem hK, Finset.union_empty]
    have hc2 : Finset.filter (fun e : ℕ × Loc × Option (Name T Loc) => e.1 ≠ d)
        (σ.carried ∪ (lookCol r s (σ.loc r)).2.2.image (fun p => (p.1, r, p.2))) =
        Finset.filter (fun e => e.1 ≠ d) σ.carried ∪
          (lookCol r s (σ.loc r)).2.2.image (fun p => (p.1, r, p.2)) := by
      rw [Finset.filter_union, Finset.filter_true_of_mem hK]
    have hl : ∀ r0, Function.update σ.loc r (lookCol r s (σ.loc r)).2.1 r0 d = σ.loc r0 d := by
      intro r0
      by_cases h : r0 = r
      · subst h; simp [hge d hd, hσ r0 hrc d hd]
      · simp [Function.update_of_ne h]
    simp only [look, hcol]
    refine Prod.ext rfl (St.ext ?_ ?_ ?_)
    · funext r0 k
      by_cases h : r0 = r
      · subst h
        by_cases hk : k = d
        · simp [closeStep, hk, hge d hd]
        · by_cases hk' : k = d - 1
          · simp [closeStep, hk', hd1, hge d hd]
          · simp [closeStep, hk, hk']
      · simp [closeStep, Function.update_of_ne h]
    · simp only [closeStep, hc2]
    · simp only [closeStep, hc1, hl]
  have hlooks := looks_commOn _ s (closeStep S f d) j.srcs (fun r _ => q1 r) cl σ hσ
  have hX := cP σ hσ
  simp only [instrStep, hlooks]
  generalize (looks s j.srcs σ).2 = X at hX
  generalize (Name.instr t, j.lab, some (top s) :: (looks s j.srcs σ).1) = nd
  have h0 : X.loc j.dst d = none := hX j.dst (List.mem_cons_self ..) d hd
  refine St.ext ?_ rfl ?_
  · funext r k
    simp only [closeStep, emit, put]
    by_cases hk : k = d
    · subst hk; simp [e1]
    · by_cases hk' : k = d - 1
      · subst hk'
        by_cases hc : r = j.dst ∧ d - 1 = s.length - 1
        · obtain ⟨rfl, hc2⟩ := hc
          have e1' : ¬ (s.length - 1 = d) := fun h => e1 h.symm
          simp [hc2, e1, e1', h0]
        · simp [hc, e1]
      · simp [hk, hk']
  · funext k
    simp only [closeStep, emit, put]
    by_cases hk : k = d
    · subst hk; simp [e1]
    · by_cases hk' : k = d - 1
      · subst hk'
        by_cases hb : d - 1 = s.length - 1
        · simp only [hb, e1, hd1, and_false, ite_false, ite_true]
          simp only [← hb, hd1, ite_false, ite_true]
          abel
        · simp [hb, e1, hd1]
      · simp [hk, hk']

theorem empty_closeStep (S : Syn T L Loc) (cols : List Loc) (n : ℕ) (f : Fr T Loc) (d : ℕ)
    (σ : St T L Loc) (h : Empty cols n σ) (hd : n ≤ d) : Empty cols n (closeStep S f d σ) := by
  intro r hr k hk
  by_cases h1 : k = d
  · simp [closeStep, h1]
  · by_cases h2 : k = d - 1
    · simp [closeStep, h1, h2, h r hr d hd, h r hr (d - 1) (h2 ▸ hk)]
    · simp [closeStep, h1, h2, h r hr k hk]

/-- `B` closes exactly the `k` regions open above it, and no more. -/
def Bal : List (Tok T L Loc) → ℕ → Prop
  | [], k => k = 0
  | .instr _ _ :: B, k => Bal B k
  | .openR _ _ _ :: B, k => Bal B (k + 1)
  | .close :: _, 0 => False
  | .close :: B, k + 1 => Bal B k

omit [DecidableEq T] in
/-- The lookahead of a region that `B` closes does not see past `B`. -/
theorem writes_bal_congr (X Y : List (Tok T L Loc)) (r : Loc) :
    ∀ (B : List (Tok T L Loc)) (m k : ℕ), Bal B (m + k + 1) →
      writes (B ++ X) m r = writes (B ++ Y) m r := by
  intro B
  induction B with
  | nil => intro m k h; simp [Bal] at h
  | cons x B ih =>
    intro m k h
    cases x with
    | instr t i => simp only [List.cons_append, writes, ih m k h]
    | openR t lp c =>
      have h' : Bal B (m + 1 + k + 1) := by
        have : m + 1 + k + 1 = m + k + 1 + 1 := by omega
        rw [this]; exact h
      simp only [List.cons_append, writes, ih (m + 1) k h']
    | close =>
      cases m with
      | zero => simp only [List.cons_append, writes]
      | succ m =>
        have h' : Bal B (m + k + 1) := by
          have : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
          rw [this] at h; exact h
        simp only [List.cons_append, writes, ih m k h']

omit [DecidableEq T] in
theorem writes_bal_mem (X : List (Tok T L Loc)) (r : Loc) :
    ∀ (B : List (Tok T L Loc)) (m k : ℕ), Bal B (m + k + 1) → writes (B ++ X) m r = true →
      ∃ t i, Tok.instr t i ∈ B ∧ i.dst = r := by
  intro B
  induction B with
  | nil => intro m k h; simp [Bal] at h
  | cons x B ih =>
    intro m k h hw
    cases x with
    | instr t i =>
      simp only [List.cons_append, writes, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with hw | hw
      · exact ⟨t, i, List.mem_cons_self .., hw⟩
      · obtain ⟨t', i', hm, he⟩ := ih m k h hw
        exact ⟨t', i', List.mem_cons_of_mem _ hm, he⟩
    | openR t lp c =>
      have h' : Bal B (m + 1 + k + 1) := by
        have : m + 1 + k + 1 = m + k + 1 + 1 := by omega
        rw [this]; exact h
      obtain ⟨t', i', hm, he⟩ := ih (m + 1) k h' hw
      exact ⟨t', i', List.mem_cons_of_mem _ hm, he⟩
    | close =>
      cases m with
      | zero => simp [writes] at hw
      | succ m =>
        have h' : Bal B (m + k + 1) := by
          have : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
          rw [this] at h; exact h
        obtain ⟨t', i', hm, he⟩ := ih m k h' hw
        exact ⟨t', i', List.mem_cons_of_mem _ hm, he⟩

omit [DecidableEq T] in
/-- Past a balanced block the lookahead continues at the same depth. -/
theorem writes_bal_through (r : Loc) :
    ∀ (B : List (Tok T L Loc)) (d k : ℕ), Bal B k →
      ∃ w : Bool, ∀ Y : List (Tok T L Loc), writes (B ++ Y) (d + k) r = (w || writes Y d r) := by
  intro B
  induction B with
  | nil =>
    intro d k h
    simp only [Bal] at h; subst h
    exact ⟨false, fun Y => by simp⟩
  | cons x B ih =>
    intro d k h
    cases x with
    | instr t i =>
      obtain ⟨w, hw⟩ := ih d k h
      exact ⟨decide (i.dst = r) || w, fun Y => by
        simp only [List.cons_append, writes, hw Y, Bool.or_assoc]⟩
    | openR t lp c =>
      obtain ⟨w, hw⟩ := ih d (k + 1) h
      exact ⟨w, fun Y => by simp only [List.cons_append, writes]; exact hw Y⟩
    | close =>
      cases k with
      | zero => simp [Bal] at h
      | succ k =>
        obtain ⟨w, hw⟩ := ih d k h
        exact ⟨w, fun Y => by simp only [List.cons_append, writes]; exact hw Y⟩

/-- **An instruction moves across a whole block of regions** whose
instructions are all independent of it. -/
theorem runN_move (S : Syn T L Loc) (s : List (Fr T Loc)) (hs : s ≠ []) (t : T)
    (j : Instr L Loc) (p : List (Tok T L Loc)) :
    ∀ (B : List (Tok T L Loc)) (e : List (Fr T Loc)) (σ : St T L Loc), Bal B e.length →
      (∀ t' i, Tok.instr t' i ∈ B → Indep i j) →
      (∀ f ∈ e, ∀ r ∈ j.dst :: j.srcs, f.W r = false) →
      Empty (j.dst :: j.srcs) s.length σ →
      runN S (B ++ p) (e ++ s) (instrStep s t j σ) =
        runN S (B ++ Tok.instr t j :: p) (e ++ s) σ := by
  intro B
  induction B with
  | nil =>
    intro e σ hb _ _ _
    simp only [Bal] at hb
    have : e = [] := List.length_eq_zero_iff.mp hb
    subst this
    simp [runN]
  | cons x B ih =>
    intro e σ hb hI hW hσ
    have hI' : ∀ t' i, Tok.instr t' i ∈ B → Indep i j := fun t' i h =>
      hI t' i (List.mem_cons_of_mem _ h)
    cases x with
    | instr t' i =>
      have hi := hI t' i (List.mem_cons_self ..)
      simp only [List.cons_append, runN]
      rw [instrStep_comm2 s hs e t t' hi hW σ hσ]
      refine ih e _ hb hI' hW ?_
      -- the step of `i` keeps the columns of `j` empty above `s`
      have h1 : Empty (j.dst :: j.srcs) s.length (looks (e ++ s) i.srcs σ).2 :=
        looks_pres _ (e ++ s) i.srcs
          (fun r _ (σ : St T L Loc) h => empty_look2 s _ e hW r σ h) σ hσ
      exact empty_emit _ _ _ _ _ (empty_put s _ _ _
        (Or.inl (by
          simp only [List.mem_cons, not_or]
          exact ⟨hi.1, hi.2.1⟩)) h1)
    | openR t' lp c =>
      have hb' : Bal B (0 + e.length + 1) := by simpa [Bal] using hb
      have hw : writes (B ++ p) 0 = writes (B ++ Tok.instr t j :: p) 0 :=
        funext fun r => writes_bal_congr _ _ r B 0 e.length hb'
      have hfW : ∀ r ∈ j.dst :: j.srcs, writes (B ++ p) 0 r = false := by
        intro r hr
        by_contra hne
        have ht : writes (B ++ p) 0 r = true := by simpa using hne
        obtain ⟨t0, i0, hm, he⟩ := writes_bal_mem p r B 0 e.length hb' ht
        obtain ⟨h1, h2, -⟩ := hI' t0 i0 hm
        rw [List.mem_cons] at hr
        rcases hr with hr | hr
        · exact h1 (he.trans hr)
        · exact h2 (he ▸ hr)
      simp only [List.cons_append, runN]
      rw [← hw]
      have hcomm : emit (e ++ s).length (Name.entry t', c, [some (top (e ++ s))])
          (instrStep s t j σ) =
          instrStep s t j (emit (e ++ s).length (Name.entry t', c, [some (top (e ++ s))]) σ) := by
        have hl : ∀ rs (σ : St T L Loc) k nd, looks s rs (emit k nd σ) =
            ((looks s rs σ).1, emit k nd (looks s rs σ).2) := fun rs σ k nd =>
          looks_comm s (emit k nd) rs (fun r _ => comm_emit s r k nd) σ
        have hpos : 0 < s.length := List.length_pos_of_ne_nil hs
        simp only [instrStep, hl]
        refine St.ext rfl rfl ?_
        funext k
        simp only [emit, put, List.length_append]
        split_ifs <;> first | rfl | exact add_right_comm _ _ _ | (exfalso; omega)
      rw [hcomm]
      exact ih (⟨some t', lp, writes (B ++ p) 0⟩ :: e) _ (by simpa [Bal] using hb) hI'
        (fun f hf r hr => by
          rw [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hfW r hr
          · exact hW f hf r hr)
        (empty_emit _ _ _ _ _ hσ)
    | close =>
      cases e with
      | nil => simp [Bal] at hb
      | cons f e =>
        have hb' : Bal B e.length := by simpa [Bal] using hb
        have hW' : ∀ g ∈ e, ∀ r ∈ j.dst :: j.srcs, g.W r = false := fun g hg =>
          hW g (List.mem_cons_of_mem _ hg)
        cases hes : e ++ s with
        | nil => simp [hs] at hes
        | cons f2 rest =>
          have hd : s.length ≤ rest.length + 1 := by
            have := congrArg List.length hes
            simp at this; omega
          simp only [List.cons_append, hes, runN]
          rw [closeStep_comm S s hs f _ hd t j σ hσ]
          have := ih e (closeStep S f (rest.length + 1) σ) hb' hI' hW'
            (empty_closeStep S _ _ f _ σ hσ hd)
          rw [hes] at this
          exact this

omit [DecidableEq T] in
theorem writes_prefix (X Y : List (Tok T L Loc)) (h : ∀ d r, writes X d r = writes Y d r) :
    ∀ (q : List (Tok T L Loc)) (d : ℕ) (r : Loc), writes (q ++ X) d r = writes (q ++ Y) d r := by
  intro q
  induction q with
  | nil => intro d r; exact h d r
  | cons x q ih =>
    intro d r
    cases x with
    | instr t0 i0 => simp only [List.cons_append, writes, ih d r]
    | openR t0 lp c => simp only [List.cons_append, writes, ih (d + 1) r]
    | close =>
      cases d with
      | zero => simp only [List.cons_append, writes]
      | succ d => simp only [List.cons_append, writes, ih d r]

/-- The stack is not empty and every column is empty above it. -/
def Inv (s : List (Fr T Loc)) (σ : St T L Loc) : Prop :=
  s ≠ [] ∧ ∀ r k, s.length ≤ k → σ.loc r k = none

theorem looks_loc_ge (s : List (Fr T Loc)) :
    ∀ (rs : List Loc) (σ : St T L Loc) (r0 : Loc) (k : ℕ), s.length ≤ k →
      (looks s rs σ).2.loc r0 k = σ.loc r0 k := by
  intro rs
  induction rs with
  | nil => intros; rfl
  | cons r rs ih =>
    intro σ r0 k hk
    simp only [looks]
    rw [ih _ r0 k hk, look_loc_ge s r σ r0 k hk]

theorem Inv.instr {s : List (Fr T Loc)} {σ : St T L Loc} (h : Inv s σ) (t : T)
    (i : Instr L Loc) : Inv s (instrStep s t i σ) := by
  refine ⟨h.1, fun r k hk => ?_⟩
  have hlt : s.length - 1 < s.length := by
    cases s with
    | nil => exact absurd rfl h.1
    | cons => simp
  have : ¬ (r = i.dst ∧ k = s.length - 1) := fun h' => by omega
  simp only [instrStep, emit, put, this, if_false]
  rw [looks_loc_ge s i.srcs σ r k hk]
  exact h.2 r k hk

/-- A change that the translation cannot see from any reachable state can
be made anywhere in the program. -/
theorem runN_prefix (S : Syn T L Loc) (X Y : List (Tok T L Loc))
    (hw : ∀ d r, writes X d r = writes Y d r)
    (h : ∀ s σ, Inv s σ → runN S X s σ = runN S Y s σ) :
    ∀ (q : List (Tok T L Loc)) (s : List (Fr T Loc)) (σ : St T L Loc), Inv s σ →
      runN S (q ++ X) s σ = runN S (q ++ Y) s σ := by
  intro q
  induction q with
  | nil => intro s σ hi; exact h s σ hi
  | cons x q ih =>
    intro s σ hi
    cases x with
    | instr t0 i0 =>
      simp only [List.cons_append, runN]
      exact ih _ _ (hi.instr t0 i0)
    | openR t0 lp c =>
      have hw' : writes (q ++ X) 0 = writes (q ++ Y) 0 :=
        funext fun r => writes_prefix X Y hw q 0 r
      simp only [List.cons_append, runN, hw']
      exact ih _ _ ⟨by simp, fun r k hk => hi.2 r k (by simp at hk; omega)⟩
    | close =>
      match s, hi with
      | [], hi => exact absurd rfl hi.1
      | [f], hi => simp only [List.cons_append, runN]; exact ih _ _ hi
      | f :: f2 :: s, hi =>
        simp only [List.cons_append, runN]
        refine ih _ _ ⟨by simp, fun r k hk => ?_⟩
        have hk' : s.length + 1 ≤ k := by simpa using hk
        by_cases h1 : k = s.length + 1
        · simp [closeStep, h1]
        · have h2 : ¬ (k = s.length + 1 - 1) := by omega
          simp only [closeStep, h1, h2, if_false]
          exact hi.2 r k (by simp; omega)

/-- The outermost region and the state before the program. -/
def root : Fr T Loc := ⟨none, false, fun _ => false⟩

def init (S : Syn T L Loc) : St T L Loc :=
  { loc := fun _ _ => none
    carried := ∅
    members := fun k => if k = 0 then {(.start, S.start, [])} else 0 }

/-- The named graph of a program: every node, and the final node over the
sinks of the outermost region. -/
def graphN (S : Syn T L Loc) (p : List (Tok T L Loc)) : Multiset (NNode T L Loc) :=
  (runN S p [root] (init S)).members 0 +
    {(.fin, S.fin, S.sinks ((runN S p [root] (init S)).members 0) .start)}

/-- `p'` is `p` reordered: adjacent independent instructions are swapped,
at any nesting depth, and an instruction is moved across a whole block of
regions whose instructions are all independent of it, in either direction. -/
inductive Reorder : List (Tok T L Loc) → List (Tok T L Loc) → Prop
  | refl (p) : Reorder p p
  | swap (q) (t t') {i j} (p) (h : Indep i j) :
      Reorder (q ++ .instr t i :: .instr t' j :: p) (q ++ .instr t' j :: .instr t i :: p)
  | move (q) (t) (j) (B) (p) (hB : Bal B 0) (h : ∀ t' i, Tok.instr t' i ∈ B → Indep i j) :
      Reorder (q ++ .instr t j :: (B ++ p)) (q ++ (B ++ .instr t j :: p))
  | symm {p p'} : Reorder p p' → Reorder p' p
  | trans {p p' p''} : Reorder p p' → Reorder p' p'' → Reorder p p''

theorem inv_init (S : Syn T L Loc) : Inv [root] (init S) :=
  ⟨by simp, fun _ _ _ => rfl⟩

/-- **Reordering independent instructions inside loops and groups, and
across whole loops and groups, leaves the named graph unchanged.** -/
theorem reorder_graphN (S : Syn T L Loc) {p p' : List (Tok T L Loc)} (h : Reorder p p') :
    graphN S p = graphN S p' := by
  have key : ∀ {p p' : List (Tok T L Loc)}, Reorder p p' →
      runN S p [root] (init S) = runN S p' [root] (init S) := by
    intro p p' h
    induction h with
    | refl p => rfl
    | swap q t t' p hI =>
      refine runN_prefix S _ _ (fun d r => ?_) (fun s σ _ => ?_) q _ _ (inv_init S)
      · simp only [writes]; rw [Bool.or_left_comm]
      · simp only [runN]; rw [instrStep_comm s t t' hI σ]
    | move q t j B p hB hI =>
      refine runN_prefix S _ _ (fun d r => ?_) (fun s σ hi => ?_) q _ _ (inv_init S)
      · obtain ⟨w, hw⟩ := writes_bal_through r B d 0 hB
        have h1 := hw p
        have h2 := hw (Tok.instr t j :: p)
        simp only [Nat.add_zero] at h1 h2
        simp only [writes, h1, h2]
        rw [Bool.or_left_comm]
      · have := runN_move S s hi.1 t j p B [] σ hB hI (fun _ hf => by simp at hf)
          (fun r _ k hk => hi.2 r k hk)
        simpa [runN] using this
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  simp only [graphN, key h]

end MetaGraph.Named
