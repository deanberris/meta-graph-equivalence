import MetaGraph.Reorder
import Mathlib.Data.Finset.Image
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
  program: at top level, inside a loop body at any depth, or among the
  members of a group.
* `reorder_graphN`: the graphs are equal, node for node by name.

Not covered: swapping a whole loop or group with an independent
neighbour; the correspondence between this named translation and the
numbered one of `AllocLoops.lean` (they are separate definitions).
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

omit [DecidableEq T] in
theorem writes_swap (a b : Tok T L Loc) (ha : ∃ t i, a = .instr t i) (hb : ∃ t i, b = .instr t i)
    (p : List (Tok T L Loc)) :
    ∀ (q : List (Tok T L Loc)) (d : ℕ) (r : Loc),
      writes (q ++ a :: b :: p) d r = writes (q ++ b :: a :: p) d r := by
  obtain ⟨t, i, rfl⟩ := ha
  obtain ⟨t', j, rfl⟩ := hb
  intro q
  induction q with
  | nil => intro d r; simp only [List.nil_append, writes]; rw [Bool.or_left_comm]
  | cons x q ih =>
    intro d r
    cases x with
    | instr t0 i0 => simp only [List.cons_append, writes, ih d r]
    | openR t0 lp c => simp only [List.cons_append, writes, ih (d + 1) r]
    | close =>
      cases d with
      | zero => simp only [List.cons_append, writes]
      | succ d => simp only [List.cons_append, writes, ih d r]

/-- Swapping adjacent independent instructions anywhere in the program does
not change the result of the translation. -/
theorem runN_swap (S : Syn T L Loc) (t t' : T) {i j : Instr L Loc} (hI : Indep i j)
    (p : List (Tok T L Loc)) :
    ∀ (q : List (Tok T L Loc)) (s : List (Fr T Loc)) (σ : St T L Loc),
      runN S (q ++ .instr t i :: .instr t' j :: p) s σ =
        runN S (q ++ .instr t' j :: .instr t i :: p) s σ := by
  intro q
  induction q with
  | nil =>
    intro s σ
    simp only [List.nil_append, runN]
    rw [instrStep_comm s t t' hI σ]
  | cons x q ih =>
    intro s σ
    cases x with
    | instr t0 i0 => simp only [List.cons_append, runN, ih]
    | openR t0 lp c =>
      have hw : writes (q ++ Tok.instr t i :: Tok.instr t' j :: p) 0 =
          writes (q ++ Tok.instr t' j :: Tok.instr t i :: p) 0 :=
        funext fun r => writes_swap _ _ ⟨t, i, rfl⟩ ⟨t', j, rfl⟩ p q 0 r
      simp only [List.cons_append, runN, hw, ih]
    | close =>
      match s with
      | [] => simp only [List.cons_append, runN, ih]
      | [f] => simp only [List.cons_append, runN, ih]
      | f :: f2 :: s => simp only [List.cons_append, runN, ih]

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

/-- `p'` is `p` with adjacent independent instructions swapped, repeatedly,
at any nesting depth. -/
inductive Reorder : List (Tok T L Loc) → List (Tok T L Loc) → Prop
  | refl (p) : Reorder p p
  | swap (q) (t t') {i j} (p) (h : Indep i j) :
      Reorder (q ++ .instr t i :: .instr t' j :: p) (q ++ .instr t' j :: .instr t i :: p)
  | trans {p p' p''} : Reorder p p' → Reorder p' p'' → Reorder p p''

/-- **Reordering independent instructions inside loops and groups leaves
the named graph unchanged.** -/
theorem reorder_graphN (S : Syn T L Loc) {p p' : List (Tok T L Loc)} (h : Reorder p p') :
    graphN S p = graphN S p' := by
  induction h with
  | refl p => rfl
  | swap q t t' p hI => simp only [graphN, runN_swap S t t' hI p q]
  | trans _ _ ih ih' => exact ih.trans ih'

end MetaGraph.Named
