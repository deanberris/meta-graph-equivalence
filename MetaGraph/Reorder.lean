import MetaGraph.Rename
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Reordering independent instructions (issue #59)

Two instructions are independent when neither writes a location the other
reads or writes. A compiler, or a machine that runs them concurrently, may
emit them in either order. This file proves that the order does not matter
to the graph, for straight-line code and the translation of
`MetaGraph/Rename.lean`.

* `Reorder p p'`: `p'` is obtained from `p` by swapping adjacent independent
  instructions, any number of times. These are the orders in which the
  dependency graph of `p` can be traversed (stated here as the generated
  relation; that every topological order is reached this way is the
  standard fact about traces and is not proved here).
* `reorder_giso`: the graphs of `p` and `p'` are isomorphic. The
  isomorphism is explicit: a permutation of node numbers that carries each
  node, with its label and operand list, to a node of the other graph.
* `reorder_keys`: give every node its canonical label, the term it computes
  (`Term`, `keys`). The two graphs have the same canonical labels with the
  same multiplicities, so listing the nodes in the order of their canonical
  labels gives the same sequence for both programs.

Locations may be reused; the programs need not be in single-assignment
form.
-/

namespace MetaGraph

variable {L Loc : Type*}

/-- A node with its number. -/
abbrev INode (L : Type*) := ℕ × L × List (Option ℕ)

/-- `translate`, with each node carrying its number. -/
def translateI [DecidableEq Loc] :
    List (Instr L Loc) → (Loc → Option ℕ) → ℕ → List (INode L)
  | [], _, _ => []
  | i :: p, env, n =>
    (n, i.lab, i.srcs.map env) :: translateI p (Function.update env i.dst (some n)) (n + 1)

theorem translateI_snd [DecidableEq Loc] (p : List (Instr L Loc)) :
    ∀ (env : Loc → Option ℕ) (n : ℕ), (translateI p env n).map Prod.snd = translate p env n := by
  induction p with
  | nil => intros; rfl
  | cons i p ih => intro env n; simp [translateI, translate, ih]

/-- Renumber a node and its operands. -/
def act (σ : ℕ → ℕ) (x : INode L) : INode L := (σ x.1, x.2.1, x.2.2.map (Option.map σ))

/-- Two numbered graphs are isomorphic: a permutation of node numbers
carries the nodes of one, with labels and operand lists, onto the nodes of
the other. -/
def GIso (g g' : List (INode L)) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (g.map (act σ)).Perm g'

theorem GIso.refl (g : List (INode L)) : GIso g g :=
  ⟨Equiv.refl _, by
    have : (act (L := L) (Equiv.refl ℕ)) = id := by
      funext x; simp [act]
    rw [this, List.map_id]⟩

theorem GIso.trans {g g' g'' : List (INode L)} (h : GIso g g') (h' : GIso g' g'') :
    GIso g g'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨σ.trans τ, ?_⟩
  have : (act (L := L) (σ.trans τ)) = act τ ∘ act σ := by
    funext x; simp [act, Function.comp]
  rw [this, ← List.map_map]
  exact (hσ.map _).trans hτ

/-- Every node number in `env` is below `n`. -/
def Scoped (env : Loc → Option ℕ) (n : ℕ) : Prop := ∀ x k, env x = some k → k < n

theorem Scoped.update [DecidableEq Loc] {env : Loc → Option ℕ} {n : ℕ} (h : Scoped env n)
    (d : Loc) : Scoped (Function.update env d (some n)) (n + 1) := by
  intro x k hk
  by_cases hx : x = d
  · subst hx; simp at hk; omega
  · rw [Function.update_of_ne hx] at hk
    exact Nat.lt_succ_of_lt (h x k hk)

theorem map_env_fixed {env : Loc → Option ℕ} {n : ℕ} (h : Scoped env n) {σ : ℕ → ℕ}
    (hσ : ∀ k, k < n → σ k = k) (srcs : List Loc) :
    (srcs.map env).map (Option.map σ) = srcs.map env := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases hx : env x with
  | none => simp [hx]
  | some k => simp [hx, hσ k (h x k hx)]

theorem translateI_map [DecidableEq Loc] (σ : ℕ → ℕ) (p : List (Instr L Loc)) :
    ∀ (env : Loc → Option ℕ) (m : ℕ), (∀ k, m ≤ k → σ k = k) →
      translateI p (fun x => (env x).map σ) m = (translateI p env m).map (act σ) := by
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro env m hσ
    have hu : Function.update (fun x => (env x).map σ) i.dst (some m) =
        fun x => (Function.update env i.dst (some m) x).map σ := by
      funext x
      by_cases hx : x = i.dst
      · subst hx; simp [hσ m le_rfl]
      · simp [Function.update_of_ne hx]
    simp only [translateI, List.map_cons]
    rw [hu, ih _ (m + 1) fun k hk => hσ k (by omega)]
    simp [act, hσ m le_rfl, List.map_map, Function.comp]

/-- Neither instruction writes a location the other reads or writes. -/
def Indep (i j : Instr L Loc) : Prop :=
  i.dst ≠ j.dst ∧ i.dst ∉ j.srcs ∧ j.dst ∉ i.srcs

theorem map_update_of_not_mem [DecidableEq Loc] {α : Type*} (env : Loc → α) (d : Loc) (v : α)
    (srcs : List Loc) (h : d ∉ srcs) : srcs.map (Function.update env d v) = srcs.map env :=
  List.map_congr_left fun x hx => Function.update_of_ne (fun e : x = d => h (e ▸ hx)) _ _

theorem swap_head [DecidableEq Loc] {i j : Instr L Loc} (hI : Indep i j)
    (p : List (Instr L Loc)) (env : Loc → Option ℕ) (n : ℕ) (henv : Scoped env n) :
    ((translateI (i :: j :: p) env n).map (act (Equiv.swap n (n + 1)))).Perm
      (translateI (j :: i :: p) env n) := by
  obtain ⟨hd, hij, hji⟩ := hI
  have hfix : ∀ k, k < n → Equiv.swap n (n + 1) k = k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have henv2 : Function.update (Function.update env j.dst (some n)) i.dst (some (n + 1)) =
      fun x => (Function.update (Function.update env i.dst (some n)) j.dst (some (n + 1)) x).map
        (Equiv.swap n (n + 1)) := by
    funext x
    by_cases hxi : x = i.dst
    · subst hxi; simp [Function.update_of_ne hd]
    · by_cases hxj : x = j.dst
      · subst hxj; simp [Function.update_of_ne hxi]
      · simp only [Function.update_of_ne hxi, Function.update_of_ne hxj]
        cases hx : env x with
        | none => rfl
        | some k => simp [hfix k (henv x k hx)]
  simp only [translateI, List.map_cons]
  rw [map_update_of_not_mem _ _ _ _ hij, map_update_of_not_mem _ _ _ _ hji, henv2,
    translateI_map _ p _ (n + 1 + 1) fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  simp only [act, map_env_fixed henv hfix, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact List.Perm.swap _ _ _

theorem swap_ctx [DecidableEq Loc] {i j : Instr L Loc} (hI : Indep i j)
    (p : List (Instr L Loc)) :
    ∀ (q : List (Instr L Loc)) (env : Loc → Option ℕ) (n : ℕ), Scoped env n →
      ((translateI (q ++ i :: j :: p) env n).map
        (act (Equiv.swap (n + q.length) (n + q.length + 1)))).Perm
        (translateI (q ++ j :: i :: p) env n) := by
  intro q
  induction q with
  | nil => intro env n henv; simpa using swap_head hI p env n henv
  | cons a q ih =>
    intro env n henv
    have hlen : n + (a :: q).length = n + 1 + q.length := by simp; omega
    rw [hlen]
    have hfix : ∀ k, k < n + 1 → Equiv.swap (n + 1 + q.length) (n + 1 + q.length + 1) k = k :=
      fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp only [List.cons_append, translateI, List.map_cons]
    have hhead : act (Equiv.swap (n + 1 + q.length) (n + 1 + q.length + 1))
        (n, a.lab, a.srcs.map env) = (n, a.lab, a.srcs.map env) := by
      simp only [act, hfix n (by omega),
        map_env_fixed henv (fun k hk => hfix k (by omega))]
    rw [hhead]
    exact List.Perm.cons _ (ih _ (n + 1) (henv.update a.dst))

/-- `p'` is `p` with adjacent independent instructions swapped, repeatedly. -/
inductive Reorder : List (Instr L Loc) → List (Instr L Loc) → Prop
  | refl (p) : Reorder p p
  | swap (q) {i j} (p) (h : Indep i j) : Reorder (q ++ i :: j :: p) (q ++ j :: i :: p)
  | trans {p p' p''} : Reorder p p' → Reorder p' p'' → Reorder p p''

/-- **Reordering independent instructions gives an isomorphic graph.** -/
theorem reorder_giso [DecidableEq Loc] {p p' : List (Instr L Loc)} (h : Reorder p p') :
    GIso (translateI p (fun _ => none) 0) (translateI p' (fun _ => none) 0) := by
  induction h with
  | refl p => exact GIso.refl _
  | swap q p hI =>
    exact ⟨_, swap_ctx hI p q _ 0 (fun _ _ hk => by simp at hk)⟩
  | trans _ _ ih ih' => exact ih.trans ih'

/-! ## Canonical labels -/

/-- The term a node computes: its label over the terms of its operands. -/
inductive Term (L : Type*) where
  | node : L → List (Option (Term L)) → Term L

/-- The terms of the instructions of a program, in program order. -/
def terms [DecidableEq Loc] : List (Instr L Loc) → (Loc → Option (Term L)) → List (Term L)
  | [], _ => []
  | i :: p, env =>
    .node i.lab (i.srcs.map env) ::
      terms p (Function.update env i.dst (some (.node i.lab (i.srcs.map env))))

theorem reorder_terms [DecidableEq Loc] {p p' : List (Instr L Loc)} (h : Reorder p p') :
    ∀ env : Loc → Option (Term L), (terms p env).Perm (terms p' env) := by
  induction h with
  | refl p => intro env; exact List.Perm.refl _
  | @swap q i j p hI =>
    obtain ⟨hd, hij, hji⟩ := hI
    induction q with
    | nil =>
      intro env
      simp only [List.nil_append, terms]
      rw [map_update_of_not_mem _ _ _ _ hij, map_update_of_not_mem _ _ _ _ hji,
        Function.update_comm hd]
      exact List.Perm.swap _ _ _
    | cons a q ih => intro env; exact List.Perm.cons _ (ih _)
  | trans _ _ ih ih' => intro env; exact (ih env).trans (ih' env)

/-- The canonical labels of a graph whose operands point at earlier nodes:
node `k` gets its label over the canonical labels of its operands. -/
def keysAux : List (L × List (Option ℕ)) → List (Term L) → List (Term L)
  | [], acc => acc
  | nd :: g, acc => keysAux g (acc ++ [.node nd.1 (nd.2.map fun o => o.bind (acc[·]?))])

/-- The canonical labels of a graph, in node order. -/
def keys (g : List (L × List (Option ℕ))) : List (Term L) := keysAux g []

theorem keysAux_translate [DecidableEq Loc] (p : List (Instr L Loc)) :
    ∀ (env : Loc → Option ℕ) (acc : List (Term L)), Scoped env acc.length →
      keysAux (translate p env acc.length) acc =
        acc ++ terms p (fun x => (env x).bind (acc[·]?)) := by
  induction p with
  | nil => intro env acc _; simp [translate, keysAux, terms]
  | cons i p ih =>
    intro env acc henv
    have hstep : (fun x => (Function.update env i.dst (some acc.length) x).bind
          ((acc ++ [Term.node i.lab (i.srcs.map fun x => (env x).bind (acc[·]?))])[·]?)) =
        Function.update (fun x => (env x).bind (acc[·]?)) i.dst
          (some (Term.node i.lab (i.srcs.map fun x => (env x).bind (acc[·]?)))) := by
      funext x
      by_cases hx : x = i.dst
      · subst hx; simp
      · simp only [Function.update_of_ne hx]
        cases hk : env x with
        | none => rfl
        | some k => simp [List.getElem?_append_left (henv x k hk)]
    have hlen : acc.length + 1 =
        (acc ++ [Term.node i.lab (i.srcs.map fun x => (env x).bind (acc[·]?))]).length := by
      simp
    simp only [translate, keysAux, terms, List.map_map, Function.comp_def]
    rw [hlen, ih _ _ (by rw [← hlen]; exact henv.update i.dst), hstep]
    simp

/-- The canonical labels of a program's graph are the terms of its instructions. -/
theorem keys_translate [DecidableEq Loc] (p : List (Instr L Loc)) :
    keys (translate p (fun _ => none) 0) = terms p (fun _ => none) := by
  have h := keysAux_translate p (fun _ => none) ([] : List (Term L))
    (fun _ _ hk => by simp at hk)
  simpa [keys] using h

/-- **Reordering independent instructions permutes the canonical labels.** -/
theorem reorder_keys [DecidableEq Loc] {p p' : List (Instr L Loc)} (h : Reorder p p') :
    (keys (translate p (fun _ => none) 0)).Perm (keys (translate p' (fun _ => none) 0)) := by
  rw [keys_translate, keys_translate]
  exact reorder_terms h _

/-- The same canonical labels with the same multiplicities: any way of
listing the nodes in the order of their canonical labels gives the same
sequence for both programs. -/
theorem reorder_keys_multiset [DecidableEq Loc] {p p' : List (Instr L Loc)}
    (h : Reorder p p') :
    (keys (translate p (fun _ => none) 0) : Multiset (Term L)) =
      keys (translate p' (fun _ => none) 0) :=
  Multiset.coe_eq_coe.mpr (reorder_keys h)

end MetaGraph
