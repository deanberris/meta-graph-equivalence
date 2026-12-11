import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic

/-!
# The translation forgets location names (issue #59)

`bench/regions.py` turns a program over named locations into a graph whose
nodes are the instructions and whose operands are "the instruction that
last wrote this source". The claim behind comparing two compilers' output
is that this graph does not depend on which locations were used.

This file proves that claim for straight-line code (no loops, no groups).

* `translate p env n` is the graph of the program `p`: one node per
  instruction, in program order, numbered from `n`; a node carries the
  instruction's label and, for each source, the number of the instruction
  that last wrote it (`none` if nothing has).
* `translate_rename`: renaming the locations by an injective map gives
  the same graph, node for node. So two compilers that differ only in
  where they put values (registers or memory, reused or not, as long as
  the renaming is consistent) produce equal graphs.

Not covered: a compiler that reuses one location for two values is not a
renaming of one that does not; the graphs still agree, but that needs an
argument about liveness which is not formalised here. Loops and groups
are not covered either.
-/

namespace MetaGraph

variable {L Loc Loc' : Type*}

/-- An instruction: a label, the locations it reads, the location it writes. -/
structure Instr (L Loc : Type*) where
  lab : L
  srcs : List Loc
  dst : Loc

/-- The same instruction over renamed locations. -/
def Instr.rename (σ : Loc → Loc') (i : Instr L Loc) : Instr L Loc' :=
  ⟨i.lab, i.srcs.map σ, σ i.dst⟩

/-- The graph of a straight-line program. `env` gives the last writer of
each location so far; nodes are numbered from `n`. -/
def translate [DecidableEq Loc] :
    List (Instr L Loc) → (Loc → Option ℕ) → ℕ → List (L × List (Option ℕ))
  | [], _, _ => []
  | i :: p, env, n =>
    (i.lab, i.srcs.map env) :: translate p (Function.update env i.dst (some n)) (n + 1)

/-- **Renaming locations does not change the graph.** -/
theorem translate_rename [DecidableEq Loc] [DecidableEq Loc'] {σ : Loc → Loc'}
    (hσ : Function.Injective σ) (p : List (Instr L Loc)) :
    ∀ (env : Loc → Option ℕ) (env' : Loc' → Option ℕ) (n : ℕ),
      (∀ x, env' (σ x) = env x) →
      translate (p.map (Instr.rename σ)) env' n = translate p env n := by
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro env env' n h
    have hs : (i.srcs.map σ).map env' = i.srcs.map env := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => h x
    have hu : ∀ x, Function.update env' (σ i.dst) (some n) (σ x) =
        Function.update env i.dst (some n) x := by
      intro x
      by_cases hx : x = i.dst
      · subst hx; simp
      · rw [Function.update_of_ne hx, Function.update_of_ne (fun e => hx (hσ e))]
        exact h x
    show (i.lab, (i.srcs.map σ).map env') ::
        translate (p.map (Instr.rename σ)) (Function.update env' (σ i.dst) (some n)) (n + 1) = _
    rw [hs, ih _ _ _ hu]
    rfl

/-- From the start of a program: no location has been written yet. -/
theorem translate_rename_start [DecidableEq Loc] [DecidableEq Loc'] {σ : Loc → Loc'}
    (hσ : Function.Injective σ) (p : List (Instr L Loc)) :
    translate (p.map (Instr.rename σ)) (fun _ => none) 0 = translate p (fun _ => none) 0 :=
  translate_rename hσ p _ _ 0 fun _ => rfl

end MetaGraph
