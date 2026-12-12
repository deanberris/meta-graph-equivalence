import MetaGraph.Rename

/-!
# Register allocation with reuse leaves the graph unchanged (issue #59)

`translate_rename` covers a compiler that renames locations one for one.
A real allocator does more: it puts two values in the same register when
the first is no longer needed. That is not a renaming, since the map from
values to locations is not injective.

Here a program is written over *values* and an allocation `a` sends each
value to a location. The allocation is checked by following which value
each location currently holds:

* `Alloc.Valid a p holder`: every source an instruction reads is the
  value its location currently holds, where writing a value to a location
  makes that location hold it (and so evicts whatever was there).

This is a condition on the program and the allocation alone. It is what a
correct allocator guarantees on straight-line code: no value is read after
its register has been given to another value.

* `translate_alloc`: under a valid allocation, the allocated program has
  the same graph as the value program, node for node.
* `translate_two_allocs`: so two valid allocations of one program, however
  different (one register per value, or aggressive reuse, or memory), give
  equal graphs. This is the statement behind comparing two compilers.

The Pia kernel `check_alloc` decides `Alloc.Valid` in one pass. Loops and
groups are not covered.
-/

namespace MetaGraph

variable {L Val Loc Loc' : Type*}

/-- The allocation `a` is valid for `p` when each location holds `holder`:
every source read is the value its location holds at that point. -/
def Alloc.Valid [DecidableEq Loc] (a : Val → Loc) :
    List (Instr L Val) → (Loc → Option Val) → Prop
  | [], _ => True
  | i :: p, holder =>
    (∀ v ∈ i.srcs, holder (a v) = some v) ∧
      Alloc.Valid a p (Function.update holder (a i.dst) (some i.dst))

/-- **A valid allocation does not change the graph.** `env` and `env'` give
the last writers before the program starts; they must agree on every value
that some location holds. -/
theorem translate_alloc [DecidableEq Val] [DecidableEq Loc] (a : Val → Loc)
    (p : List (Instr L Val)) :
    ∀ (holder : Loc → Option Val) (env : Val → Option ℕ) (env' : Loc → Option ℕ) (n : ℕ),
      Alloc.Valid a p holder →
      (∀ v, holder (a v) = some v → env' (a v) = env v) →
      translate (p.map (Instr.rename a)) env' n = translate p env n := by
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro holder env env' n hv h
    obtain ⟨hsrc, hrest⟩ := hv
    have hs : (i.srcs.map a).map env' = i.srcs.map env := by
      rw [List.map_map]
      exact List.map_congr_left fun v hmem => h v (hsrc v hmem)
    have hu : ∀ v, Function.update holder (a i.dst) (some i.dst) (a v) = some v →
        Function.update env' (a i.dst) (some n) (a v) = Function.update env i.dst (some n) v := by
      intro v hh
      by_cases hl : a v = a i.dst
      · rw [hl, Function.update_self] at hh
        have hvd : v = i.dst := (Option.some.inj hh).symm
        subst hvd
        simp
      · rw [Function.update_of_ne hl] at hh
        have hne : v ≠ i.dst := fun e => hl (congrArg a e)
        rw [Function.update_of_ne hl, Function.update_of_ne hne]
        exact h v hh
    show (i.lab, (i.srcs.map a).map env') ::
        translate (p.map (Instr.rename a)) (Function.update env' (a i.dst) (some n)) (n + 1) = _
    rw [hs, ih _ _ _ _ hrest hu]
    rfl

/-- From the start of a program: no location holds anything yet. -/
theorem translate_alloc_start [DecidableEq Val] [DecidableEq Loc] (a : Val → Loc)
    (p : List (Instr L Val)) (hv : Alloc.Valid a p fun _ => none) :
    translate (p.map (Instr.rename a)) (fun _ => none) 0 = translate p (fun _ => none) 0 :=
  translate_alloc a p _ _ _ 0 hv fun _ hh => by simp at hh

/-- **Two valid allocations give the same graph.** -/
theorem translate_two_allocs [DecidableEq Val] [DecidableEq Loc] [DecidableEq Loc']
    (a : Val → Loc) (b : Val → Loc') (p : List (Instr L Val))
    (ha : Alloc.Valid a p fun _ => none) (hb : Alloc.Valid b p fun _ => none) :
    translate (p.map (Instr.rename a)) (fun _ => none) 0 =
      translate (p.map (Instr.rename b)) (fun _ => none) 0 :=
  (translate_alloc_start a p ha).trans (translate_alloc_start b p hb).symm

end MetaGraph
