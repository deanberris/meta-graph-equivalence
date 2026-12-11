import MetaGraph.Counterexample
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting (graded) bisimulation

A *counting bisimulation* strengthens bisimulation by requiring that, at each
related pair `(a, b)`, the successors of `a` and of `b` can be matched **one to
one** by `R`, i.e. there is a bijection `σ : succ a ≃ succ b` with
`R x (σ x)` for every successor `x`. Plain bisimulation only asks that the
matching be total in both directions (`forth`/`back`).

In meta-graph terms (`isCountingBisim_iff_isMetaClosed`): every meta-node in
`R` must have a *perfect matching* among its meta-out-edges into `R`, instead
of merely covering both projections.

Results:

* `IsCountingBisim.isBisim`: counting bisimulations are bisimulations.
* `IsCountingBisim.card_succ_eq`: related nodes have equal out-degree.
* `iso_iff_countingBisim_bijective`: isomorphism = counting bisimulation whose
  matching is a bijection (as for plain bisimulation).
* `Iso.countingBisimilar`: every isomorphism lies inside counting
  bisimilarity, so the counting fixpoint is still a sound filter for
  isomorphism, and it is a stronger one:
* `Counterexample.counting_strictly_finer`: bisimilar but not counting
  bisimilar (a self-loop vs a node with two successors).
* `Counterexample.counting_bijection_cannot_be_dropped`: two self-loops vs a
  2-cycle are counting bisimilar everywhere but not isomorphic, so the
  bijection condition is still needed.
-/

namespace MetaGraph

variable {V W : Type*}

/-- The out-neighbourhood of `a` in `G`, as a type. -/
abbrev succ (G : Digraph V) (a : V) : Type _ := {a' // G.Adj a a'}

/-- `R` is a counting bisimulation between `G` and `H` under `E`: it lies inside
`E`, and at every related pair the successors are matched bijectively by `R`. -/
structure IsCountingBisim (G : Digraph V) (H : Digraph W) (E : V → W → Prop)
    (R : V → W → Prop) : Prop where
  sub : ∀ a b, R a b → E a b
  matching : ∀ a b, R a b → ∃ σ : succ G a ≃ succ H b, ∀ x, R x.1 (σ x).1

variable {G : Digraph V} {H : Digraph W} {E : V → W → Prop} {R : V → W → Prop}

/-- Every counting bisimulation is a bisimulation. -/
theorem IsCountingBisim.isBisim (h : IsCountingBisim G H E R) : IsBisim G H E R where
  sub := h.sub
  forth a b hab a' ha' := by
    obtain ⟨σ, hσ⟩ := h.matching a b hab
    exact ⟨(σ ⟨a', ha'⟩).1, (σ ⟨a', ha'⟩).2, hσ ⟨a', ha'⟩⟩
  back a b hab b' hb' := by
    obtain ⟨σ, hσ⟩ := h.matching a b hab
    refine ⟨(σ.symm ⟨b', hb'⟩).1, (σ.symm ⟨b', hb'⟩).2, ?_⟩
    have := hσ (σ.symm ⟨b', hb'⟩)
    rwa [Equiv.apply_symm_apply] at this

/-- Nodes related by a counting bisimulation have the same out-degree
(as a cardinal-valued `Nat.card`; `0` for infinite out-neighbourhoods). -/
theorem IsCountingBisim.card_succ_eq (h : IsCountingBisim G H E R) {a : V} {b : W}
    (hab : R a b) : Nat.card (succ G a) = Nat.card (succ H b) := by
  obtain ⟨σ, -⟩ := h.matching a b hab
  exact Nat.card_congr σ

/-- Counting bisimulation phrased on the meta-graph: each meta-node in `R`
satisfies `E` and has a perfect matching of its successors' projections by
meta-edges into `R`. -/
theorem isCountingBisim_iff_isMetaClosed :
    IsCountingBisim G H E R ↔
      ∀ p : V × W, R p.1 p.2 → E p.1 p.2 ∧
        ∃ σ : succ G p.1 ≃ succ H p.2,
          ∀ x, (metaGraph G H E).Adj p (x.1, (σ x).1) ∧ R x.1 (σ x).1 := by
  constructor
  · intro h ⟨a, b⟩ hab
    obtain ⟨σ, hσ⟩ := h.matching a b hab
    exact ⟨h.sub a b hab, σ, fun x => ⟨⟨h.sub a b hab, x.2, (σ x).2⟩, hσ x⟩⟩
  · intro h
    refine ⟨fun a b hab => (h (a, b) hab).1, fun a b hab => ?_⟩
    obtain ⟨σ, hσ⟩ := (h (a, b) hab).2
    exact ⟨σ, fun x => (hσ x).2⟩

/-- Two nodes are counting bisimilar under `E` if some counting bisimulation
under `E` relates them. -/
def CountingBisimilar (G : Digraph V) (H : Digraph W) (E : V → W → Prop) (a : V) (b : W) :
    Prop :=
  ∃ R, IsCountingBisim G H E R ∧ R a b

/-- Counting bisimilarity is itself a counting bisimulation (the greatest one). -/
theorem isCountingBisim_countingBisimilar :
    IsCountingBisim G H E (CountingBisimilar G H E) where
  sub _ _ := fun ⟨_, hR, hab⟩ => hR.sub _ _ hab
  matching a b := fun ⟨R, hR, hab⟩ =>
    let ⟨σ, hσ⟩ := hR.matching a b hab
    ⟨σ, fun x => ⟨R, hR, hσ x⟩⟩

theorem IsCountingBisim.le_countingBisimilar (h : IsCountingBisim G H E R) {a : V} {b : W}
    (hab : R a b) : CountingBisimilar G H E a b :=
  ⟨R, h, hab⟩

/-- Counting bisimilarity refines bisimilarity. -/
theorem CountingBisimilar.bisimilar {a : V} {b : W} (h : CountingBisimilar G H E a b) :
    Bisimilar G H E a b :=
  let ⟨_, hR, hab⟩ := h
  hR.isBisim.le_bisimilar hab

/-- The graph of an `E`-respecting isomorphism is a counting bisimulation: the
isomorphism restricts to a bijection on each out-neighbourhood. -/
theorem Iso.isCountingBisim (f : Iso G H E) :
    IsCountingBisim G H E (fun a b => f.toEquiv a = b) where
  sub := f.isBisim.sub
  matching := by
    rintro a b rfl
    refine ⟨⟨fun x => ⟨f.toEquiv x.1, (f.map_adj a x.1).1 x.2⟩,
      fun y => ⟨f.toEquiv.symm y.1, (f.map_adj a _).2 ?_⟩,
      fun x => Subtype.ext (f.toEquiv.symm_apply_apply x.1),
      fun y => Subtype.ext (f.toEquiv.apply_symm_apply y.1)⟩, fun _ => rfl⟩
    simpa using y.2

/-- Every isomorphism lies inside counting bisimilarity. -/
theorem Iso.countingBisimilar (f : Iso G H E) (a : V) :
    CountingBisimilar G H E a (f.toEquiv a) :=
  f.isCountingBisim.le_countingBisimilar rfl

/-- **Isomorphism is counting bisimulation plus bijection.** -/
theorem iso_iff_countingBisim_bijective :
    Nonempty (Iso G H E) ↔ ∃ e : V ≃ W, IsCountingBisim G H E (fun a b => e a = b) :=
  ⟨fun ⟨f⟩ => ⟨f.toEquiv, f.isCountingBisim⟩,
    fun ⟨e, h⟩ => iso_iff_bisim_bijective.2 ⟨e, h.isBisim⟩⟩

namespace Counterexample

/-- `0 → 0`, `0 → 1`, `1 → 1`: node `0` has two successors. -/
def fork : Digraph (Fin 2) where
  Adj a b := a ≤ b

/-- A self-loop is (plainly) bisimilar to every node of `fork`. -/
theorem loop1_fork_bisimilar (b : Fin 2) : Bisimilar loop1 fork labelEq () b :=
  (isBisim_top (fun _ => ⟨(), trivial⟩) (fun b => ⟨b, le_refl b⟩)).le_bisimilar trivial

/-- ... but not counting bisimilar to node `0`, which has two successors. -/
theorem loop1_fork_not_countingBisimilar : ¬ CountingBisimilar loop1 fork labelEq () 0 := by
  rintro ⟨R, hR, h⟩
  obtain ⟨σ, -⟩ := hR.matching () 0 h
  have h01 : σ.symm ⟨0, le_refl _⟩ = σ.symm ⟨1, show (0 : Fin 2) ≤ 1 by decide⟩ :=
    Subtype.ext (Subsingleton.elim _ _)
  exact absurd (congrArg Subtype.val (σ.symm.injective h01)) (by decide)

/-- **Counting bisimulation is strictly finer than bisimulation.** -/
theorem counting_strictly_finer :
    Bisimilar loop1 fork labelEq () 0 ∧ ¬ CountingBisimilar loop1 fork labelEq () 0 :=
  ⟨loop1_fork_bisimilar 0, loop1_fork_not_countingBisimilar⟩

private theorem fin2_ne_succ : ∀ b y : Fin 2, b ≠ y → b + 1 = y := by decide

/-- Two self-loops vs a 2-cycle: every node has exactly one successor, so the
total relation is a counting bisimulation. -/
theorem isCountingBisim_loops2_cycle2 :
    IsCountingBisim loops2 cycle2 labelEq (fun _ _ => True) where
  sub a b _ := labelEq_true a b
  matching a b _ :=
    ⟨⟨fun _ => ⟨b + 1, show b ≠ b + 1 by revert b; decide⟩, fun _ => ⟨a, rfl⟩,
      fun x => Subtype.ext x.2, fun y => Subtype.ext (fin2_ne_succ b y.1 y.2)⟩,
      fun _ => trivial⟩

theorem loops2_cycle2_countingBisimilar (a b : Fin 2) :
    CountingBisimilar loops2 cycle2 labelEq a b :=
  isCountingBisim_loops2_cycle2.le_countingBisimilar trivial

/-- **The bijection still cannot be dropped**, even for counting bisimulation:
on the same node set, everything is counting bisimilar to everything, yet the
graphs are not isomorphic. -/
theorem counting_bijection_cannot_be_dropped :
    ∃ (G H : Digraph (Fin 2)),
      (∀ a b, CountingBisimilar G H labelEq a b) ∧ ¬ Nonempty (Iso G H labelEq) :=
  ⟨loops2, cycle2, loops2_cycle2_countingBisimilar, loops2_cycle2_not_iso⟩

end Counterexample

end MetaGraph
