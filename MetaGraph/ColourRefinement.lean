import MetaGraph.Refinement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin

/-!
# Colour refinement computes counting bisimilarity (issue #18)

`Refinement.lean` computes counting bisimilarity as an iteration on *pairs*:
keep `(a, b)` while a perfect matching of successors exists inside the
current relation. The code (`bench/pia/Bisim.pia`, `bench/ir.py`) instead
runs **colour refinement** on one labelled graph. Two nodes keep the same
colour when they had the same colour and, for every colour class, the same
*number* of successors in it:

    crRel 0       a b  ↔  κ a = κ b
    crRel (i + 1) a b  ↔  crRel i a b ∧ ∀ c, #(succ a ∩ [c]ᵢ) = #(succ b ∩ [c]ᵢ)

This file proves that the two iterations agree round by round
(`crRel_eq_cbIter`), on any graph whose successor sets are finite. So:
* `countingBisimilar_iff_crRel`: on a finite graph, counting bisimilarity
  of `K` with itself under `labelRel κ κ` is colour refinement after `|V|²`
  rounds;
* `countingBisimilar_iff_crRel_of_card`: it is equally the round at which
  **the number of colour classes stops growing**, the stopping rule of the
  kernel `stable_counting`;
* `isCountingBisim_of_equitable`: any equivalence relation that refines the
  labels and is *equitable* (same-class nodes have the same number of
  successors in every class) is a counting bisimulation, so it lies inside
  counting bisimilarity. This is the fact that the result checker of #8
  relies on.

The bridge is `matching_iff_counts`. For an equivalence relation `R`, a
bijection between two successor sets that stays inside `R` exists iff the two
sets meet every `R`-class in the same number of nodes.
-/

namespace MetaGraph

variable {V : Type*} (K : Digraph V)

/-- The number of successors of `a` in the `R`-class of `c`. -/
noncomputable def classCount (R : V → V → Prop) (a c : V) : ℕ :=
  Nat.card {x : succ K a // R x.1 c}

/-- Round `i` of colour refinement from the labels `κ`, as a relation:
"same colour after `i` rounds". -/
def crRel {L : Type*} (κ : V → L) : ℕ → V → V → Prop
  | 0 => fun a b => κ a = κ b
  | i + 1 => fun a b => crRel κ i a b ∧ ∀ c, classCount K (crRel κ i) a c = classCount K (crRel κ i) b c

variable {K}

theorem equivOfNatCardEq {α β : Type*} [Finite α] [Finite β] (h : Nat.card α = Nat.card β) :
    Nonempty (α ≃ β) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, h])⟩

/-- **Matchings inside an equivalence relation are counted by classes.** -/
theorem matching_iff_counts {R : V → V → Prop} (hR : Equivalence R) {a b : V}
    [Finite (succ K a)] [Finite (succ K b)] :
    (∃ σ : succ K a ≃ succ K b, ∀ x, R x.1 (σ x).1) ↔
      ∀ c, classCount K R a c = classCount K R b c := by
  constructor
  · rintro ⟨σ, hσ⟩ c
    exact Nat.card_congr (σ.subtypeEquiv fun x =>
      ⟨fun h => hR.trans (hR.symm (hσ x)) h, fun h => hR.trans (hσ x) h⟩)
  · intro h
    let s : Setoid V := ⟨R, hR⟩
    let fa : succ K a → Quotient s := fun x => Quotient.mk s x.1
    let fb : succ K b → Quotient s := fun y => Quotient.mk s y.1
    have hfib : ∀ q : Quotient s, Nonempty ({x // fa x = q} ≃ {y // fb y = q}) := by
      intro q
      apply equivOfNatCardEq
      have ea : {x // fa x = q} ≃ {x : succ K a // R x.1 q.out} :=
        Equiv.subtypeEquivRight fun x => by
          conv_lhs => rw [← Quotient.out_eq q]
          exact Quotient.eq (r := s)
      have eb : {y // fb y = q} ≃ {y : succ K b // R y.1 q.out} :=
        Equiv.subtypeEquivRight fun y => by
          conv_lhs => rw [← Quotient.out_eq q]
          exact Quotient.eq (r := s)
      rw [Nat.card_congr ea, Nat.card_congr eb]
      exact h q.out
    let τ : ∀ q, {x // fa x = q} ≃ {y // fb y = q} := fun q => (hfib q).some
    let σ : succ K a ≃ succ K b :=
      (Equiv.sigmaFiberEquiv fa).symm.trans
        ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv fb))
    refine ⟨σ, fun x => ?_⟩
    have hq : fb (σ x) = fa x := (τ (fa x) ⟨x, rfl⟩).2
    exact Quotient.exact (s := s) hq.symm

/-- Every round of the pair iteration is an equivalence relation when it
starts from one. -/
theorem cbIter_equivalence {E : V → V → Prop} (hE : Equivalence E) (i : ℕ) :
    Equivalence (cbIter K K E i) := by
  induction i with
  | zero => exact hE
  | succ i ih =>
    rw [cbIter_succ]
    refine ⟨fun a => ⟨ih.refl a, Equiv.refl _, fun x => ih.refl x.1⟩, ?_, ?_⟩
    · rintro a b ⟨hab, σ, hσ⟩
      refine ⟨ih.symm hab, σ.symm, fun y => ?_⟩
      have := hσ (σ.symm y)
      rw [Equiv.apply_symm_apply] at this
      exact ih.symm this
    · rintro a b c ⟨hab, σ, hσ⟩ ⟨hbc, τ, hτ⟩
      exact ⟨ih.trans hab hbc, σ.trans τ, fun x => ih.trans (hσ x) (hτ (σ x))⟩

theorem labelRel_equivalence {L : Type*} (κ : V → L) : Equivalence (labelRel κ κ) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **Colour refinement and the pair iteration agree, round by round.** -/
theorem crRel_eq_cbIter [∀ a, Finite (succ K a)] {L : Type*} (κ : V → L) (i : ℕ) :
    crRel K κ i = cbIter K K (labelRel κ κ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cbIter_succ]
    funext a b
    apply propext
    simp only [crRel, cbStep, ih]
    rw [matching_iff_counts (cbIter_equivalence (labelRel_equivalence κ) i)]

/-- **Colour refinement computes counting bisimilarity**: on a finite graph,
two nodes are counting bisimilar (under `labelRel κ κ`) iff they have the
same colour after `|V × V|` rounds. -/
theorem countingBisimilar_iff_crRel [Finite V] {L : Type*} (κ : V → L) {a b : V} :
    CountingBisimilar K K (labelRel κ κ) a b ↔ crRel K κ (Nat.card (V × V)) a b := by
  rw [crRel_eq_cbIter, countingBisimilar_iff_cbIter]

theorem crRel_succ_le {L : Type*} (κ : V → L) {i : ℕ} {a b : V} (h : crRel K κ (i + 1) a b) :
    crRel K κ i a b := h.1

theorem crRel_equivalence [∀ a, Finite (succ K a)] {L : Type*} (κ : V → L) (i : ℕ) :
    Equivalence (crRel K κ i) := by
  rw [crRel_eq_cbIter]
  exact cbIter_equivalence (labelRel_equivalence κ) i

/-- A refinement of an equivalence relation with the same (finite) number of
classes is the same relation. -/
theorem eq_of_le_of_card_eq {R S : V → V → Prop} (hR : Equivalence R) (hS : Equivalence S)
    (hle : ∀ a b, R a b → S a b)
    [Finite (Quotient (⟨R, hR⟩ : Setoid V))]
    (hc : Nat.card (Quotient (⟨R, hR⟩ : Setoid V)) = Nat.card (Quotient (⟨S, hS⟩ : Setoid V)))
    (a b : V) : R a b ↔ S a b := by
  let sR : Setoid V := ⟨R, hR⟩
  let sS : Setoid V := ⟨S, hS⟩
  let f : Quotient sR → Quotient sS := Quotient.map' id fun x y h => hle x y h
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn' with
    | h x => exact ⟨Quotient.mk'' x, rfl⟩
  have hb := hf.bijective_of_nat_card_le hc.le
  refine ⟨hle a b, fun h => ?_⟩
  have : f (Quotient.mk'' a) = f (Quotient.mk'' b) := Quotient.sound' h
  exact Quotient.exact' (hb.1 this)

/-- **The stopping rule.** If round `i + 1` has as many colour classes as
round `i`, round `i` is counting bisimilarity. This is the test
`k2 = k` in `stable_counting`. -/
theorem countingBisimilar_iff_crRel_of_card [Finite V] {L : Type*} (κ : V → L) (i : ℕ)
    (hc : Nat.card (Quotient (⟨_, crRel_equivalence (K := K) κ (i + 1)⟩ : Setoid V)) =
      Nat.card (Quotient (⟨_, crRel_equivalence (K := K) κ i⟩ : Setoid V))) {a b : V} :
    CountingBisimilar K K (labelRel κ κ) a b ↔ crRel K κ i a b := by
  have hst : ∀ a b, crRel K κ (i + 1) a b ↔ crRel K κ i a b :=
    eq_of_le_of_card_eq _ _ (fun _ _ h => h.1) hc
  have hst' : cbStep K K (cbIter K K (labelRel κ κ) i) = cbIter K K (labelRel κ κ) i := by
    rw [← cbIter_succ, ← crRel_eq_cbIter, ← crRel_eq_cbIter]
    funext a b
    exact propext (hst a b)
  rw [crRel_eq_cbIter]
  exact ⟨countingBisimilar_le_cbIter i, cbIter_stable_le hst'⟩

/-- **Equitable partitions are counting bisimulations.** An equivalence
relation that refines the labels, in which related nodes have the same
number of successors in every class, is a counting bisimulation; so it lies
inside counting bisimilarity. -/
theorem isCountingBisim_of_equitable [∀ a, Finite (succ K a)] {L : Type*} {κ : V → L}
    {R : V → V → Prop} (hR : Equivalence R) (hlab : ∀ a b, R a b → κ a = κ b)
    (heq : ∀ a b, R a b → ∀ c, classCount K R a c = classCount K R b c) :
    IsCountingBisim K K (labelRel κ κ) R :=
  ⟨hlab, fun a b hab => (matching_iff_counts hR).2 (heq a b hab)⟩

end MetaGraph
