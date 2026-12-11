import MetaGraph.IRDepth
import MetaGraph.Difunctional
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Limits of the `IR_k` class, and the link to colour refinement

**A lower bound on the depth.** Suppose `G` is discrete after individualising
a tuple `as` of length `k`. Then an automorphism is determined by where it
sends `as` (`Iso.toEquiv_eq_of_agree`). So the labelled automorphism group
has at most `|V|^k` elements (`card_aut_le`), and the depth must satisfy
`k ≥ log_|V| |Aut G|`.

Any family whose automorphism groups are super-polynomial in `n` therefore
leaves every fixed `IR_k`. This is a proved limit of the method, not of
graph isomorphism.
- Coloured CFI graphs over 3-regular bases with `b` nodes have `n = 10b`
  nodes and `2^(b/2 + 1)` automorphisms (cited; see `docs/iso-in-p.md`).
  So `k = Ω(n / log n)` for them.
- The same holds for trees with many twin leaves.

**Same colour on the disjoint union.** The executable procedure in
`bench/ir.py` computes counting bisimilarity as "same colour in the stable
counting refinement of `G ⊎ H`". Two theorems justify this here:
- `countingBisimilar_iff_sum`, the counting analogue of `bisimilar_iff_sum`;
- `individualise_labelRel`, which says that individualising a pair is itself
  a labelling, with each node's colour paired with whether it is the
  individualised node.

That the stable refinement computes counting bisimilarity of a single
labelled graph is the standard correctness of colour refinement (coarsest
equitable partition); it is cited, not formalised.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

theorem Iso.ext' {E : V → W → Prop} {f g : Iso G H E} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- The step at the heart of `iso_iff_exists_tuple`. If `G` is discrete after
`as` and `f : G ≅ H`, every counting-bisimilar partner of `a`, with `as`
individualised against `f(as)`, is `f a`. -/
theorem DiscreteAfter.eq_symm {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (hd : DiscreteAfter G κ₁ as) (f : Iso G H (labelRel κ₁ κ₂)) {a : V} {c : W}
    (hc : CountingBisimilar G H
      (individualiseList (labelRel κ₁ κ₂) (as.zip (as.map f.toEquiv))) a c) :
    a = f.toEquiv.symm c := by
  apply hd
  refine CountingBisimilar.mono ?_ (hc.transport f)
  intro x y hxy
  rw [individualiseList_map] at hxy
  refine individualiseList_mono ?_ _ hxy
  intro x y hxy
  exact hxy.trans (f.compat y).symm

/-- **Automorphisms are determined by the witness tuple.** If `G` is discrete
after `as`, two automorphisms that agree on `as` are equal. -/
theorem Iso.toEquiv_eq_of_agree {L : Type*} {κ : V → L} {as : List V}
    (hd : DiscreteAfter G κ as) (f g : Iso G G (labelRel κ κ))
    (hfg : as.map f.toEquiv = as.map g.toEquiv) : f.toEquiv = g.toEquiv := by
  ext a
  have hg : CountingBisimilar G G
      (MetaGraph.individualiseList (labelRel κ κ) (as.zip (as.map f.toEquiv))) a
        (g.toEquiv a) := by
    rw [hfg]
    exact (g.individualiseList as).countingBisimilar a
  exact (f.toEquiv.symm_apply_eq.mp (hd.eq_symm f hg).symm).symm

/-- **The depth lower bound.** If the finite labelled graph `G` is discrete
after a tuple of length `k`, it has at most `|V|^k` automorphisms. -/
theorem card_aut_le [Fintype V] {L : Type*} {κ : V → L} {as : List V}
    (hd : DiscreteAfter G κ as) :
    Nat.card (Iso G G (labelRel κ κ)) ≤ Fintype.card V ^ as.length := by
  have hinj : Function.Injective
      (fun f : Iso G G (labelRel κ κ) => fun i : Fin as.length => f.toEquiv (as.get i)) := by
    intro f g hfg
    apply Iso.ext'
    apply Iso.toEquiv_eq_of_agree hd
    apply List.ext_get (by simp)
    intro i h1 h2
    simpa using congrFun hfg ⟨i, by simpa using h1⟩
  calc Nat.card (Iso G G (labelRel κ κ)) ≤ Nat.card (Fin as.length → V) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card V ^ as.length := by simp [Nat.card_eq_fintype_card]

/-- A non-identity automorphism that fixes the tuple pointwise rules out
discreteness. -/
theorem not_discreteAfter_of_aut {L : Type*} {κ : V → L} {as : List V}
    (f : Iso G G (labelRel κ κ)) (hfix : ∀ a ∈ as, f.toEquiv a = a)
    (hne : ∃ a, f.toEquiv a ≠ a) : ¬ DiscreteAfter G κ as := by
  intro hd
  obtain ⟨a, ha⟩ := hne
  have hmap : as.map f.toEquiv = as.map (Equiv.refl V) := by
    rw [List.map_congr_left hfix]; simp
  have hc : CountingBisimilar G G
      (individualiseList (labelRel κ κ) (as.zip (as.map f.toEquiv))) a (f.toEquiv a) :=
    (f.individualiseList as).countingBisimilar a
  rw [hmap] at hc
  exact ha (hd a _ (by simpa using hc)).symm

/-! ### Individualisation is a labelling -/

/-- Individualising `(a₀, b₀)` inside a label relation is again a label
relation: pair each label with "is this the individualised node". -/
theorem individualise_labelRel {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (a₀ : V) (b₀ : W) :
    individualise (labelRel κ₁ κ₂) a₀ b₀ =
      labelRel (fun a => (κ₁ a, (a = a₀ : Prop))) (fun b => (κ₂ b, (b = b₀ : Prop))) := by
  funext a b
  simp only [individualise, labelRel, Prod.mk.injEq]
  exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, propext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ Iff.rfl⟩⟩

/-! ### Counting bisimilarity on the disjoint union -/

/-- The successors of a left node of `G ⊎ H` are the successors in `G`. -/
def succSumInl (G : Digraph V) (H : Digraph W) (a : V) :
    succ (sumGraph G H) (.inl a) ≃ succ G a where
  toFun x := match x with
    | ⟨.inl a', h⟩ => ⟨a', h⟩
    | ⟨.inr _, h⟩ => h.elim
  invFun x := ⟨.inl x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨_ | _, h⟩
    · rfl
    · exact h.elim
  right_inv _ := rfl

/-- The successors of a right node of `G ⊎ H` are the successors in `H`. -/
def succSumInr (G : Digraph V) (H : Digraph W) (b : W) :
    succ (sumGraph G H) (.inr b) ≃ succ H b where
  toFun x := match x with
    | ⟨.inr b', h⟩ => ⟨b', h⟩
    | ⟨.inl _, h⟩ => h.elim
  invFun x := ⟨.inr x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨_ | _, h⟩
    · exact h.elim
    · rfl
  right_inv _ := rfl

/-- **Counting bisimilarity is same colour on the disjoint union** (the
counting analogue of `bisimilar_iff_sum`). -/
theorem countingBisimilar_iff_sum {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (a : V) (b : W) :
    CountingBisimilar G H (labelRel κ₁ κ₂) a b ↔
      CountingBisimilar (sumGraph G H) (sumGraph G H)
        (labelRel (Sum.elim κ₁ κ₂) (Sum.elim κ₁ κ₂)) (.inl a) (.inr b) := by
  constructor
  · rintro ⟨R, hR, hab⟩
    refine IsCountingBisim.le_countingBisimilar
      (R := fun x y => ∃ a b, x = .inl a ∧ y = .inr b ∧ R a b) ⟨?_, ?_⟩ ⟨a, b, rfl, rfl, hab⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      exact hR.sub a b h
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      obtain ⟨σ, hσ⟩ := hR.matching a b h
      refine ⟨(succSumInl G H a).trans (σ.trans (succSumInr G H b).symm), fun x => ?_⟩
      rcases x with ⟨_ | _, hx⟩
      · exact ⟨_, _, rfl, rfl, hσ ⟨_, hx⟩⟩
      · exact hx.elim
  · rintro ⟨R', hR', hab⟩
    refine IsCountingBisim.le_countingBisimilar (R := fun a b => R' (.inl a) (.inr b))
      ⟨fun a b h => hR'.sub _ _ h, fun a b h => ?_⟩ hab
    obtain ⟨σ, hσ⟩ := hR'.matching _ _ h
    refine ⟨(succSumInl G H a).symm.trans (σ.trans (succSumInr G H b)), fun x => ?_⟩
    have hx := hσ ((succSumInl G H a).symm x)
    generalize hy : σ ((succSumInl G H a).symm x) = y at hx
    rcases y with ⟨_ | b', hb'⟩
    · exact hb'.elim
    · simp only [Equiv.trans_apply, hy]
      exact hx

end MetaGraph
