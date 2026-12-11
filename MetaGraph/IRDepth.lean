import MetaGraph.Discrete

/-!
# A polynomial class: graphs discrete after `k` individualisations

`Discrete.lean` gives two facts:
- when counting refinement leaves every node of `G` at most one candidate,
  isomorphism is decided with no search;
- one individualisation step is sound and complete.

This file combines them into a decision procedure for a whole class of
labelled graphs, with a correctness proof that needs nothing from the other
graph.

* `DiscreteAfter G κ as`: label `G` by `κ` and individualise the nodes of the
  list `as`. Then counting refinement of `G` against *itself* separates every
  pair of distinct nodes. This depends on `G` alone, and it is checked by one
  refinement of `G` against itself.
* `iso_iff_exists_tuple`: if `DiscreteAfter G κ₁ as`, then for **every**
  labelled `H`, `G ≅ H` iff there is a tuple `bs` of nodes of `H`, of the
  same length, such that counting bisimilarity inside the labels, with `as`
  individualised against `bs`, is a bijection.

**The algorithm.**
1. Find `as` with `|as| = k` by trying the tuples of `G`, checking
   `DiscreteAfter` for each.
2. Try each of the `n^k` tuples `bs` of `H`, and check whether counting
   bisimilarity is a bijection.

Each check is one counting-refinement fixpoint, which is polynomial
(`docs/cost-comparison.md`). For fixed `k` the whole procedure is therefore
polynomial: `O(n^k)` fixpoints for step 2, and up to `O(n^k)` more for
step 1. Write `IR_k` for the class of labelled graphs `G` that have such a
tuple with `|as| ≤ k`. Then isomorphism of a graph in `IR_k` with an
arbitrary graph is decided in polynomial time, and the decision is proved
correct here.

The complexity count is argued, not formalised. The connection to the
literature (almost all graphs are in `IR_0`; colour-refinement and
individualisation–refinement depth) is cited in `docs/iso-in-p.md`.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

/-- Individualise a list of pairs, one after another. -/
def individualiseList (E : V → W → Prop) : List (V × W) → V → W → Prop
  | [] => E
  | p :: ps => individualise (individualiseList E ps) p.1 p.2

theorem individualiseList_le {E : V → W → Prop} (ps : List (V × W)) {a : V} {b : W}
    (h : individualiseList E ps a b) : E a b := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact ih h.1

theorem individualiseList_mono {E E' : V → W → Prop} (hE : ∀ a b, E a b → E' a b)
    (ps : List (V × W)) {a : V} {b : W} (h : individualiseList E ps a b) :
    individualiseList E' ps a b := by
  induction ps with
  | nil => exact hE a b h
  | cons p ps ih => exact ⟨ih h.1, h.2⟩

/-- Individualising `as` against its image under a bijection `e` is the same as
individualising `as` against itself, after composing with `e`. -/
theorem individualiseList_map {E : V → W → Prop} (e : V ≃ W) (as : List V) (x y : V) :
    individualiseList E (as.zip (as.map e)) x (e y) ↔
      individualiseList (fun x y => E x (e y)) (as.zip as) x y := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.zip_cons_cons, individualiseList, individualise, ih,
      e.apply_eq_iff_eq]

theorem IsCountingBisim.mono {E E' : V → W → Prop} {R : V → W → Prop}
    (h : IsCountingBisim G H E R) (hE : ∀ a b, E a b → E' a b) : IsCountingBisim G H E' R :=
  ⟨fun a b hab => hE a b (h.sub a b hab), h.matching⟩

theorem CountingBisimilar.mono {E E' : V → W → Prop} (hE : ∀ a b, E a b → E' a b) {a : V}
    {b : W} (h : CountingBisimilar G H E a b) : CountingBisimilar G H E' a b :=
  let ⟨_, hR, hab⟩ := h
  (hR.mono hE).le_countingBisimilar hab

/-- **Transport.** Along an isomorphism `f : G ≅ H`, counting bisimilarity
between `G` and `H` becomes counting bisimilarity between `G` and itself. -/
theorem CountingBisimilar.transport {E₀ E' : V → W → Prop} (f : Iso G H E₀) {a : V} {b : W}
    (h : CountingBisimilar G H E' a b) :
    CountingBisimilar G G (fun x y => E' x (f.toEquiv y)) a (f.toEquiv.symm b) := by
  have hb : CountingBisimilar G H E' a (f.toEquiv (f.toEquiv.symm b)) := by
    rw [Equiv.apply_symm_apply]; exact h
  refine IsCountingBisim.le_countingBisimilar
    (R := fun x y => CountingBisimilar G H E' x (f.toEquiv y)) ⟨?_, ?_⟩ hb
  · intro x y hxy
    exact isCountingBisim_countingBisimilar.sub _ _ hxy
  · intro x y hxy
    obtain ⟨σ, hσ⟩ := isCountingBisim_countingBisimilar.matching _ _ hxy
    let τ : succ H (f.toEquiv y) ≃ succ G y :=
      { toFun := fun z => ⟨f.toEquiv.symm z.1, (f.map_adj y _).2 (by
          change H.Adj (f.toEquiv y) (f.toEquiv (f.toEquiv.symm z.1))
          rw [Equiv.apply_symm_apply]; exact z.2)⟩
        invFun := fun z => ⟨f.toEquiv z.1, (f.map_adj y z.1).1 z.2⟩
        left_inv := fun z => Subtype.ext (f.toEquiv.apply_symm_apply z.1)
        right_inv := fun z => Subtype.ext (f.toEquiv.symm_apply_apply z.1) }
    refine ⟨σ.trans τ, fun z => ?_⟩
    change CountingBisimilar G H E' z.1 (f.toEquiv (f.toEquiv.symm (σ z).1))
    rw [Equiv.apply_symm_apply]
    exact hσ z

/-- An isomorphism respects `E` with any list of nodes individualised against
its own image. -/
def Iso.individualiseList {E : V → W → Prop} (f : Iso G H E) (as : List V) :
    Iso G H (individualiseList E (as.zip (as.map f.toEquiv))) where
  toEquiv := f.toEquiv
  map_adj := f.map_adj
  compat a := by
    induction as with
    | nil => exact f.compat a
    | cons a₀ as ih =>
      exact ⟨ih, ⟨fun h => h ▸ rfl, fun h => f.toEquiv.injective h⟩⟩

/-- `G`, labelled by `κ`, is **discrete after individualising `as`**: counting
refinement of `G` against itself, inside equal labels and with the nodes of
`as` individualised, relates each node only to itself. -/
def DiscreteAfter (G : Digraph V) {L : Type*} (κ : V → L) (as : List V) : Prop :=
  ∀ a a', CountingBisimilar G G (individualiseList (labelRel κ κ) (as.zip as)) a a' → a = a'

/-- **Isomorphism for graphs discrete after `k` individualisations.** If
`G` is discrete after individualising `as`, then for every `H`, `G ≅ H` iff
some tuple `bs` of `H` of the same length makes counting bisimilarity, with
`as` individualised against `bs`, a bijection. Each tuple costs one
polynomial fixpoint, and there are `|W|^|as|` of them. -/
theorem iso_iff_exists_tuple {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (as : List V)
    (hd : DiscreteAfter G κ₁ as) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      ∃ bs : List W, bs.length = as.length ∧
        BijectiveRel (CountingBisimilar G H (individualiseList (labelRel κ₁ κ₂) (as.zip bs))) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨as.map f.toEquiv, List.length_map _, ?_⟩
    refine (iso_iff_bijectiveRel_of_functional ?_).1 ⟨f.individualiseList as⟩
    have key : ∀ (a : V) (c : W), CountingBisimilar G H
        (individualiseList (labelRel κ₁ κ₂) (as.zip (as.map f.toEquiv))) a c →
          a = f.toEquiv.symm c := by
      intro a c hc
      apply hd
      refine CountingBisimilar.mono ?_ (hc.transport f)
      intro x y hxy
      rw [individualiseList_map] at hxy
      refine individualiseList_mono ?_ _ hxy
      intro x y hxy
      exact hxy.trans (f.compat y).symm
    intro a b b' hb hb'
    exact f.toEquiv.symm.injective ((key a b hb).symm.trans (key a b' hb'))
  · rintro ⟨bs, -, h⟩
    obtain ⟨g⟩ := iso_of_countingBisimilar_bijectiveRel h
    exact ⟨g.mono fun _ _ h => individualiseList_le _ h⟩

/-- **No search at all** (`k = 0`): if counting refinement alone makes the
labelled `G` discrete, then `G ≅ H` iff counting bisimilarity is a
bijection. -/
theorem iso_iff_bijectiveRel_of_discrete {L : Type*} (κ₁ : V → L) (κ₂ : W → L)
    (hd : DiscreteAfter G κ₁ []) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      BijectiveRel (CountingBisimilar G H (labelRel κ₁ κ₂)) := by
  rw [iso_iff_exists_tuple κ₁ κ₂ [] hd]
  constructor
  · rintro ⟨bs, -, h⟩
    simpa [individualiseList] using h
  · intro h
    exact ⟨[], rfl, by simpa [individualiseList] using h⟩

end MetaGraph
