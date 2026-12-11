import MetaGraph.IRBounds
import MetaGraph.Trees

/-!
# Isomorphism assembled from pinned nodes and hanging trees (issue #20)

`IR_k` (`DiscreteAfter`) asks that counting refinement, after `k`
individualisations, separates *every* node. Rooted trees fail this for every
fixed `k` (a star with `n` leaves has `n!` automorphisms), yet counting
bisimilarity alone decides their isomorphism (`Trees.lean`). This file proves a
common generalisation.

Write `R` for counting bisimilarity between `G` and `H`. A pair `(a, b)` is
**bi-unique** if `R a b` and each is the other's only `R`-partner. `G`, `H`
are **assemblable** along `R` if

* every node of `G` with no bi-unique partner has at most one parent, and every
  node of `G` is reachable from a node with a bi-unique partner;
* the same holds in `H`.

`iso_of_assemblable` (no other assumption): then `G ≅ H`. The isomorphism is
built as in the tree proof: start from the bi-unique pairs and follow the local
successor bijections that `R` provides. Unique parents make it a function and
injective; reachability makes it total and surjective.

The class. `G`, labelled by `κ`, is **hanging after `as`**
(`HangingAfter G κ as`) if, after individualising `as`, every node that
refinement does not pin (separate from all others) has at most one parent, and
every node is reachable from a pinned node. Intuitively: a part that `IR_k`
handles, with out-trees hanging from it.

* `iso_iff_exists_assemblable`: if `G` is hanging after `as`, then `G ≅ H` iff
  for some tuple `bs` of `H` of the same length, `G` and `H` are assemblable
  along counting bisimilarity with `as` individualised against `bs`.
* `DiscreteAfter.hangingAfter`: `IR_k` is inside the class (same `as`).
* `IsOutTree.hangingAfter`: every out-tree is inside it with `k = 1` (the root).

So the class strictly contains both `IR_k` and rooted trees, and keeps the
same algorithm shape: `|W|^k` tuples, each one counting refinement plus a
linear check of the two conditions.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

/-- `a` and `b` are related by `R`, and each is the other's only partner. -/
def BiUnique (R : V → W → Prop) (a : V) (b : W) : Prop :=
  R a b ∧ (∀ b', R a b' → b' = b) ∧ ∀ a', R a' b → a' = a

/-- The conditions under which an isomorphism can be assembled from `R` with no
search: outside the bi-unique pairs every node has a unique parent, and every
node is reachable from a bi-unique pair. -/
structure Assemblable (G : Digraph V) (H : Digraph W) (R : V → W → Prop) : Prop where
  left_parent : ∀ y, (¬ ∃ b, BiUnique R y b) → ∀ x x', G.Adj x y → G.Adj x' y → x = x'
  left_reach : ∀ y, ∃ d b, BiUnique R d b ∧ Relation.ReflTransGen G.Adj d y
  right_parent : ∀ y, (¬ ∃ a, BiUnique R a y) → ∀ x x', H.Adj x y → H.Adj x' y → x = x'
  right_reach : ∀ y, ∃ a d, BiUnique R a d ∧ Relation.ReflTransGen H.Adj d y

/-- The matching built from the bi-unique pairs, following the chosen local
bijections `σ`. -/
inductive PinMatch (G : Digraph V) (H : Digraph W) (R : V → W → Prop)
    (σ : ∀ a b, R a b → succ G a ≃ succ H b) : V → W → Prop
  | base {a : V} {b : W} (h : BiUnique R a b) : PinMatch G H R σ a b
  | step {p : V} {q : W} {x : V} (hpq : PinMatch G H R σ p q) (h : R p q)
      (hx : G.Adj p x) : PinMatch G H R σ x (σ p q h ⟨x, hx⟩).1

namespace PinMatch

variable {R : V → W → Prop} {σ : ∀ a b, R a b → succ G a ≃ succ H b}

theorem sub (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) {x : V} {y : W}
    (h : PinMatch G H R σ x y) : R x y := by
  cases h with
  | base h => exact h.1
  | step _ hR hx => exact hσ _ _ hR ⟨_, hx⟩

theorem inv {x : V} {y : W} (h : PinMatch G H R σ x y) :
    BiUnique R x y ∨
      ∃ (p : V) (q : W) (hR : R p q) (hx : G.Adj p x),
        PinMatch G H R σ p q ∧ (σ p q hR ⟨x, hx⟩).1 = y := by
  cases h with
  | base h => exact Or.inl h
  | step hpq hR hx => exact Or.inr ⟨_, _, hR, hx, hpq, rfl⟩

theorem functional (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hA : Assemblable G H R)
    {x : V} {y : W} (h : PinMatch G H R σ x y) :
    ∀ y', PinMatch G H R σ x y' → y = y' := by
  induction h with
  | base h => intro y' h2; exact (h.2.1 _ (h2.sub hσ)).symm
  | @step p q x hpq hR hx ih =>
    intro y' h2
    by_cases hb : ∃ b, BiUnique R x b
    · obtain ⟨b, hb⟩ := hb
      rw [hb.2.1 _ ((PinMatch.step hpq hR hx).sub hσ), hb.2.1 _ (h2.sub hσ)]
    rcases h2.inv with h | ⟨p', q', hR', hx', hpq', rfl⟩
    · exact absurd ⟨_, h⟩ hb
    · obtain rfl := hA.left_parent _ hb _ _ hx hx'
      obtain rfl := ih _ hpq'
      rfl

theorem injective (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hA : Assemblable G H R)
    {x : V} {y : W} (h : PinMatch G H R σ x y) :
    ∀ x', PinMatch G H R σ x' y → x = x' := by
  induction h with
  | base h => intro x' h2; exact (h.2.2 _ (h2.sub hσ)).symm
  | @step p q x hpq hR hx ih =>
    intro x' h2
    by_cases ha : ∃ a, BiUnique R a (σ p q hR ⟨x, hx⟩).1
    · obtain ⟨a, ha⟩ := ha
      rw [ha.2.2 _ ((PinMatch.step hpq hR hx).sub hσ), ha.2.2 _ (h2.sub hσ)]
    rcases h2.inv with h | ⟨p', q', hR', hx', hpq', hy⟩
    · exact absurd ⟨_, h⟩ ha
    · have h1 := (σ p' q' hR' ⟨x', hx'⟩).2
      rw [hy] at h1
      obtain rfl := hA.right_parent _ ha _ _ h1 (σ p q hR ⟨x, hx⟩).2
      obtain rfl := ih _ hpq'
      have := (σ _ _ hR).injective (Subtype.ext hy)
      exact (congrArg Subtype.val this).symm

theorem total (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hA : Assemblable G H R)
    (x : V) : ∃ y, PinMatch G H R σ x y := by
  obtain ⟨d, b, hdb, hpath⟩ := hA.left_reach x
  induction hpath with
  | refl => exact ⟨b, .base hdb⟩
  | tail _ hbc ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, .step hy (hy.sub hσ) hbc⟩

/-- The matching hits every successor of a matched node of `H`. -/
theorem back_step (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1)
    {p : V} {q : W} (hpq : PinMatch G H R σ p q) {y : W} (hy : H.Adj q y) :
    ∃ x, G.Adj p x ∧ PinMatch G H R σ x y := by
  have hR := hpq.sub hσ
  obtain ⟨z, hz⟩ : ∃ z, σ p q hR z = ⟨y, hy⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  have h := PinMatch.step (σ := σ) hpq hR z.2
  simp only [Subtype.coe_eta, hz] at h
  exact ⟨z.1, z.2, h⟩

theorem surjective (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hA : Assemblable G H R)
    (y : W) : ∃ x, PinMatch G H R σ x y := by
  obtain ⟨a, d, had, hpath⟩ := hA.right_reach y
  induction hpath with
  | refl => exact ⟨a, .base had⟩
  | tail _ hbc ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨z, -, hz⟩ := hx.back_step hσ hbc
    exact ⟨z, hz⟩

theorem isBisim {E : V → W → Prop} (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1)
    (hR : IsCountingBisim G H E R) : IsBisim G H E (PinMatch G H R σ) where
  sub a b h := hR.sub a b (h.sub hσ)
  forth _ _ h x hx := ⟨_, (σ _ _ (h.sub hσ) ⟨x, hx⟩).2, .step h (h.sub hσ) hx⟩
  back _ _ h _ hy := h.back_step hσ hy

end PinMatch

/-- **Assembly.** If `R` is a counting bisimulation under `E` and `G`, `H` are
assemblable along `R`, then `G ≅ H` respecting `E`. -/
theorem iso_of_assemblable {E R : V → W → Prop} (hR : IsCountingBisim G H E R)
    (hA : Assemblable G H R) : Nonempty (Iso G H E) := by
  choose σ hσ using hR.matching
  refine iso_iff_bisim_bijectiveRel.2 ⟨_, PinMatch.isBisim (σ := σ) hσ hR, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := PinMatch.total (σ := σ) hσ hA x
    exact ⟨y, hy, fun y' hy' => (hy.functional hσ hA y' hy').symm⟩
  · intro y
    obtain ⟨x, hx⟩ := PinMatch.surjective (σ := σ) hσ hA y
    exact ⟨x, hx, fun x' hx' => (hx.injective hσ hA x' hx').symm⟩

/-! ### The class: pinned part plus hanging trees -/

/-- `a` is **pinned** after individualising `as`: counting refinement of the
labelled `G` against itself, with `as` individualised, relates `a` to no
other node, in either direction. -/
def Pinned (G : Digraph V) {L : Type*} (κ : V → L) (as : List V) (a : V) : Prop :=
  ∀ a', (CountingBisimilar G G (individualiseList (labelRel κ κ) (as.zip as)) a a' → a' = a) ∧
    (CountingBisimilar G G (individualiseList (labelRel κ κ) (as.zip as)) a' a → a' = a)

/-- `G`, labelled by `κ`, is **hanging after `as`**: every node not pinned
after individualising `as` has at most one parent, and every node is
reachable from a pinned node. -/
structure HangingAfter (G : Digraph V) {L : Type*} (κ : V → L) (as : List V) : Prop where
  parent : ∀ y, ¬ Pinned G κ as y → ∀ x x', G.Adj x y → G.Adj x' y → x = x'
  reach : ∀ y, ∃ d, Pinned G κ as d ∧ Relation.ReflTransGen G.Adj d y

/-- Along an isomorphism `f`, counting bisimilarity between `G` and `H` (with
`as` individualised against `f(as)`) lands, after `f⁻¹`, inside counting
bisimilarity of `G` with itself (with `as` individualised). -/
theorem countingBisimilar_symm_of_iso {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (f : Iso G H (labelRel κ₁ κ₂)) {a : V} {c : W}
    (hc : CountingBisimilar G H
      (individualiseList (labelRel κ₁ κ₂) (as.zip (as.map f.toEquiv))) a c) :
    CountingBisimilar G G (individualiseList (labelRel κ₁ κ₁) (as.zip as)) a
      (f.toEquiv.symm c) := by
  refine CountingBisimilar.mono ?_ (hc.transport f)
  intro x y hxy
  rw [individualiseList_map] at hxy
  refine individualiseList_mono ?_ _ hxy
  intro x y hxy
  exact hxy.trans (f.compat y).symm

/-- A pinned node and its image are a bi-unique pair. -/
theorem Pinned.biUnique {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (f : Iso G H (labelRel κ₁ κ₂)) {a : V} (ha : Pinned G κ₁ as a) :
    BiUnique (CountingBisimilar G H
      (individualiseList (labelRel κ₁ κ₂) (as.zip (as.map f.toEquiv)))) a (f.toEquiv a) := by
  refine ⟨(f.individualiseList as).countingBisimilar a, fun c hc => ?_, fun a' ha' => ?_⟩
  · have := (ha _).1 (countingBisimilar_symm_of_iso f hc)
    rw [← this, Equiv.apply_symm_apply]
  · have := countingBisimilar_symm_of_iso f ha'
    rw [Equiv.symm_apply_apply] at this
    exact (ha _).2 this

/-- **Completeness.** If `G` is hanging after `as` and `f : G ≅ H`, then `G`
and `H` are assemblable along counting bisimilarity with `as` individualised
against `f(as)`. -/
theorem assemblable_of_iso {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (hG : HangingAfter G κ₁ as) (f : Iso G H (labelRel κ₁ κ₂)) :
    Assemblable G H (CountingBisimilar G H
      (individualiseList (labelRel κ₁ κ₂) (as.zip (as.map f.toEquiv)))) where
  left_parent y hy :=
    hG.parent y fun hp => hy ⟨_, hp.biUnique f⟩
  left_reach y := by
    obtain ⟨d, hd, hpath⟩ := hG.reach y
    exact ⟨d, _, hd.biUnique f, hpath⟩
  right_parent y hy x x' hx hx' := by
    have hp : ¬ Pinned G κ₁ as (f.toEquiv.symm y) := by
      intro hp
      have := hp.biUnique f
      rw [Equiv.apply_symm_apply] at this
      exact hy ⟨_, this⟩
    have hG' : ∀ z, H.Adj z y → G.Adj (f.toEquiv.symm z) (f.toEquiv.symm y) := by
      intro z hz
      refine (f.map_adj _ _).2 ?_
      change H.Adj (f.toEquiv (f.toEquiv.symm z)) (f.toEquiv (f.toEquiv.symm y))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hz
    exact f.toEquiv.symm.injective (hG.parent _ hp _ _ (hG' x hx) (hG' x' hx'))
  right_reach y := by
    obtain ⟨d, hd, hpath⟩ := hG.reach (f.toEquiv.symm y)
    refine ⟨d, _, hd.biUnique f, ?_⟩
    have key : ∀ z, Relation.ReflTransGen G.Adj d z →
        Relation.ReflTransGen H.Adj (f.toEquiv d) (f.toEquiv z) := by
      intro z hz
      induction hz with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((f.map_adj _ _).1 hbc)
    have := key _ hpath
    rwa [Equiv.apply_symm_apply] at this

/-- **Isomorphism for graphs hanging after `k` individualisations.** If `G` is
hanging after `as`, then for every `H`, `G ≅ H` iff some tuple `bs` of `H` of
the same length makes `G` and `H` assemblable along counting bisimilarity with
`as` individualised against `bs`. Each tuple costs one counting refinement and
a check of the two (local and reachability) conditions. -/
theorem iso_iff_exists_assemblable {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (as : List V)
    (hG : HangingAfter G κ₁ as) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      ∃ bs : List W, bs.length = as.length ∧
        Assemblable G H (CountingBisimilar G H
          (individualiseList (labelRel κ₁ κ₂) (as.zip bs))) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨as.map f.toEquiv, List.length_map _, assemblable_of_iso hG f⟩
  · rintro ⟨bs, -, h⟩
    obtain ⟨g⟩ := iso_of_assemblable isCountingBisim_countingBisimilar h
    exact ⟨g.mono fun _ _ h => individualiseList_le _ h⟩

/-! ### The class contains `IR_k` and rooted trees -/

/-- **`IR_k` is inside the class**: discrete after `as` implies hanging after
`as` (every node is pinned). -/
theorem DiscreteAfter.hangingAfter {L : Type*} {κ : V → L} {as : List V}
    (hd : DiscreteAfter G κ as) : HangingAfter G κ as where
  parent _ hy := absurd (fun _ => ⟨fun h => (hd _ _ h).symm, fun h => hd _ _ h⟩) hy
  reach y := ⟨y, fun _ => ⟨fun h => (hd _ _ h).symm, fun h => hd _ _ h⟩, .refl⟩

/-- **Rooted trees are inside the class** with one individualised node: an
out-tree is hanging after its root. -/
theorem IsOutTree.hangingAfter {L : Type*} {κ : V → L} {r : V} (hG : IsOutTree G r) :
    HangingAfter G κ [r] where
  parent y _ x x' := hG.unique_parent x x' y
  reach y := by
    refine ⟨r, fun a' => ⟨fun h => ?_, fun h => ?_⟩, hG.reach y⟩
    · have := isCountingBisim_countingBisimilar.sub _ _ h
      simp [individualiseList, individualise] at this; exact this.2
    · have := isCountingBisim_countingBisimilar.sub _ _ h
      simp [individualiseList, individualise] at this; exact this.2

end MetaGraph
