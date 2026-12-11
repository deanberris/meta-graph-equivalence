import MetaGraph.Basic
import Mathlib.Data.Set.Defs

/-!
# The difunctional case: bisimulation inside `E` is partition refinement

An equivalence function `E : V → W → Prop` is *difunctional* if
`E a b`, `E a' b`, `E a' b'` imply `E a b'`. Equivalently
(`difunctional_iff_exists_labels`), `E a b ↔ κ₁ a = κ₂ b` for some labellings
`κ₁`, `κ₂` into a common type. This covers label equality and every
equivalence relation.

For such `E`, `bisimilar_iff_sum` shows that the greatest bisimulation inside
`E` is plain labelled bisimilarity on the disjoint union `G ⊎ H`, restricted
to `V × W`. `bisimilar_equivalence` shows the latter is an equivalence
relation, i.e. a partition: exactly what Paige–Tarjan partition refinement
computes in `O(m log n)`.
-/

namespace MetaGraph

variable {V W : Type*}

/-- `E` is difunctional: `E a b`, `E a' b`, `E a' b'` imply `E a b'`. -/
def Difunctional (E : V → W → Prop) : Prop :=
  ∀ a a' b b', E a b → E a' b → E a' b' → E a b'

theorem difunctional_labelRel {L : Type*} (κ₁ : V → L) (κ₂ : W → L) :
    Difunctional (labelRel κ₁ κ₂) :=
  fun _ _ _ _ h1 h2 h3 => Eq.trans h1 (Eq.trans (Eq.symm h2) h3)

/-- Every difunctional relation is "equal labels" for suitable labellings. -/
theorem Difunctional.exists_labels {E : V → W → Prop} (h : Difunctional E) :
    ∃ (κ₁ : V → Option (Set W)) (κ₂ : W → Option (Set W)),
      ∀ a b, E a b ↔ κ₁ a = κ₂ b := by
  classical
  refine ⟨fun a => some {b' | E a b'},
    fun b => if hb : ∃ a, E a b then some {b' | E hb.choose b'} else none, fun a b => ?_⟩
  by_cases hb : ∃ a, E a b
  · have hc := hb.choose_spec
    simp only [hb, ↓reduceDIte, Option.some.injEq]
    constructor
    · intro hab
      ext b'
      exact ⟨fun h' => h _ _ _ _ hc hab h', fun h' => h _ _ _ _ hab hc h'⟩
    · intro heq
      have hmem : b ∈ {b' | E hb.choose b'} := hc
      rw [← heq] at hmem
      exact hmem
  · simp only [hb, ↓reduceDIte, reduceCtorEq, iff_false]
    exact fun hab => hb ⟨a, hab⟩

theorem difunctional_iff_exists_labels (E : V → W → Prop) :
    Difunctional E ↔
      ∃ (κ₁ : V → Option (Set W)) (κ₂ : W → Option (Set W)), ∀ a b, E a b ↔ κ₁ a = κ₂ b := by
  refine ⟨Difunctional.exists_labels, ?_⟩
  rintro ⟨κ₁, κ₂, hk⟩ a a' b b' h1 h2 h3
  exact (hk a b').2 (((hk a b).1 h1).trans (((hk a' b).1 h2).symm.trans ((hk a' b').1 h3)))

/-- The disjoint union of two digraphs. -/
def sumGraph (G : Digraph V) (H : Digraph W) : Digraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl a, .inl a' => G.Adj a a'
    | .inr b, .inr b' => H.Adj b b'
    | _, _ => False

/-- **Difunctional reduction.** Bisimilarity inside `labelRel κ₁ κ₂` between
`G` and `H` is labelled bisimilarity on `G ⊎ H` (one graph, one labelling). -/
theorem bisimilar_iff_sum {L : Type*} (G : Digraph V) (H : Digraph W)
    (κ₁ : V → L) (κ₂ : W → L) (a : V) (b : W) :
    Bisimilar G H (labelRel κ₁ κ₂) a b ↔
      Bisimilar (sumGraph G H) (sumGraph G H)
        (labelRel (Sum.elim κ₁ κ₂) (Sum.elim κ₁ κ₂)) (.inl a) (.inr b) := by
  constructor
  · rintro ⟨R, hR, hab⟩
    refine IsBisim.le_bisimilar
      (R := fun x y => ∃ a b, x = .inl a ∧ y = .inr b ∧ R a b) ⟨?_, ?_, ?_⟩ ⟨a, b, rfl, rfl, hab⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      exact hR.sub a b h
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩ x' hx'
      cases x' with
      | inl a' =>
        obtain ⟨b', hb', h'⟩ := hR.forth a b h a' hx'
        exact ⟨.inr b', hb', a', b', rfl, rfl, h'⟩
      | inr _ => exact hx'.elim
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩ y' hy'
      cases y' with
      | inr b' =>
        obtain ⟨a', ha', h'⟩ := hR.back a b h b' hy'
        exact ⟨.inl a', ha', a', b', rfl, rfl, h'⟩
      | inl _ => exact hy'.elim
  · rintro ⟨R', hR', hab⟩
    refine IsBisim.le_bisimilar (R := fun a b => R' (.inl a) (.inr b)) ⟨?_, ?_, ?_⟩ hab
    · intro a b h
      exact hR'.sub _ _ h
    · intro a b h a' ha'
      obtain ⟨y', hy', h'⟩ := hR'.forth _ _ h (.inl a') ha'
      cases y' with
      | inr b' => exact ⟨b', hy', h'⟩
      | inl _ => exact hy'.elim
    · intro a b h b' hb'
      obtain ⟨x', hx', h'⟩ := hR'.back _ _ h (.inr b') hb'
      cases x' with
      | inl a' => exact ⟨a', hx', h'⟩
      | inr _ => exact hx'.elim

/-- For any difunctional `E`, bisimilarity inside `E` is labelled bisimilarity
on the disjoint union, for a suitable labelling. -/
theorem bisimilar_iff_sum_of_difunctional {E : V → W → Prop} (G : Digraph V) (H : Digraph W)
    (h : Difunctional E) :
    ∃ κ : V ⊕ W → Option (Set W), ∀ a b,
      Bisimilar G H E a b ↔ Bisimilar (sumGraph G H) (sumGraph G H) (labelRel κ κ) (.inl a) (.inr b) := by
  obtain ⟨κ₁, κ₂, hk⟩ := h.exists_labels
  have hE : E = labelRel κ₁ κ₂ := funext fun a => funext fun b => propext (hk a b)
  subst hE
  exact ⟨Sum.elim κ₁ κ₂, bisimilar_iff_sum G H κ₁ κ₂⟩

/-- Labelled bisimilarity of a graph with itself is an equivalence relation,
so it is represented by a partition (the output of partition refinement). -/
theorem bisimilar_equivalence {X L : Type*} (K : Digraph X) (κ : X → L) :
    Equivalence (Bisimilar K K (labelRel κ κ)) where
  refl x := IsBisim.le_bisimilar (R := (· = ·))
    ⟨by rintro a b rfl; rfl, by rintro a b rfl a' h; exact ⟨a', h, rfl⟩,
      by rintro a b rfl b' h; exact ⟨b', h, rfl⟩⟩ rfl
  symm := fun ⟨R, hR, h⟩ => IsBisim.le_bisimilar (R := fun x y => R y x)
    ⟨fun x y h => Eq.symm (hR.sub y x h), fun x y h x' hx' => hR.back y x h x' hx',
      fun x y h y' hy' => hR.forth y x h y' hy'⟩ h
  trans := fun ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩ =>
    IsBisim.le_bisimilar (R := fun x z => ∃ y, R₁ x y ∧ R₂ y z)
      ⟨fun x z ⟨y, hxy, hyz⟩ => Eq.trans (hR₁.sub x y hxy) (hR₂.sub y z hyz),
        fun x z ⟨y, hxy, hyz⟩ x' hx' =>
          let ⟨y', hy', hxy'⟩ := hR₁.forth x y hxy x' hx'
          let ⟨z', hz', hyz'⟩ := hR₂.forth y z hyz y' hy'
          ⟨z', hz', y', hxy', hyz'⟩,
        fun x z ⟨y, hxy, hyz⟩ z' hz' =>
          let ⟨y', hy', hyz'⟩ := hR₂.back y z hyz z' hz'
          let ⟨x', hx', hxy'⟩ := hR₁.back x y hxy y' hy'
          ⟨x', hx', y', hxy', hyz'⟩⟩
      ⟨_, h₁, h₂⟩

end MetaGraph
