import MetaGraph.Hanging
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Layered assembly: pendant trees in undirected graphs (issue #22)

`Hanging.lean` asks that every unpinned node have at most one parent. In an
undirected graph (a symmetric digraph) every node of degree two or more has
two parents, so only twin *leaves* qualify there. This file measures each
node's **layer**, its distance from the pinned core, and asks for a unique
parent only *in the layer below*.

**Generic assembly** (`iso_of_layeredAssemblable`). Let `R` be a counting
bisimulation and `dG`, `dH` layerings that `R` respects. Suppose, on both
sides:
* layer 0 is matched bi-uniquely;
* every node outside layer 0 has a unique parent in the layer below;
* every node is reached from layer 0 by a path that goes down one layer at
  each step;
* every edge goes down one layer, or into layer 0, or back up to the node's
  own parent (`a → c` with `c → a` and `d a = d c + 1`).

Then `G ≅ H`. The map is built from layer 0 downwards along the local
successor bijections that `R` provides.

**The class** (`LayeredAfter G κ as`). After individualising `as`, take the
layer of each node to be its distance (`dist`) from the pinned nodes. `G` is
in the class if the four conditions hold for `G` alone. The intended
members are undirected graphs with pendant trees hanging from an `IR_k`
core, and undirected trees whose centre is pinned. That they belong is
tested in `bench/test_layered.py`, not proved here.

**The decision theorem** (`iso_iff_exists_layered`). If `G` is layered after
`as`, then `G ≅ H` iff some tuple `bs` of `H` makes the conditions hold for
counting bisimilarity, with `as` individualised against `bs` and with each
node's layer added to its label. `H`'s layers are computed from `H` alone, by
the same definition, so each candidate costs one refinement, one breadth-first
search per side, and a linear check.

Also proved: the class contains `IR_k` (`DiscreteAfter.layeredAfter`).
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

/-- An edge down to the next layer. -/
def LayerStep (G : Digraph V) (d : V → ℕ) (a c : V) : Prop :=
  G.Adj a c ∧ d c = d a + 1

/-- The conditions of layered assembly along `R`, with layerings `dG`, `dH`. -/
structure LayeredAssemblable (G : Digraph V) (H : Digraph W) (R : V → W → Prop)
    (dG : V → ℕ) (dH : W → ℕ) : Prop where
  resp : ∀ a b, R a b → dG a = dH b
  core_left : ∀ a, dG a = 0 → ∃ b, BiUnique R a b
  core_right : ∀ b, dH b = 0 → ∃ a, BiUnique R a b
  parent_left : ∀ y, dG y ≠ 0 → ∀ x x', G.Adj x y → G.Adj x' y →
    dG y = dG x + 1 → dG y = dG x' + 1 → x = x'
  parent_right : ∀ y, dH y ≠ 0 → ∀ x x', H.Adj x y → H.Adj x' y →
    dH y = dH x + 1 → dH y = dH x' + 1 → x = x'
  reach_left : ∀ y, ∃ r, dG r = 0 ∧ Relation.ReflTransGen (LayerStep G dG) r y
  reach_right : ∀ y, ∃ r, dH r = 0 ∧ Relation.ReflTransGen (LayerStep H dH) r y
  edge_left : ∀ a c, G.Adj a c →
    dG c = dG a + 1 ∨ dG c = 0 ∨ (G.Adj c a ∧ dG a = dG c + 1)
  edge_right : ∀ a c, H.Adj a c →
    dH c = dH a + 1 ∨ dH c = 0 ∨ (H.Adj c a ∧ dH a = dH c + 1)

/-- The matching built from layer 0 downwards, along the chosen local
bijections `σ`. -/
inductive LayerMatch (G : Digraph V) (H : Digraph W) (R : V → W → Prop) (dG : V → ℕ)
    (σ : ∀ a b, R a b → succ G a ≃ succ H b) : V → W → Prop
  | base {a : V} {b : W} (h : BiUnique R a b) (hd : dG a = 0) : LayerMatch G H R dG σ a b
  | step {p : V} {q : W} {x : V} (hpq : LayerMatch G H R dG σ p q) (h : R p q)
      (hx : G.Adj p x) (hd : dG x = dG p + 1) : LayerMatch G H R dG σ x (σ p q h ⟨x, hx⟩).1

namespace LayerMatch

variable {R : V → W → Prop} {dG : V → ℕ} {dH : W → ℕ}
  {σ : ∀ a b, R a b → succ G a ≃ succ H b}

theorem inv {x : V} {y : W} (h : LayerMatch G H R dG σ x y) :
    (BiUnique R x y ∧ dG x = 0) ∨
      ∃ (p : V) (q : W) (hR : R p q) (hx : G.Adj p x), dG x = dG p + 1 ∧
        LayerMatch G H R dG σ p q ∧ (σ p q hR ⟨x, hx⟩).1 = y := by
  cases h with
  | base h hd => exact Or.inl ⟨h, hd⟩
  | step hpq hR hx hd => exact Or.inr ⟨_, _, hR, hx, hd, hpq, rfl⟩

variable (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1)
include hσ

theorem sub {x : V} {y : W} (h : LayerMatch G H R dG σ x y) : R x y := by
  cases h with
  | base h _ => exact h.1
  | step _ hR hx _ => exact hσ _ _ hR ⟨_, hx⟩

omit hσ in
/-- A node of layer 0 is matched to its `R`-partner. -/
theorem of_core (hA : LayeredAssemblable G H R dG dH) {x : V} {y : W} (hx : dG x = 0)
    (h : R x y) : LayerMatch G H R dG σ x y := by
  obtain ⟨b, hb⟩ := hA.core_left x hx
  obtain rfl := hb.2.1 _ h
  exact .base hb hx

theorem functional (hA : LayeredAssemblable G H R dG dH) {x : V} {y : W}
    (h : LayerMatch G H R dG σ x y) : ∀ y', LayerMatch G H R dG σ x y' → y = y' := by
  induction h with
  | base h _ => intro y' h2; exact (h.2.1 _ (h2.sub hσ)).symm
  | @step p q x hpq hR hx hd ih =>
    intro y' h2
    rcases h2.inv with ⟨-, h0⟩ | ⟨p', q', hR', hx', hd', hpq', rfl⟩
    · omega
    · obtain rfl := hA.parent_left _ (by omega) _ _ hx hx' hd hd'
      obtain rfl := ih _ hpq'
      rfl

theorem injective (hA : LayeredAssemblable G H R dG dH) {x : V} {y : W}
    (h : LayerMatch G H R dG σ x y) : ∀ x', LayerMatch G H R dG σ x' y → x = x' := by
  induction h with
  | base h _ => intro x' h2; exact (h.2.2 _ (h2.sub hσ)).symm
  | @step p q x hpq hR hx hd ih =>
    intro x' h2
    rcases h2.inv with ⟨hb, -⟩ | ⟨p', q', hR', hx', hd', hpq', hy⟩
    · exact hb.2.2 _ (hσ _ _ hR ⟨x, hx⟩)
    · have h1 := (σ p' q' hR' ⟨x', hx'⟩).2
      have r1 : R x' (σ p' q' hR' ⟨x', hx'⟩).1 := hσ _ _ hR' ⟨x', hx'⟩
      rw [hy] at h1 r1
      have e1 : dG x' = dH (σ p q hR ⟨x, hx⟩).1 := hA.resp _ _ r1
      have e2 := hA.resp _ _ hR'
      have e3 : dG x = dH (σ p q hR ⟨x, hx⟩).1 := hA.resp _ _ (hσ _ _ hR ⟨x, hx⟩)
      have e4 := hA.resp _ _ hR
      obtain rfl := hA.parent_right _ (by omega) _ _ h1 (σ p q hR ⟨x, hx⟩).2
        (by omega) (by omega)
      obtain rfl := ih _ hpq'
      have := (σ _ _ hR).injective (Subtype.ext hy)
      exact (congrArg Subtype.val this).symm

theorem total (hA : LayeredAssemblable G H R dG dH) (x : V) :
    ∃ y, LayerMatch G H R dG σ x y := by
  obtain ⟨r, hr, hpath⟩ := hA.reach_left x
  obtain ⟨b, hb⟩ := hA.core_left r hr
  induction hpath with
  | refl => exact ⟨b, .base hb hr⟩
  | tail _ hbc ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, .step hy (hy.sub hσ) hbc.1 hbc.2⟩

/-- Going down one layer in `H` from a matched node is matched in `G`. -/
theorem back_step (hA : LayeredAssemblable G H R dG dH) {p : V} {q : W}
    (hpq : LayerMatch G H R dG σ p q) {y : W} (hy : H.Adj q y) (hd : dH y = dH q + 1) :
    ∃ x, G.Adj p x ∧ LayerMatch G H R dG σ x y := by
  have hR := hpq.sub hσ
  obtain ⟨z, hz⟩ : ∃ z, σ p q hR z = ⟨y, hy⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  have r : R z.1 y := by have := hσ _ _ hR z; rw [hz] at this; exact this
  have e1 := hA.resp _ _ r
  have e2 := hA.resp _ _ hR
  have h := LayerMatch.step (σ := σ) hpq hR z.2 (by omega)
  simp only [Subtype.coe_eta, hz] at h
  exact ⟨z.1, z.2, h⟩

theorem surjective (hA : LayeredAssemblable G H R dG dH) (y : W) :
    ∃ x, LayerMatch G H R dG σ x y := by
  obtain ⟨r, hr, hpath⟩ := hA.reach_right y
  obtain ⟨a, ha⟩ := hA.core_right r hr
  have h0 : dG a = 0 := (hA.resp _ _ ha.1).trans hr
  induction hpath with
  | refl => exact ⟨a, .base ha h0⟩
  | tail _ hbc ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨z, -, hz⟩ := hx.back_step hσ hA hbc.1 hbc.2
    exact ⟨z, hz⟩

omit hσ in
/-- A matched node outside layer 0 was reached from its parent in the layer
below. -/
theorem parent {p : V} {q : W} (h : LayerMatch G H R dG σ p q) (hp : dG p ≠ 0) :
    ∃ (p₀ : V) (q₀ : W) (hR : R p₀ q₀) (hx : G.Adj p₀ p), dG p = dG p₀ + 1 ∧
      LayerMatch G H R dG σ p₀ q₀ ∧ (σ p₀ q₀ hR ⟨p, hx⟩).1 = q := by
  rcases h.inv with ⟨-, h0⟩ | h'
  · exact absurd h0 hp
  · exact h'

theorem isBisim {E : V → W → Prop} (hR : IsCountingBisim G H E R)
    (hA : LayeredAssemblable G H R dG dH) : IsBisim G H E (LayerMatch G H R dG σ) where
  sub a b h := hR.sub a b (h.sub hσ)
  forth p q h x hx := by
    have hpq := h.sub hσ
    have hy := (σ p q hpq ⟨x, hx⟩).2
    have rxy : R x (σ p q hpq ⟨x, hx⟩).1 := hσ _ _ hpq ⟨x, hx⟩
    have e1 : dG x = dH (σ p q hpq ⟨x, hx⟩).1 := hA.resp _ _ rxy
    have e2 := hA.resp _ _ hpq
    rcases hA.edge_left p x hx with hd | h0 | ⟨hxp, hd⟩
    · exact ⟨_, hy, .step h hpq hx hd⟩
    · exact ⟨_, hy, of_core hA h0 rxy⟩
    · -- `x` is `p`'s parent: `q`'s parent is the image of `x`.
      obtain ⟨p₀, q₀, hR₀, hx₀, hd₀, hm₀, hq⟩ := h.parent (by omega)
      have hxp₀ : x = p₀ := hA.parent_left _ (by omega) _ _ hxp hx₀ hd hd₀
      subst hxp₀
      have hq₀ := (σ x q₀ hR₀ ⟨p, hx₀⟩).2
      rw [hq] at hq₀
      have e3 := hA.resp _ _ hR₀
      refine ⟨_, hy, ?_⟩
      rcases hA.edge_right q _ hy with h1 | h1 | ⟨h1, h2⟩
      · omega
      · exact of_core hA (by omega) rxy
      · rw [hA.parent_right _ (by omega) _ _ h1 hq₀ h2 (by omega)]
        exact hm₀
  back p q h y hy := by
    have hpq := h.sub hσ
    rcases hA.edge_right q y hy with hd | h0 | ⟨hyq, hd⟩
    · obtain ⟨x, hx, hm⟩ := h.back_step hσ hA hy hd
      exact ⟨x, hx, hm⟩
    · obtain ⟨z, hz⟩ : ∃ z, σ p q hpq z = ⟨y, hy⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
      have r : R z.1 y := by have := hσ _ _ hpq z; rw [hz] at this; exact this
      exact ⟨z.1, z.2, of_core hA ((hA.resp _ _ r).trans h0) r⟩
    · -- `y` is `q`'s parent: it is the image of `p`'s parent.
      obtain ⟨z, hz⟩ : ∃ z, σ p q hpq z = ⟨y, hy⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
      have r : R z.1 y := by have := hσ _ _ hpq z; rw [hz] at this; exact this
      have e1 := hA.resp _ _ r
      have e2 := hA.resp _ _ hpq
      refine ⟨z.1, z.2, ?_⟩
      rcases hA.edge_left p z.1 z.2 with h1 | h1 | ⟨h1, h2⟩
      · omega
      · exact of_core hA h1 r
      · obtain ⟨p₀, q₀, hR₀, hx₀, hd₀, hm₀, hq⟩ := h.parent (by omega)
        have hzp₀ : z.1 = p₀ := hA.parent_left _ (by omega) _ _ h1 hx₀ h2 hd₀
        subst hzp₀
        have hq₀ := (σ z.1 q₀ hR₀ ⟨p, hx₀⟩).2
        rw [hq] at hq₀
        have e3 := hA.resp _ _ hR₀
        rw [hA.parent_right _ (by omega) _ _ hyq hq₀ hd (by omega)]
        exact hm₀

end LayerMatch

/-- **Layered assembly.** If `R` is a counting bisimulation under `E` and
`G`, `H` are layered-assemblable along `R`, then `G ≅ H` respecting `E`. -/
theorem iso_of_layeredAssemblable {E R : V → W → Prop} {dG : V → ℕ} {dH : W → ℕ}
    (hR : IsCountingBisim G H E R) (hA : LayeredAssemblable G H R dG dH) :
    Nonempty (Iso G H E) := by
  choose σ hσ using hR.matching
  refine iso_iff_bisim_bijectiveRel.2 ⟨_, LayerMatch.isBisim (σ := σ) hσ hR hA, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := LayerMatch.total (σ := σ) hσ hA x
    exact ⟨y, hy, fun y' hy' => (hy.functional hσ hA y' hy').symm⟩
  · intro y
    obtain ⟨x, hx⟩ := LayerMatch.surjective (σ := σ) hσ hA y
    exact ⟨x, hx, fun x' hx' => (hx.injective hσ hA x' hx').symm⟩

/-! ### Distances, and their invariance under isomorphism -/

/-- `WalkN G n x y`: a walk of length `n` from `x` to `y`. -/
inductive WalkN (G : Digraph V) : ℕ → V → V → Prop
  | nil (x : V) : WalkN G 0 x x
  | snoc {n : ℕ} {x y z : V} : WalkN G n x y → G.Adj y z → WalkN G (n + 1) x z

/-- The distance from the set `P` to `y` (0 if `y` is unreachable; the class
below rules that out). -/
noncomputable def dist (G : Digraph V) (P : V → Prop) (y : V) : ℕ :=
  sInf {n | ∃ x, P x ∧ WalkN G n x y}

theorem WalkN.map (e : V ≃ W) (he : ∀ a b, G.Adj a b → H.Adj (e a) (e b)) {n : ℕ} {x y : V}
    (h : WalkN G n x y) : WalkN H n (e x) (e y) := by
  induction h with
  | nil x => exact .nil _
  | snoc _ hyz ih => exact .snoc ih (he _ _ hyz)

theorem dist_eq_zero_of_mem {P : V → Prop} {y : V} (hy : P y) : dist G P y = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨y, hy, .nil y⟩)

/-- Distances are invariant under an adjacency-preserving bijection that maps
the source set to the source set. -/
theorem dist_map (e : V ≃ W) (he : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) {P : V → Prop}
    {Q : W → Prop} (hP : ∀ a, Q (e a) ↔ P a) (y : V) : dist H Q (e y) = dist G P y := by
  unfold dist
  congr 1
  ext n
  constructor
  · rintro ⟨x', hx', hw⟩
    refine ⟨e.symm x', ?_, ?_⟩
    · rw [← hP, e.apply_symm_apply]; exact hx'
    · have := hw.map e.symm (fun a b hab => by
        rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact hab)
      simpa using this
  · rintro ⟨x, hx, hw⟩
    exact ⟨e x, (hP x).2 hx, hw.map e (fun a b => (he a b).1)⟩

/-- Counting bisimilarity is carried along adjacency-preserving bijections of
both sides. -/
theorem countingBisimilar_map {V' W' : Type*} {G' : Digraph V'} {H' : Digraph W'}
    (e₁ : V ≃ W) (h₁ : ∀ a b, G.Adj a b ↔ H.Adj (e₁ a) (e₁ b))
    (e₂ : V' ≃ W') (h₂ : ∀ a b, G'.Adj a b ↔ H'.Adj (e₂ a) (e₂ b))
    {E : V → V' → Prop} {E' : W → W' → Prop} (hE : ∀ x y, E x y → E' (e₁ x) (e₂ y))
    {a : V} {a' : V'} (h : CountingBisimilar G G' E a a') :
    CountingBisimilar H H' E' (e₁ a) (e₂ a') := by
  refine IsCountingBisim.le_countingBisimilar
    (R := fun b b' => CountingBisimilar G G' E (e₁.symm b) (e₂.symm b')) ⟨?_, ?_⟩
    (by simpa using h)
  · intro b b' hb
    have := hE _ _ (isCountingBisim_countingBisimilar.sub _ _ hb)
    simpa using this
  · intro b b' hb
    obtain ⟨σ, hσ⟩ := isCountingBisim_countingBisimilar.matching _ _ hb
    let τ₁ : succ H b ≃ succ G (e₁.symm b) :=
      { toFun := fun z => ⟨e₁.symm z.1, (h₁ _ _).2 (by simpa using z.2)⟩
        invFun := fun z => ⟨e₁ z.1, by simpa using (h₁ _ _).1 z.2⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp) }
    let τ₂ : succ G' (e₂.symm b') ≃ succ H' b' :=
      { toFun := fun z => ⟨e₂ z.1, by simpa using (h₂ _ _).1 z.2⟩
        invFun := fun z => ⟨e₂.symm z.1, (h₂ _ _).2 (by simpa using z.2)⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp) }
    refine ⟨τ₁.trans (σ.trans τ₂), fun z => ?_⟩
    simpa [τ₁, τ₂] using hσ (τ₁ z)

theorem individualiseList_map₂ {L : Type*} (e : V ≃ W) {κ₁ : V → L} {κ₂ : W → L}
    (hκ : ∀ a, κ₂ (e a) = κ₁ a) (as : List V) (x y : V) :
    individualiseList (labelRel κ₂ κ₂) ((as.map e).zip (as.map e)) (e x) (e y) ↔
      individualiseList (labelRel κ₁ κ₁) (as.zip as) x y := by
  induction as with
  | nil => simp [individualiseList, labelRel, hκ]
  | cons a as ih =>
    simp only [List.map_cons, List.zip_cons_cons, individualiseList, individualise, ih,
      e.apply_eq_iff_eq]

/-- **Pinning is invariant under isomorphism**: `f a` is pinned in `H` after
individualising `f(as)` iff `a` is pinned in `G` after individualising `as`. -/
theorem pinned_map {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (f : Iso G H (labelRel κ₁ κ₂)) (a : V) :
    Pinned H κ₂ (as.map f.toEquiv) (f.toEquiv a) ↔ Pinned G κ₁ as a := by
  have hκ : ∀ a, κ₂ (f.toEquiv a) = κ₁ a := fun a => (f.compat a).symm
  have hadj : ∀ a b, G.Adj a b ↔ H.Adj (f.toEquiv a) (f.toEquiv b) := f.map_adj
  have hadj' : ∀ a b, H.Adj a b ↔ G.Adj (f.toEquiv.symm a) (f.toEquiv.symm b) := by
    intro a b; rw [hadj]; simp
  have hE : ∀ x y, individualiseList (labelRel κ₂ κ₂)
      ((as.map f.toEquiv).zip (as.map f.toEquiv)) x y →
      individualiseList (labelRel κ₁ κ₁) (as.zip as) (f.toEquiv.symm x) (f.toEquiv.symm y) := by
    intro x y hxy
    rw [← individualiseList_map₂ f.toEquiv hκ]
    simpa using hxy
  have key : ∀ x y, CountingBisimilar H H (individualiseList (labelRel κ₂ κ₂)
      ((as.map f.toEquiv).zip (as.map f.toEquiv))) (f.toEquiv x) (f.toEquiv y) ↔
      CountingBisimilar G G (individualiseList (labelRel κ₁ κ₁) (as.zip as)) x y := by
    intro x y
    constructor
    · intro h
      have := countingBisimilar_map f.toEquiv.symm hadj' f.toEquiv.symm hadj' hE h
      simpa using this
    · intro h
      exact countingBisimilar_map f.toEquiv hadj f.toEquiv hadj
        (fun x y hxy => (individualiseList_map₂ f.toEquiv hκ as x y).2 hxy) h
  constructor
  · intro hp a'
    exact ⟨fun h => f.toEquiv.injective ((hp _).1 ((key _ _).2 h)),
      fun h => f.toEquiv.injective ((hp _).2 ((key _ _).2 h))⟩
  · intro hp b'
    obtain ⟨a', rfl⟩ := f.toEquiv.surjective b'
    exact ⟨fun h => congrArg _ ((hp a').1 ((key _ _).1 h)),
      fun h => congrArg _ ((hp a').2 ((key _ _).1 h))⟩

/-! ### The class and the decision theorem -/

/-- The layer of each node: its distance from the nodes pinned after
individualising `as`. -/
noncomputable def layer (G : Digraph V) {L : Type*} (κ : V → L) (as : List V) : V → ℕ :=
  dist G (Pinned G κ as)

/-- A labelling with each node's layer added. -/
def withLayer {L : Type*} (κ : V → L) (d : V → ℕ) : V → L × ℕ :=
  fun a => (κ a, d a)

/-- `G`, labelled by `κ`, is **layered after `as`**: layer 0 is exactly the
pinned nodes, nodes outside it have a unique parent in the layer below, every
node is reached from layer 0 going down one layer at a time, and every edge
goes down one layer, into layer 0, or back up to the node's parent. -/
structure LayeredAfter (G : Digraph V) {L : Type*} (κ : V → L) (as : List V) : Prop where
  zero : ∀ y, layer G κ as y = 0 → Pinned G κ as y
  parent : ∀ y, layer G κ as y ≠ 0 → ∀ x x', G.Adj x y → G.Adj x' y →
    layer G κ as y = layer G κ as x + 1 → layer G κ as y = layer G κ as x' + 1 → x = x'
  reach : ∀ y, ∃ r, layer G κ as r = 0 ∧
    Relation.ReflTransGen (LayerStep G (layer G κ as)) r y
  edge : ∀ a c, G.Adj a c → layer G κ as c = layer G κ as a + 1 ∨ layer G κ as c = 0 ∨
    (G.Adj c a ∧ layer G κ as a = layer G κ as c + 1)

/-- The equivalence function of the decision theorem: labels with layers,
`as` individualised against `bs`. -/
noncomputable def layeredRel (G : Digraph V) (H : Digraph W) {L : Type*} (κ₁ : V → L)
    (κ₂ : W → L) (as : List V) (bs : List W) : V → W → Prop :=
  individualiseList (labelRel (withLayer κ₁ (layer G κ₁ as)) (withLayer κ₂ (layer H κ₂ bs)))
    (as.zip bs)

/-- **Completeness.** If `G` is layered after `as` and `f : G ≅ H`, the
conditions hold for `bs = f(as)`. -/
theorem layeredAssemblable_of_iso {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (hG : LayeredAfter G κ₁ as) (f : Iso G H (labelRel κ₁ κ₂)) :
    LayeredAssemblable G H
      (CountingBisimilar G H (layeredRel G H κ₁ κ₂ as (as.map f.toEquiv)))
      (layer G κ₁ as) (layer H κ₂ (as.map f.toEquiv)) := by
  have hd : ∀ a, layer H κ₂ (as.map f.toEquiv) (f.toEquiv a) = layer G κ₁ as a :=
    fun a => dist_map f.toEquiv f.map_adj (pinned_map f) a
  have hadj : ∀ a b, G.Adj a b ↔ H.Adj (f.toEquiv a) (f.toEquiv b) := f.map_adj
  let f' : Iso G H (labelRel (withLayer κ₁ (layer G κ₁ as))
      (withLayer κ₂ (layer H κ₂ (as.map f.toEquiv)))) :=
    { toEquiv := f.toEquiv
      map_adj := f.map_adj
      compat := fun a => Prod.ext (f.compat a) (hd a).symm }
  have hb : ∀ a, layer G κ₁ as a = 0 → BiUnique (CountingBisimilar G H
      (layeredRel G H κ₁ κ₂ as (as.map f.toEquiv))) a (f.toEquiv a) := by
    intro a ha
    have hp := hG.zero a ha
    have hp' : Pinned G (withLayer κ₁ (layer G κ₁ as)) as a := by
      intro a'
      have hmono : ∀ x y, individualiseList (labelRel (withLayer κ₁ (layer G κ₁ as))
          (withLayer κ₁ (layer G κ₁ as))) (as.zip as) x y →
          individualiseList (labelRel κ₁ κ₁) (as.zip as) x y :=
        fun x y => individualiseList_mono (fun x y h => congrArg Prod.fst h) _
      exact ⟨fun h => (hp a').1 (h.mono hmono), fun h => (hp a').2 (h.mono hmono)⟩
    exact hp'.biUnique f'
  refine
    { resp := fun a b h => by
        have h1 : labelRel (withLayer κ₁ (layer G κ₁ as))
            (withLayer κ₂ (layer H κ₂ (as.map f.toEquiv))) a b :=
          individualiseList_le _ (isCountingBisim_countingBisimilar.sub _ _ h)
        exact congrArg Prod.snd h1
      core_left := fun a ha => ⟨_, hb a ha⟩
      core_right := fun b hb0 => ?_
      parent_left := hG.parent
      parent_right := fun y hy x x' hx hx' e1 e2 => ?_
      reach_left := hG.reach
      reach_right := fun y => ?_
      edge_left := hG.edge
      edge_right := fun a c h => ?_ }
  · obtain ⟨a, rfl⟩ := f.toEquiv.surjective b
    rw [hd] at hb0
    exact ⟨a, hb a hb0⟩
  · obtain ⟨y, rfl⟩ := f.toEquiv.surjective y
    obtain ⟨x, rfl⟩ := f.toEquiv.surjective x
    obtain ⟨x', rfl⟩ := f.toEquiv.surjective x'
    rw [hd] at hy
    rw [hd, hd] at e1
    rw [hd, hd] at e2
    exact congrArg _ (hG.parent y hy x x' ((hadj _ _).2 hx) ((hadj _ _).2 hx') e1 e2)
  · obtain ⟨y, rfl⟩ := f.toEquiv.surjective y
    obtain ⟨r, hr, hp⟩ := hG.reach y
    refine ⟨f.toEquiv r, by rw [hd]; exact hr, ?_⟩
    induction hp with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨(hadj _ _).1 hbc.1, by rw [hd, hd]; exact hbc.2⟩
  · obtain ⟨a, rfl⟩ := f.toEquiv.surjective a
    obtain ⟨c, rfl⟩ := f.toEquiv.surjective c
    rw [hd, hd]
    rcases hG.edge a c ((hadj _ _).2 h) with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨(hadj _ _).1 h1, h2⟩)

/-- **Isomorphism for graphs layered after `k` individualisations.** If `G` is
layered after `as`, then for every `H`, `G ≅ H` iff some tuple `bs` of `H` of
the same length makes the layered-assembly conditions hold for counting
bisimilarity, with labels extended by layers and `as` individualised against
`bs`. Both layerings are computed from their own graph. -/
theorem iso_iff_exists_layered {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (as : List V)
    (hG : LayeredAfter G κ₁ as) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      ∃ bs : List W, bs.length = as.length ∧
        LayeredAssemblable G H (CountingBisimilar G H (layeredRel G H κ₁ κ₂ as bs))
          (layer G κ₁ as) (layer H κ₂ bs) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨as.map f.toEquiv, List.length_map _, layeredAssemblable_of_iso hG f⟩
  · rintro ⟨bs, -, h⟩
    obtain ⟨g⟩ := iso_of_layeredAssemblable isCountingBisim_countingBisimilar h
    refine ⟨g.mono fun a b h => ?_⟩
    have h1 : labelRel (withLayer κ₁ (layer G κ₁ as)) (withLayer κ₂ (layer H κ₂ bs)) a b :=
      individualiseList_le _ h
    exact congrArg Prod.fst h1

/-- **`IR_k` is inside the class**: if `G` is discrete after `as`, every node
is pinned, so every layer is 0. -/
theorem DiscreteAfter.layeredAfter {L : Type*} {κ : V → L} {as : List V}
    (hd : DiscreteAfter G κ as) : LayeredAfter G κ as := by
  have hp : ∀ y, Pinned G κ as y :=
    fun y a' => ⟨fun h => (hd _ _ h).symm, fun h => hd _ _ h⟩
  have h0 : ∀ y, layer G κ as y = 0 := fun y => dist_eq_zero_of_mem (hp y)
  exact
    { zero := fun y _ => hp y
      parent := fun y hy => absurd (h0 y) hy
      reach := fun y => ⟨y, h0 y, .refl⟩
      edge := fun a c _ => Or.inr (Or.inl (h0 c)) }

end MetaGraph
