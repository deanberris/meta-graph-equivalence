import MetaGraph.Rooted

/-!
# Colour counts suffice for undirected layered graphs (issue #30)

`iso_iff_exists_layered` decides isomorphism for a graph `G` that is layered
after a tuple. It needs a local check on *both* sides. This file shows that,
for **undirected** (symmetric) finite graphs layered after the empty tuple,
the check on `H`'s side is implied by **colour counts** alone. So colour
refinement (counting bisimilarity) by itself identifies these graphs:

    G ≅ H  ⟺  for every a, #{a' | a ≈_G a'} = #{b | a ≈ b}, and
              for every b, #{b' | b ≈_H b'} = #{a | a ≈ b},

where `≈_G`, `≈_H` and `≈` are counting bisimilarity of `G` with itself,
`H` with itself, and `G` with `H`. In code, these are equal colour counts in
the stable refinement of `G ⊎ H`. This is a formal instance of the
amenability results of Arvind, Köbler, Rattan and Verbitsky. It is
`identified_of_layeredAfter`.

The symmetry is needed. For digraphs with successor-only refinement, the
graph with pinned `p`, `q`, edges `p → x`, `q → y` and sinks `x`, `y` has the
same counts as `p → x`, `q → x` with `y` isolated, but they are not
isomorphic.

Along the way: counting bisimilarity has a converse and composes
(`CountingBisimilar.symm`, `CountingBisimilar.trans`).
-/

namespace MetaGraph

variable {V W U : Type*} {G : Digraph V} {H : Digraph W} {K : Digraph U}

/-! ### Converse and composition -/

theorem IsCountingBisim.symm {E : V → W → Prop} {R : V → W → Prop}
    (h : IsCountingBisim G H E R) :
    IsCountingBisim H G (fun b a => E a b) (fun b a => R a b) where
  sub b a hab := h.sub a b hab
  matching b a hab := by
    obtain ⟨σ, hσ⟩ := h.matching a b hab
    refine ⟨σ.symm, fun y => ?_⟩
    have := hσ (σ.symm y)
    rwa [Equiv.apply_symm_apply] at this

theorem CountingBisimilar.symm {E : V → W → Prop} {a : V} {b : W}
    (h : CountingBisimilar G H E a b) : CountingBisimilar H G (fun b a => E a b) b a :=
  let ⟨_, hR, hab⟩ := h
  hR.symm.le_countingBisimilar hab

theorem CountingBisimilar.trans {E₁ : V → W → Prop} {E₂ : W → U → Prop} {E₃ : V → U → Prop}
    (hE : ∀ a b c, E₁ a b → E₂ b c → E₃ a c) {a : V} {b : W} {c : U}
    (h₁ : CountingBisimilar G H E₁ a b) (h₂ : CountingBisimilar H K E₂ b c) :
    CountingBisimilar G K E₃ a c := by
  refine IsCountingBisim.le_countingBisimilar
    (R := fun a c => ∃ b, CountingBisimilar G H E₁ a b ∧ CountingBisimilar H K E₂ b c)
    ⟨fun a c ⟨b, hab, hbc⟩ => hE a b c (isCountingBisim_countingBisimilar.sub _ _ hab)
      (isCountingBisim_countingBisimilar.sub _ _ hbc), fun a c ⟨b, hab, hbc⟩ => ?_⟩ ⟨b, h₁, h₂⟩
  obtain ⟨σ₁, hσ₁⟩ := isCountingBisim_countingBisimilar.matching _ _ hab
  obtain ⟨σ₂, hσ₂⟩ := isCountingBisim_countingBisimilar.matching _ _ hbc
  exact ⟨σ₁.trans σ₂, fun x => ⟨_, hσ₁ x, hσ₂ (σ₁ x)⟩⟩

theorem countingBisimilar_refl {L : Type*} (κ : V → L) (a : V) :
    CountingBisimilar G G (labelRel κ κ) a a :=
  IsCountingBisim.le_countingBisimilar (R := Eq)
    ⟨fun _ _ h => h ▸ rfl, fun _ _ h => h ▸ ⟨Equiv.refl _, fun _ => rfl⟩⟩ rfl

/-! ### Walks: reversal and transfer -/

theorem WalkN.uncons {n : ℕ} {x y : V} (h : WalkN G (n + 1) x y) :
    ∃ x₁, G.Adj x x₁ ∧ WalkN G n x₁ y := by
  generalize hm : n + 1 = m at h
  induction h generalizing n with
  | nil => omega
  | @snoc k a b c hw hbc ih =>
    cases k with
    | zero =>
      cases hw
      obtain rfl : n = 0 := by omega
      exact ⟨c, hbc, .nil _⟩
    | succ k =>
      obtain rfl : n = k + 1 := by omega
      obtain ⟨x₁, h₁, h₂⟩ := ih (n := k) rfl
      exact ⟨x₁, h₁, h₂.snoc hbc⟩

theorem WalkN.reverse (hs : ∀ a b, G.Adj a b → G.Adj b a) {n : ℕ} {x y : V} (h : WalkN G n x y) :
    WalkN G n y x := by
  induction h with
  | nil => exact .nil _
  | snoc _ hbc ih => exact ih.cons (hs _ _ hbc)

/-- A walk out of `a` is matched, step by step, by a walk out of any
`R`-partner of `a`; its end inherits a property along `R`. -/
theorem walkN_transfer {E R : V → W → Prop} (hR : IsCountingBisim G H E R)
    {P : V → Prop} {Q : W → Prop} (hPQ : ∀ x y, R x y → P x → Q y) :
    ∀ (n : ℕ) {a : V} {b : W} {x : V}, R a b → WalkN G n a x → P x →
      ∃ y, WalkN H n b y ∧ Q y
  | 0, _, b, _, hab, hw, hx => by
    cases hw
    exact ⟨b, .nil _, hPQ _ _ hab hx⟩
  | n + 1, a, b, x, hab, hw, hx => by
    obtain ⟨a₁, ha₁, hw₁⟩ := hw.uncons
    obtain ⟨σ, hσ⟩ := hR.matching a b hab
    obtain ⟨y, hy, hQ⟩ := walkN_transfer hR hPQ n (hσ ⟨a₁, ha₁⟩) hw₁ hx
    exact ⟨y, hy.cons (σ ⟨a₁, ha₁⟩).2, hQ⟩

/-! ### The identification theorem -/

section Identification

variable [Finite V] [Finite W] {L : Type*} {κ₁ : V → L} {κ₂ : W → L}

/-- Equal colour counts: each node has as many partners across as its colour
class has members on its own side. -/
def ColourCounts (G : Digraph V) (H : Digraph W) (κ₁ : V → L) (κ₂ : W → L) : Prop :=
  (∀ a, Nat.card {a' // CountingBisimilar G G (labelRel κ₁ κ₁) a a'} =
    Nat.card {b // CountingBisimilar G H (labelRel κ₁ κ₂) a b}) ∧
  ∀ b, Nat.card {b' // CountingBisimilar H H (labelRel κ₂ κ₂) b b'} =
    Nat.card {a // CountingBisimilar G H (labelRel κ₁ κ₂) a b}

omit [Finite V] [Finite W] in
theorem pinned_nil_iff {κ : V → L} {a : V} :
    Pinned G κ [] a ↔ ∀ a', CountingBisimilar G G (labelRel κ κ) a a' → a' = a := by
  constructor
  · exact fun h a' => (h a').1
  · intro h a'
    refine ⟨h a', fun h' => h a' ?_⟩
    exact h'.symm.mono fun x y hxy => hxy.symm

omit [Finite V] [Finite W] in
/-- Along a counting bisimilarity with equal colour counts, being pinned is
preserved in both directions. -/
theorem pinned_iff_of_counts (hc : ColourCounts G H κ₁ κ₂) {a : V} {b : W}
    (hab : CountingBisimilar G H (labelRel κ₁ κ₂) a b) :
    Pinned G κ₁ [] a ↔ Pinned H κ₂ [] b := by
  rw [pinned_nil_iff, pinned_nil_iff]
  constructor
  · intro ha b' hb'
    have hone : Nat.card {b // CountingBisimilar G H (labelRel κ₁ κ₂) a b} = 1 := by
      rw [← hc.1 a, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext ((ha _ x.2).trans (ha _ y.2).symm)⟩,
        ⟨⟨a, countingBisimilar_refl κ₁ a⟩⟩⟩
    have hab' : CountingBisimilar G H (labelRel κ₁ κ₂) a b' :=
      hab.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hb'
    have := (Nat.card_eq_one_iff_unique.1 hone).1
    exact congrArg Subtype.val (this.elim ⟨b', hab'⟩ ⟨b, hab⟩)
  · intro hb a' ha'
    have hone : Nat.card {a // CountingBisimilar G H (labelRel κ₁ κ₂) a b} = 1 := by
      rw [← hc.2 b, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext ((hb _ x.2).trans (hb _ y.2).symm)⟩,
        ⟨⟨b, countingBisimilar_refl κ₂ b⟩⟩⟩
    have ha'b : CountingBisimilar G H (labelRel κ₁ κ₂) a' b :=
      ha'.symm.trans (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂) hab
    have := (Nat.card_eq_one_iff_unique.1 hone).1
    exact congrArg Subtype.val (this.elim ⟨a', ha'b⟩ ⟨a, hab⟩)

omit [Finite V] [Finite W] in
/-- On symmetric graphs, equal colour counts preserve layers. -/
theorem layer_eq_of_counts (hGs : ∀ a b, G.Adj a b → G.Adj b a)
    (hHs : ∀ a b, H.Adj a b → H.Adj b a)
    (hc : ColourCounts G H κ₁ κ₂) {a : V} {b : W}
    (hab : CountingBisimilar G H (labelRel κ₁ κ₂) a b) :
    layer H κ₂ [] b = layer G κ₁ [] a := by
  unfold layer dist
  congr 1
  ext n
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨x, hx, hP⟩ := walkN_transfer isCountingBisim_countingBisimilar.symm
      (P := Pinned H κ₂ []) (Q := Pinned G κ₁ [])
      (fun y x hxy hy => (pinned_iff_of_counts hc hxy).2 hy) n hab (hw.reverse hHs) hy
    exact ⟨x, hP, hx.reverse hGs⟩
  · rintro ⟨x, hx, hw⟩
    obtain ⟨y, hy, hQ⟩ := walkN_transfer isCountingBisim_countingBisimilar
      (P := Pinned G κ₁ []) (Q := Pinned H κ₂ [])
      (fun x y hxy hx => (pinned_iff_of_counts hc hxy).1 hx) n hab (hw.reverse hGs) hx
    exact ⟨y, hQ, hy.reverse hHs⟩

omit [Finite W] in
/-- Every node has a partner across, when colour counts are equal. -/
theorem exists_partner_left (hc : ColourCounts G H κ₁ κ₂) (a : V) :
    ∃ b, CountingBisimilar G H (labelRel κ₁ κ₂) a b := by
  have h : 0 < Nat.card {a' // CountingBisimilar G G (labelRel κ₁ κ₁) a a'} :=
    Nat.card_pos_iff.2 ⟨⟨⟨a, countingBisimilar_refl κ₁ a⟩⟩, inferInstance⟩
  rw [hc.1 a] at h
  obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 h).1
  exact ⟨b, hb⟩

omit [Finite V] in
theorem exists_partner_right (hc : ColourCounts G H κ₁ κ₂) (b : W) :
    ∃ a, CountingBisimilar G H (labelRel κ₁ κ₂) a b := by
  have h : 0 < Nat.card {b' // CountingBisimilar H H (labelRel κ₂ κ₂) b b'} :=
    Nat.card_pos_iff.2 ⟨⟨⟨b, countingBisimilar_refl κ₂ b⟩⟩, inferInstance⟩
  rw [hc.2 b] at h
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 h).1
  exact ⟨a, ha⟩

omit [Finite V] [Finite W] in
/-- A pinned node and its partner are a bi-unique pair. -/
theorem biUnique_of_counts (hc : ColourCounts G H κ₁ κ₂) {a : V} {b : W}
    (hab : CountingBisimilar G H (labelRel κ₁ κ₂) a b) (ha : Pinned G κ₁ [] a) :
    BiUnique (CountingBisimilar G H (labelRel κ₁ κ₂)) a b := by
  have hb := (pinned_iff_of_counts hc hab).1 ha
  refine ⟨hab, fun b' hb' => ?_, fun a' ha' => ?_⟩
  · have := (pinned_iff_of_counts hc hb').1 ha
    have hbb' : CountingBisimilar H H (labelRel κ₂ κ₂) b b' :=
      hab.symm.trans (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂) hb'
    exact (pinned_nil_iff.1 hb) b' hbb'
  · have haa' : CountingBisimilar G G (labelRel κ₁ κ₁) a a' :=
      hab.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm) ha'.symm
    exact (pinned_nil_iff.1 ha) a' haa'

/-- **Colour refinement identifies undirected graphs layered after no
individualisation**: for symmetric finite `G` with `LayeredAfter G κ₁ []`
and any symmetric finite `H`, equal colour counts give `G ≅ H`. -/
theorem iso_of_colourCounts (hGs : ∀ a b, G.Adj a b → G.Adj b a)
    (hHs : ∀ a b, H.Adj a b → H.Adj b a)
    (hG : LayeredAfter G κ₁ []) (hc : ColourCounts G H κ₁ κ₂) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) := by
  set R := CountingBisimilar G H (labelRel κ₁ κ₂) with hRdef
  have hR : IsCountingBisim G H (labelRel κ₁ κ₂) R := isCountingBisim_countingBisimilar
  have hd : ∀ a b, R a b → layer H κ₂ [] b = layer G κ₁ [] a :=
    fun a b hab => layer_eq_of_counts hGs hHs hc hab
  -- the preimage of a successor of `b`, for `R a b`
  have back : ∀ a b, R a b → ∀ c, H.Adj b c → ∃ u, G.Adj a u ∧ R u c := by
    intro a b hab c hbc
    obtain ⟨σ, hσ⟩ := hR.matching a b hab
    refine ⟨(σ.symm ⟨c, hbc⟩).1, (σ.symm ⟨c, hbc⟩).2, ?_⟩
    have := hσ (σ.symm ⟨c, hbc⟩)
    rwa [Equiv.apply_symm_apply] at this
  refine iso_of_layeredAssemblable hR (dG := layer G κ₁ []) (dH := layer H κ₂ [])
    { resp := fun a b hab => (hd a b hab).symm
      core_left := fun a ha => ?_
      core_right := fun b hb => ?_
      parent_left := hG.parent
      parent_right := fun y hy x x' hx hx' e1 e2 => ?_
      reach_left := hG.reach
      reach_right := fun y => ?_
      edge_left := hG.edge
      edge_right := fun b c hbc => ?_ }
  · obtain ⟨b, hab⟩ := exists_partner_left hc a
    exact ⟨b, biUnique_of_counts hc hab (hG.zero a ha)⟩
  · obtain ⟨a, hab⟩ := exists_partner_right hc b
    exact ⟨a, biUnique_of_counts hc hab (hG.zero a (by rw [← hd a b hab]; exact hb))⟩
  · obtain ⟨a, hay⟩ := exists_partner_right hc y
    -- pull `x` and `x'` back along `y`'s matching with `a`: both land on
    -- neighbours of `a` one layer down, which `G`'s parent condition makes equal
    obtain ⟨σ, hσ⟩ := hR.matching a y hay
    have hσx := hσ (σ.symm ⟨x, hHs _ _ hx⟩)
    have hσx' := hσ (σ.symm ⟨x', hHs _ _ hx'⟩)
    rw [Equiv.apply_symm_apply] at hσx hσx'
    have hv : (σ.symm ⟨x, hHs _ _ hx⟩).1 = (σ.symm ⟨x', hHs _ _ hx'⟩).1 :=
      hG.parent a (by rw [← hd a y hay]; exact hy) _ _ (hGs _ _ (σ.symm ⟨x, hHs _ _ hx⟩).2)
        (hGs _ _ (σ.symm ⟨x', hHs _ _ hx'⟩).2)
        (by rw [← hd a y hay, ← hd _ x hσx]; exact e1)
        (by rw [← hd a y hay, ← hd _ x' hσx']; exact e2)
    have := congrArg σ (Subtype.ext hv)
    simpa using congrArg Subtype.val this
  · -- induction on the layer
    suffices ∀ n y, layer H κ₂ [] y = n → ∃ r, layer H κ₂ [] r = 0 ∧
        Relation.ReflTransGen (LayerStep H (layer H κ₂ [])) r y from this _ y rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hyn
      by_cases h0 : n = 0
      · exact ⟨y, hyn.trans h0, .refl⟩
      obtain ⟨a, hay⟩ := exists_partner_right hc y
      obtain ⟨r, hr, hp⟩ := hG.reach a
      have ha0 : layer G κ₁ [] a ≠ 0 := by rw [← hd a y hay, hyn]; exact h0
      -- the last step into `a`
      obtain ⟨u, -, hua⟩ : ∃ u, Relation.ReflTransGen (LayerStep G (layer G κ₁ [])) r u ∧
          LayerStep G (layer G κ₁ []) u a := by
        rcases Relation.ReflTransGen.cases_tail hp with rfl | h
        · exact absurd hr ha0
        · exact h
      obtain ⟨σ, hσ⟩ := hR.matching a y hay
      let x := σ ⟨u, hGs _ _ hua.1⟩
      have hux : R u x.1 := hσ ⟨u, hGs _ _ hua.1⟩
      have hlx : layer H κ₂ [] y = layer H κ₂ [] x.1 + 1 := by
        rw [hd a y hay, hd u _ hux]; exact hua.2
      obtain ⟨r', hr', hp'⟩ := ih (layer H κ₂ [] x.1) (by omega) x.1 rfl
      exact ⟨r', hr', hp'.tail ⟨hHs _ _ x.2, hlx⟩⟩
  · obtain ⟨a, hab⟩ := exists_partner_right hc b
    obtain ⟨u, hau, huc⟩ := back a b hab c hbc
    rw [hd a b hab, hd u c huc]
    rcases hG.edge a u hau with h | h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hHs _ _ hbc, h⟩)

/-- **Identification**, as an equivalence: for symmetric finite `G` layered
after the empty tuple and any symmetric finite `H`, `G ≅ H` iff colour
counts agree. -/
theorem identified_of_layeredAfter (hGs : ∀ a b, G.Adj a b → G.Adj b a)
    (hHs : ∀ a b, H.Adj a b → H.Adj b a)
    (hG : LayeredAfter G κ₁ []) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔ ColourCounts G H κ₁ κ₂ := by
  refine ⟨fun ⟨f⟩ => ⟨fun a => ?_, fun b => ?_⟩, iso_of_colourCounts hGs hHs hG⟩
  · -- `b ↦ f⁻¹ b` matches partners across with the colour class of `a`
    have hf : ∀ a', CountingBisimilar G H (labelRel κ₁ κ₂) a' (f.toEquiv a') :=
      f.countingBisimilar
    refine Nat.card_congr
      { toFun := fun x => ⟨f.toEquiv x.1, x.2.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) (hf _)⟩
        invFun := fun y => ⟨f.toEquiv.symm y.1, ?_⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    have h := (hf (f.toEquiv.symm y.1)).symm
    rw [Equiv.apply_symm_apply] at h
    exact y.2.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm) h
  · have hf : ∀ a', CountingBisimilar G H (labelRel κ₁ κ₂) a' (f.toEquiv a') :=
      f.countingBisimilar
    refine Nat.card_congr
      { toFun := fun x => ⟨f.toEquiv.symm x.1, ?_⟩
        invFun := fun y => ⟨f.toEquiv y.1, ?_⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    · have h := hf (f.toEquiv.symm x.1)
      rw [Equiv.apply_symm_apply] at h
      exact h.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm) x.2.symm
    · have := y.2.symm.trans (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂) (hf y.1)
      exact this

end Identification

end MetaGraph
