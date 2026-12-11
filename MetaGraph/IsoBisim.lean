import MetaGraph.Basic

/-!
# Isomorphism = bisimulation whose matching is a bijection

The main theorem `iso_iff_bisim_bijective`: for **any** equivalence function `E`,
an `E`-respecting isomorphism exists iff some bisimulation under `E` is the graph
of a bijection `V ≃ W`.

Note that this holds for every `E`, not only for equality: what separates
isomorphism from bisimulation is the bijection requirement, while `E` only
selects which nodes may be matched (and is shared by both notions).
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

/-- The graph of an `E`-respecting isomorphism is a bisimulation under `E`. -/
theorem Iso.isBisim (f : Iso G H E) : IsBisim G H E (fun a b => f.toEquiv a = b) where
  sub := by
    rintro a b rfl
    exact f.compat a
  forth := by
    rintro a b rfl a' ha'
    exact ⟨f.toEquiv a', (f.map_adj a a').1 ha', rfl⟩
  back := by
    rintro a b rfl b' hb'
    refine ⟨f.toEquiv.symm b', ?_, by simp⟩
    rw [f.map_adj]
    simpa using hb'

/-- A bijection whose graph is a bisimulation under `E` is an `E`-respecting
isomorphism. -/
def Iso.ofBisim (e : V ≃ W) (h : IsBisim G H E (fun a b => e a = b)) : Iso G H E where
  toEquiv := e
  compat a := h.sub a (e a) rfl
  map_adj a a' := by
    constructor
    · intro ha
      obtain ⟨b', hb', rfl⟩ := h.forth a (e a) rfl a' ha
      exact hb'
    · intro hb
      obtain ⟨a'', ha'', hr⟩ := h.back a (e a) rfl (e a') hb
      rwa [e.injective hr] at ha''

/-- **Isomorphism is bisimulation plus bijection.** For any equivalence function
`E`, there is an `E`-respecting isomorphism between `G` and `H` iff there is a
bijection `e : V ≃ W` whose graph is a bisimulation under `E`. -/
theorem iso_iff_bisim_bijective :
    Nonempty (Iso G H E) ↔ ∃ e : V ≃ W, IsBisim G H E (fun a b => e a = b) :=
  ⟨fun ⟨f⟩ => ⟨f.toEquiv, f.isBisim⟩, fun ⟨e, h⟩ => ⟨Iso.ofBisim e h⟩⟩

/-- A relation is *bijective* if it is the graph of a bijection: every `a` is
related to exactly one `b` and every `b` to exactly one `a`. -/
def BijectiveRel (R : V → W → Prop) : Prop :=
  (∀ a, ∃! b, R a b) ∧ (∀ b, ∃! a, R a b)

theorem bijectiveRel_iff_exists_equiv (R : V → W → Prop) :
    BijectiveRel R ↔ ∃ e : V ≃ W, ∀ a b, R a b ↔ e a = b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose f hf hfu using h₁
    choose g hg hgu using h₂
    refine ⟨⟨f, g, fun a => (hgu (f a) a (hf a)).symm,
      fun b => (hfu (g b) b (hg b)).symm⟩, fun a b => ⟨fun h => (hfu a b h).symm, ?_⟩⟩
    rintro rfl
    exact hf a
  · rintro ⟨e, he⟩
    refine ⟨fun a => ⟨e a, (he a _).2 rfl, fun b h => ((he a b).1 h).symm⟩,
      fun b => ⟨e.symm b, (he _ b).2 (by simp), fun a h => ?_⟩⟩
    obtain rfl := (he a b).1 h
    exact (Equiv.symm_apply_apply e a).symm

/-- Relational form: isomorphism iff some bisimulation under `E` is a bijective
relation. -/
theorem iso_iff_bisim_bijectiveRel :
    Nonempty (Iso G H E) ↔ ∃ R, IsBisim G H E R ∧ BijectiveRel R := by
  rw [iso_iff_bisim_bijective]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨_, h, (bijectiveRel_iff_exists_equiv _).2 ⟨e, fun _ _ => Iff.rfl⟩⟩
  · rintro ⟨R, h, hR⟩
    obtain ⟨e, he⟩ := (bijectiveRel_iff_exists_equiv R).1 hR
    have : R = fun a b => e a = b := funext fun a => funext fun b => propext (he a b)
    exact ⟨e, this ▸ h⟩

/-- In particular, isomorphic graphs have a bisimulation relating every node. -/
theorem Iso.bisimilar (f : Iso G H E) (a : V) : Bisimilar G H E a (f.toEquiv a) :=
  f.isBisim.le_bisimilar rfl

end MetaGraph
