import MetaGraph.Counting

/-!
# When the fixpoint alone decides isomorphism

Write `CB` for counting bisimilarity (the greatest counting bisimulation,
computed as a fixpoint on the meta-graph). Every isomorphism lies inside `CB`
(`Iso.countingBisimilar`), so:

* `not_iso_of_left_unmatched` / `not_iso_of_right_unmatched`: if some node has
  no `CB`-partner, the graphs are not isomorphic;
* `iso_of_countingBisimilar_bijectiveRel`: if `CB` is a bijection, it *is* an
  isomorphism;
* `iso_iff_bijectiveRel_of_functional`: if `CB` leaves each node of `G` at
  most one candidate (the refinement is *discrete* on `G`), then isomorphism
  holds **iff** `CB` is a bijection.

On such instances no bijection search is needed: isomorphism is decided by
the polynomial fixpoint alone. The search over bijections is only needed when
some node keeps two or more candidates.

`iso_iff_exists_individualise` is the branching step of
individualisation-refinement: pick any `a₀`, try each `CB`-candidate `b₀`, and
give the pair `(a₀, b₀)` a private colour by strengthening `E`. If after `d`
such steps every branch is discrete, the whole procedure costs
`n^d · poly(n)`.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

theorem not_iso_of_left_unmatched (a : V) (h : ∀ b, ¬ CountingBisimilar G H E a b) :
    ¬ Nonempty (Iso G H E) :=
  fun ⟨f⟩ => h _ (f.countingBisimilar a)

theorem not_iso_of_right_unmatched (b : W) (h : ∀ a, ¬ CountingBisimilar G H E a b) :
    ¬ Nonempty (Iso G H E) :=
  fun ⟨f⟩ => h (f.toEquiv.symm b) (by simpa using f.countingBisimilar (f.toEquiv.symm b))

/-- If counting bisimilarity is itself a bijective relation, the graphs are
isomorphic. -/
theorem iso_of_countingBisimilar_bijectiveRel
    (h : BijectiveRel (CountingBisimilar G H E)) : Nonempty (Iso G H E) :=
  iso_iff_bisim_bijectiveRel.2 ⟨_, isCountingBisim_countingBisimilar.isBisim, h⟩

/-- **Discrete refinement decides isomorphism.** If every node of `G` has at most
one counting-bisimilar partner, then `G ≅ H` iff counting bisimilarity is a
bijection. -/
theorem iso_iff_bijectiveRel_of_functional
    (hfun : ∀ a b b', CountingBisimilar G H E a b → CountingBisimilar G H E a b' → b = b') :
    Nonempty (Iso G H E) ↔ BijectiveRel (CountingBisimilar G H E) := by
  refine ⟨fun ⟨f⟩ => ⟨fun a => ⟨f.toEquiv a, f.countingBisimilar a,
      fun b hb => hfun a b _ hb (f.countingBisimilar a)⟩, fun b => ⟨f.toEquiv.symm b, ?_, ?_⟩⟩,
    iso_of_countingBisimilar_bijectiveRel⟩
  · simpa using f.countingBisimilar (f.toEquiv.symm b)
  · intro a ha
    have := hfun a b _ ha (f.countingBisimilar a)
    rw [this, Equiv.symm_apply_apply]

/-- An isomorphism respecting a stronger equivalence function respects a weaker one. -/
def Iso.mono {E' : V → W → Prop} (f : Iso G H E) (hE : ∀ a b, E a b → E' a b) :
    Iso G H E' where
  toEquiv := f.toEquiv
  map_adj := f.map_adj
  compat a := hE _ _ (f.compat a)

/-- `E` with the pair `(a₀, b₀)` individualised: `a₀` may only match `b₀`, and
`b₀` only `a₀`. -/
def individualise (E : V → W → Prop) (a₀ : V) (b₀ : W) : V → W → Prop :=
  fun a b => E a b ∧ (a = a₀ ↔ b = b₀)

/-- **Individualisation step.** For any node `a₀`, `G ≅ H` iff for some
counting-bisimilar candidate `b₀` of `a₀`, there is an isomorphism respecting
`E` with `(a₀, b₀)` individualised. Only `CB`-candidates need to be tried. -/
theorem iso_iff_exists_individualise (a₀ : V) :
    Nonempty (Iso G H E) ↔
      ∃ b₀, CountingBisimilar G H E a₀ b₀ ∧ Nonempty (Iso G H (individualise E a₀ b₀)) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv a₀, f.countingBisimilar a₀,
      ⟨{ toEquiv := f.toEquiv, map_adj := f.map_adj, compat := fun a => ⟨f.compat a, ?_⟩ }⟩⟩
    exact ⟨fun h => h ▸ rfl, fun h => f.toEquiv.injective h⟩
  · rintro ⟨b₀, -, ⟨f⟩⟩
    exact ⟨f.mono fun _ _ h => h.1⟩

end MetaGraph
