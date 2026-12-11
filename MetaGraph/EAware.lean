import MetaGraph.Difunctional

/-!
# E-aware pruning

The refinement history in `MetaGraph.Abstraction` ignores `E`. Here `E`
supplies the colouring, and the pruning step needs no abstract solve.

* `bisimilar_iff_prune_coarser`: for any `E ≤ E'`, bisimilarity inside `E`
  is unchanged when `E` is cut down to the pairs that are bisimilar inside
  `E'`.
* `bisimilar_iff_prune_labels`: the case where `E'` is `labelRel κ₁ κ₂` for
  some labelling with `E ≤ labelRel κ₁ κ₂`. Then the cut is "same colour in
  the stable partition of `G ⊎ H` refined from `κ₁, κ₂`". This is what
  ordinary partition refinement computes.
  - The finest such labelling colours each node by its connected component
    in the bipartite graph of `E`.
  - Both sides of the theorem have the same shape, so the step can be
    repeated on the pruned relation until nothing changes.
-/

namespace MetaGraph

variable {V W : Type*}

/-- **Pruning by a coarser relation.** If `E ≤ E'`, the greatest bisimulation
inside `E` lies inside the greatest one inside `E'`. So cutting `E` down to
`Bisimilar G H E'` loses nothing. -/
theorem bisimilar_iff_prune_coarser (G : Digraph V) (H : Digraph W) {E E' : V → W → Prop}
    (hE : ∀ a b, E a b → E' a b) {a : V} {b : W} :
    Bisimilar G H E a b ↔ Bisimilar G H (fun a b => E a b ∧ Bisimilar G H E' a b) a b := by
  constructor
  · intro h
    have hB := isBisim_bisimilar G H E
    refine IsBisim.le_bisimilar (R := Bisimilar G H E) ⟨?_, hB.forth, hB.back⟩ h
    intro a b hab
    exact ⟨hB.sub a b hab, (hB.mono hE).le_bisimilar hab⟩
  · rintro ⟨R, hR, hab⟩
    exact (hR.mono fun a b h => h.1).le_bisimilar hab

/-- **E-aware pruning by colours.** If every pair of `E` has equal labels,
then bisimilarity inside `E` is unchanged when `E` is cut down to pairs whose
nodes are bisimilar in the labelled disjoint union `G ⊎ H`. In other words,
the pairs are cut to those in the same block of the stable partition refined
from the labels. -/
theorem bisimilar_iff_prune_labels {L : Type*} (G : Digraph V) (H : Digraph W)
    {E : V → W → Prop} (κ₁ : V → L) (κ₂ : W → L) (hE : ∀ a b, E a b → κ₁ a = κ₂ b)
    {a : V} {b : W} :
    Bisimilar G H E a b ↔
      Bisimilar G H (fun a b => E a b ∧
        Bisimilar (sumGraph G H) (sumGraph G H)
          (labelRel (Sum.elim κ₁ κ₂) (Sum.elim κ₁ κ₂)) (.inl a) (.inr b)) a b := by
  rw [bisimilar_iff_prune_coarser G H (E' := labelRel κ₁ κ₂) hE]
  have : (fun a b => E a b ∧ Bisimilar G H (labelRel κ₁ κ₂) a b) =
      (fun a b => E a b ∧ Bisimilar (sumGraph G H) (sumGraph G H)
        (labelRel (Sum.elim κ₁ κ₂) (Sum.elim κ₁ κ₂)) (.inl a) (.inr b)) := by
    funext a b
    rw [bisimilar_iff_sum]
  rw [this]

/-- The constant labelling always qualifies, so E-aware pruning is never
weaker than structure-only refinement of `G ⊎ H`. -/
theorem bisimilar_iff_prune_structural (G : Digraph V) (H : Digraph W)
    {E : V → W → Prop} {a : V} {b : W} :
    Bisimilar G H E a b ↔
      Bisimilar G H (fun a b => E a b ∧
        Bisimilar (sumGraph G H) (sumGraph G H)
          (labelRel (Sum.elim (fun _ => ()) (fun _ => ())) (Sum.elim (fun _ => ()) (fun _ => ())))
          (.inl a) (.inr b)) a b :=
  bisimilar_iff_prune_labels G H (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl)

end MetaGraph
