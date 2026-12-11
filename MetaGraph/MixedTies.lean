import MetaGraph.Mixed
import MetaGraph.RankRefinement

/-!
# Resolving ties among commutative operands (issue #45)

`mixedIso_iff_canon` needs keys with no ties among distinct operands of a
commutative node. Ties have two sources, and this file handles both.

**Keys that are too coarse.** A colouring that treats every operand list as
a multiset gives `sub x y` and `sub y x` the same key. A *mixed signature*
hashes ordered operands in order and commutative ones as a multiset. This
file proves that any well-defined mixed signature on a graph with no
infinite forward path (a DAG) is invariant under every mixed isomorphism
(`key_invariant_of_mixedWellDefined`), so it can serve as the sort key. The
Pia kernel `rank_colours_mixed` computes one.

**Genuine symmetry.** `add a b` with `a` and `b` distinct but
interchangeable leaves the matching open. **Individualisation** decides it:
fix any node `b` of `H` and mark it, then try each candidate `a` of `G`.
`mixedIso_iff_mark` shows `G ≅ H` iff some `a` gives an isomorphism of the
marked graphs. Marking only refines the labels, so the keys split further,
and the search recurses until no tie is left. The search is exponential in
the number of marks; the number of marks needed is measured in
`bench/test_mixed.py`.
-/

namespace MetaGraph

variable {V W L C : Type*} {G : MixedGraph V} {H : MixedGraph W} {κ₁ : V → L} {κ₂ : W → L}
  {comm : L → Prop}

/-! ## Order-aware keys -/

/-- A key computed from the label and the operands' keys: in order at
ordered nodes, as a multiset at commutative ones. -/
def MixedWellDefined (G : MixedGraph V) (H : MixedGraph W) (κ₁ : V → L) (κ₂ : W → L)
    (comm : L → Prop) (key₁ : V → C) (key₂ : W → C) : Prop :=
  ∀ a b, κ₁ a = κ₂ b →
    (comm (κ₁ a) → ((G.ops a).map key₁).Perm ((H.ops b).map key₂)) →
    (¬ comm (κ₁ a) → (G.ops a).map key₁ = (H.ops b).map key₂) →
    key₁ a = key₂ b

/-- **Mixed signatures are invariant**: on a graph with no infinite forward
path, every mixed isomorphism preserves a well-defined mixed signature. So
it is a valid sort key for `mixedIso_iff_canon`, and it separates `sub x y`
from `sub y x`. -/
theorem key_invariant_of_mixedWellDefined {key₁ : V → C} {key₂ : W → C}
    (hG : ForwardWF G.toDigraph) (hw : MixedWellDefined G H κ₁ κ₂ comm key₁ key₂)
    (f : MixedIso G H κ₁ κ₂ comm) (a : V) : key₂ (f.toEquiv a) = key₁ a := by
  induction a using hG.induction with
  | _ a ih =>
    have hmap : ((G.ops a).map f.toEquiv).map key₂ = (G.ops a).map key₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun x hx => ih x hx
    refine (hw a (f.toEquiv a) (f.label a) (fun hc => ?_) (fun hc => ?_)).symm
    · rw [← hmap]
      exact ((f.ops_comm a hc).map key₂).symm
    · rw [← hmap]
      exact (congrArg (List.map key₂) (f.ops_ord a hc)).symm

/-! ## Individualisation -/

/-- Mark the node `a`: its label becomes unique. -/
def mark (κ : V → L) (a : V) : V → L × Prop := fun x => (κ x, x = a)

/-- **Individualisation is exact.** For any node `b` of `H`, `G ≅ H` with
`r ↦ s` iff, for some node `a` of `G`, the graphs with `a` and `b` marked
are isomorphic with `r ↦ s`. Commutativity follows the original label. -/
theorem mixedIso_iff_mark (b : W) (r : V) (s : W) :
    (∃ f : MixedIso G H κ₁ κ₂ comm, f.toEquiv r = s) ↔
      ∃ a : V, ∃ f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1),
        f.toEquiv r = s := by
  constructor
  · rintro ⟨f, hf⟩
    have hl : ∀ x, mark κ₁ (f.toEquiv.symm b) x = mark κ₂ b (f.toEquiv x) := by
      intro x
      refine Prod.ext (f.label x) (propext ⟨fun h => ?_, fun h => ?_⟩)
      · show f.toEquiv x = b
        have h' : x = f.toEquiv.symm b := h
        rw [h', Equiv.apply_symm_apply]
      · show x = f.toEquiv.symm b
        have h' : f.toEquiv x = b := h
        rw [← h', Equiv.symm_apply_apply]
    exact ⟨f.toEquiv.symm b, ⟨f.toEquiv, hl, f.ops_comm, f.ops_ord⟩, hf⟩
  · rintro ⟨a, f, hf⟩
    exact ⟨⟨f.toEquiv, fun x => congrArg Prod.fst (f.label x), f.ops_comm, f.ops_ord⟩, hf⟩

end MetaGraph
