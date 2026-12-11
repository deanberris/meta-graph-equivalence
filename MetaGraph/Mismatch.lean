import MetaGraph.ShapeEquiv

/-!
# The first mismatch is at the instruction (issue #58)

When two graphs are not equivalent, a comparison should say where. With
keys computed bottom-up the natural report is the *first* node, operands
first, whose key occurs nowhere in the other graph.

* `exists_first_mismatch`: on a graph with no infinite forward path, if
  some node has a property-failing key there is one all of whose
  successors pass. So "the first node without a partner" exists whenever
  any node lacks one.
* `first_mismatch_local`: at such a node, whose successors all have
  partners, no node of the other graph has the same observation once
  successors are replaced by their keys. The difference is in the node's
  own label or in how it is wired to nodes that do have partners, not
  somewhere below it.

Both hold for any `Shape`. `bench/regions.py` reports this node by its
instruction index. Its report also counts multiplicities (a key used up by
earlier nodes has no partner left), which these statements do not cover.
-/

universe u

namespace MetaGraph

variable {S : Shape.{u}} {V W C : Type u}

/-- If some node fails `P`, some node fails it while all its successors pass. -/
theorem exists_first_mismatch {out : V → S.F V} (hwf : ShapeWF S out) (P : V → Prop)
    {a : V} (ha : ¬ P a) : ∃ x, ¬ P x ∧ ∀ y, S.mem y (out x) → P y := by
  induction a using hwf.induction with
  | _ a ih =>
    by_cases h : ∀ y, S.mem y (out a) → P y
    · exact ⟨a, ha, h⟩
    · obtain ⟨y, hy, hPy⟩ : ∃ y, S.mem y (out a) ∧ ¬ P y := by
        by_contra hne
        exact h fun y hy => by_contra fun hPy => hne ⟨y, hy, hPy⟩
      exact ih y hy hPy

/-- A node whose key has no partner has no partner for its observation
either: no node of the other graph looks the same through the keys. -/
theorem first_mismatch_local {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hw : WellDef S out₁ out₂ key₁ key₂)
    {x : V} (hx : ∀ b, key₁ x ≠ key₂ b) (b : W) :
    ¬ S.sim (S.map key₁ (out₁ x)) (S.map key₂ (out₂ b)) :=
  fun h => hx b (hw x b h)

/-- The two together: if some key of the first graph is missing from the
second, there is a node whose successors' keys all occur in the second
graph but whose observation through the keys matches no node there. -/
theorem exists_local_mismatch {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hwf : ShapeWF S out₁)
    (hw : WellDef S out₁ out₂ key₁ key₂) {a : V} (ha : ∀ b, key₁ a ≠ key₂ b) :
    ∃ x, (∀ y, S.mem y (out₁ x) → ∃ b, key₁ y = key₂ b) ∧
      ∀ b, ¬ S.sim (S.map key₁ (out₁ x)) (S.map key₂ (out₂ b)) := by
  obtain ⟨x, hx, hsucc⟩ := exists_first_mismatch hwf (fun x => ∃ b, key₁ x = key₂ b)
    (a := a) (fun ⟨b, hb⟩ => ha b hb)
  exact ⟨x, hsucc, first_mismatch_local hw fun b hb => hx ⟨b, hb⟩⟩

end MetaGraph
