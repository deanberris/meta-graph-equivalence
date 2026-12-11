import MetaGraph.MixedSearch

/-!
# A class where the tie search never backtracks: twins (issue #49)

Two distinct nodes are *twins* when they have the same label, the same
operand list, and are used the same number of times by every commutative
node and by no ordered node. Two copies of one value consumed only by
commutative operations are twins.

* `twinSwap`: swapping twins is an automorphism.
* `mixedIso_iff_mark_of_twins`: if every node with the candidate's key is
  the candidate or a twin of it, that one candidate decides isomorphism.
  So on graphs whose ties are all between twins the search of #45 never
  backtracks: one pass per mark.

The Pia kernel `twins` checks the condition (it compares the user lists,
which is the same as comparing the counts).
-/

namespace MetaGraph

variable {V W L C : Type*} {G : MixedGraph V} {H : MixedGraph W} {κ₁ : V → L} {κ₂ : W → L}
  {comm : L → Prop}

/-- Same label, same operands, used alike: by commutative nodes equally
often, by ordered nodes never. -/
structure Twins [DecidableEq V] (G : MixedGraph V) (κ : V → L) (comm : L → Prop) (x y : V) :
    Prop where
  label : κ x = κ y
  ops : G.ops x = G.ops y
  users_comm : ∀ p, comm (κ p) → (G.ops p).count x = (G.ops p).count y
  users_ord : ∀ p, ¬ comm (κ p) → x ∉ G.ops p ∧ y ∉ G.ops p

variable [DecidableEq V]

/-- **Swapping twins is an automorphism.** -/
def twinSwap {x y : V} (h : Twins G κ₁ comm x y) : MixedIso G G κ₁ κ₁ comm where
  toEquiv := Equiv.swap x y
  label a := by
    show κ₁ a = κ₁ (Equiv.swap x y a)
    by_cases hx : a = x
    · rw [hx, Equiv.swap_apply_left]; exact h.label
    · by_cases hy : a = y
      · rw [hy, Equiv.swap_apply_right]; exact h.label.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  ops_comm a hc := by
    show (G.ops (Equiv.swap x y a)).Perm ((G.ops a).map (Equiv.swap x y))
    have hops : G.ops (Equiv.swap x y a) = G.ops a := by
      by_cases hx : a = x
      · rw [hx, Equiv.swap_apply_left]; exact h.ops.symm
      · by_cases hy : a = y
        · rw [hy, Equiv.swap_apply_right]; exact h.ops
        · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    rw [hops, List.perm_iff_count]
    intro z
    have hz : z = Equiv.swap x y (Equiv.swap x y z) := (Equiv.swap_apply_self x y z).symm
    conv_rhs => rw [hz, List.count_map_of_injective _ _ (Equiv.swap x y).injective]
    by_cases hx : z = x
    · rw [hx, Equiv.swap_apply_left]; exact h.users_comm a hc
    · by_cases hy : z = y
      · rw [hy, Equiv.swap_apply_right]; exact (h.users_comm a hc).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  ops_ord a hc := by
    show G.ops (Equiv.swap x y a) = (G.ops a).map (Equiv.swap x y)
    have hops : G.ops (Equiv.swap x y a) = G.ops a := by
      by_cases hx : a = x
      · rw [hx, Equiv.swap_apply_left]; exact h.ops.symm
      · by_cases hy : a = y
        · rw [hy, Equiv.swap_apply_right]; exact h.ops
        · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    rw [hops]
    have hmem := h.users_ord a hc
    conv_lhs => rw [← List.map_id (G.ops a)]
    refine List.map_congr_left fun z hz => ?_
    have hx : z ≠ x := fun e => hmem.1 (e ▸ hz)
    have hy : z ≠ y := fun e => hmem.2 (e ▸ hz)
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    rfl

/-- **No backtracking when ties are twins.** Suppose the keys are
invariant, the root's key differs from the candidate's, and every node
with the candidate's key is the candidate or a twin of it. Then the
candidate decides isomorphism. -/
theorem mixedIso_iff_mark_of_twins {key₁ : V → C} {key₂ : W → C} {r : V} {s : W}
    (hinv : ∀ (f : MixedIso G H κ₁ κ₂ comm) (x : V), key₂ (f.toEquiv x) = key₁ x)
    {a : V} {b : W} (hab : key₁ a = key₂ b) (hr : key₁ r ≠ key₁ a)
    (htw : ∀ y, key₁ y = key₁ a → y = a ∨ Twins G κ₁ comm a y) :
    (∃ f : MixedIso G H κ₁ κ₂ comm, f.toEquiv r = s) ↔
      ∃ f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1), f.toEquiv r = s := by
  constructor
  · rintro ⟨f, hf⟩
    have hk : key₁ (f.toEquiv.symm b) = key₁ a := by
      rw [hab, ← hinv f (f.toEquiv.symm b), Equiv.apply_symm_apply]
    have hmark : ∃ f' : MixedIso G H (mark κ₁ (f.toEquiv.symm b)) (mark κ₂ b)
        (fun l => comm l.1), f'.toEquiv r = s :=
      ⟨f.marked (f.toEquiv.apply_symm_apply b), hf⟩
    rcases htw _ hk with h | h
    · rw [h] at hmark
      exact hmark
    · have hra : r ≠ a := fun e => hr (e ▸ rfl)
      have hrb : r ≠ f.toEquiv.symm b := fun e => hr (e ▸ hk)
      exact mark_of_automorphism (twinSwap h)
        (Equiv.swap_apply_of_ne_of_ne hra hrb) (Equiv.swap_apply_left _ _) hmark
  · rintro ⟨f, hf⟩
    exact ⟨f.unmark, hf⟩

end MetaGraph
