import MetaGraph.IsoBisim

/-!
# The bijection condition cannot be dropped

Both examples are unlabelled (all nodes carry the same label), so the
equivalence function is "labels are equal", which always holds here.

1. `loop1` (one node with a self-loop) vs `cycle2` (a 2-cycle): every node is
   bisimilar to every node, but the graphs are not isomorphic (sizes differ).
2. `loops2` (two nodes, each with a self-loop) vs `cycle2`: the same, and now
   the node sets *are* in bijection, yet the graphs are still not isomorphic.
   So "bisimilar + same number of nodes" is not enough either: the bijection
   must itself be the bisimulation, as in `iso_iff_bisim_bijective`.
-/

namespace MetaGraph.Counterexample

/-- One node with a self-loop. -/
def loop1 : Digraph Unit where
  Adj _ _ := True

/-- The directed 2-cycle `0 ⇄ 1`. -/
def cycle2 : Digraph (Fin 2) where
  Adj a b := a ≠ b

/-- Two nodes, each with a self-loop and nothing else. -/
def loops2 : Digraph (Fin 2) where
  Adj a b := a = b

/-- The equivalence function "equal labels", with every node labelled `()`. -/
def labelEq {V W : Type*} : V → W → Prop :=
  labelRel (fun _ : V => ()) (fun _ : W => ())

theorem labelEq_true {V W : Type*} (a : V) (b : W) : labelEq a b := rfl

/-- The total relation is a bisimulation whenever every node of both graphs has
an outgoing edge and `E` always holds. -/
theorem isBisim_top {V W : Type*} {G : Digraph V} {H : Digraph W}
    (hG : ∀ a, ∃ a', G.Adj a a') (hH : ∀ b, ∃ b', H.Adj b b') :
    IsBisim G H labelEq (fun _ _ => True) where
  sub a b _ := labelEq_true a b
  forth _ b _ _ _ := let ⟨b', hb'⟩ := hH b; ⟨b', hb', trivial⟩
  back a _ _ _ _ := let ⟨a', ha'⟩ := hG a; ⟨a', ha', trivial⟩

theorem cycle2_out (b : Fin 2) : ∃ b', cycle2.Adj b b' :=
  ⟨b + 1, show b ≠ b + 1 by revert b; decide⟩

/-! ### Example 1: self-loop vs 2-cycle -/

theorem loop1_cycle2_bisimilar (a : Unit) (b : Fin 2) : Bisimilar loop1 cycle2 labelEq a b :=
  (isBisim_top (fun _ => ⟨(), trivial⟩) cycle2_out).le_bisimilar trivial

theorem loop1_cycle2_not_iso : ¬ Nonempty (Iso loop1 cycle2 labelEq) := by
  rintro ⟨f⟩
  have : f.toEquiv.symm 0 = f.toEquiv.symm 1 := Subsingleton.elim _ _
  exact absurd (f.toEquiv.symm.injective this) (by decide)

/-! ### Example 2: two self-loops vs 2-cycle (same number of nodes) -/

theorem loops2_cycle2_bisimilar (a b : Fin 2) : Bisimilar loops2 cycle2 labelEq a b :=
  (isBisim_top (fun a => ⟨a, rfl⟩) cycle2_out).le_bisimilar trivial

theorem loops2_cycle2_not_iso : ¬ Nonempty (Iso loops2 cycle2 labelEq) := by
  rintro ⟨f⟩
  exact ((f.map_adj 0 0).1 rfl) rfl

/-- **The bijection cannot be dropped.** There are graphs on the same node set
where every node is bisimilar (under label equality) to every node, yet the
graphs are not isomorphic. -/
theorem bijection_cannot_be_dropped :
    ∃ (G H : Digraph (Fin 2)),
      (∀ a b, Bisimilar G H labelEq a b) ∧ Nonempty (Fin 2 ≃ Fin 2) ∧
      ¬ Nonempty (Iso G H labelEq) :=
  ⟨loops2, cycle2, loops2_cycle2_bisimilar, ⟨Equiv.refl _⟩, loops2_cycle2_not_iso⟩

/-- Consequently, "bisimulation under equality" does not imply isomorphism. -/
theorem not_bisim_imp_iso :
    ¬ ∀ (G H : Digraph (Fin 2)),
      (∃ R, IsBisim G H labelEq R ∧ (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b)) →
      Nonempty (Iso G H labelEq) := by
  intro h
  refine loops2_cycle2_not_iso (h _ _ ⟨fun _ _ => True,
    isBisim_top (fun a => ⟨a, rfl⟩) cycle2_out, fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩)

end MetaGraph.Counterexample
