import MetaGraph.IsoBisim

/-!
# Ordered operands: rooted port graphs are deterministic (issue #39)

Instruction operands are positional: `sub x y` is not `sub y x`. Model this by
labelling each edge with its **port** (operand position), with at most one
edge per node and port: a `PortGraph` is a partial function
`next : V → P → Option V`. Edges follow `E`-classes of instructions through
the node labels `κ`.

From a pair of roots `(r, s)` there is then only one way to match: follow the
same port from both sides. `PairReach r s` is the set of pairs reached that
way, and it is the whole story:

* `PairReach.le`: every port bisimulation relating the roots contains it;
* `portBisimilar_iff`: the roots are port bisimilar iff every reached pair
  agrees on its label and on which ports are present;
* `portIso_iff`: if every node of `G` is reachable from the root, `G ≅ H` with
  `r ↦ s` iff, in addition, the reached pairs form a **bijection**;
* `portIso_unique`: there is at most one isomorphism with `r ↦ s`;
* `PortIso.toIso`: a port isomorphism is an isomorphism of the underlying
  digraphs (`toDigraph`) that respects the labels.

So isomorphism of rooted graphs with ordered operands needs no search and no
CSE: one parallel traversal from the roots, failing at the first pair that
disagrees or the first node matched twice, which is linear in the edges. A
shared subexpression on one side and a duplicated one on the other is caught
as a node matched twice. The Pia kernels `port_iso` and `check_port_iso`
implement and certify the traversal.
-/

namespace MetaGraph

/-- A graph whose edges carry ports, at most one edge per node and port. -/
structure PortGraph (V P : Type*) where
  next : V → P → Option V

variable {V W P L : Type*}

/-- The underlying digraph: an edge for each port that is present. -/
def PortGraph.toDigraph (G : PortGraph V P) : Digraph V where
  Adj a b := ∃ p, G.next a p = some b

/-- Reachability along ports. -/
inductive PortGraph.Reach (G : PortGraph V P) (r : V) : V → Prop
  | root : G.Reach r r
  | step {u u' : V} (p : P) : G.Reach r u → G.next u p = some u' → G.Reach r u'

/-- A port bisimulation: related nodes have equal labels, and for each port
both have no successor or both have related successors. -/
structure IsPortBisim (G : PortGraph V P) (H : PortGraph W P) (κ₁ : V → L) (κ₂ : W → L)
    (R : V → W → Prop) : Prop where
  label : ∀ a b, R a b → κ₁ a = κ₂ b
  next : ∀ a b, R a b → ∀ p, Option.Rel R (G.next a p) (H.next b p)

def PortBisimilar (G : PortGraph V P) (H : PortGraph W P) (κ₁ : V → L) (κ₂ : W → L)
    (a : V) (b : W) : Prop :=
  ∃ R, IsPortBisim G H κ₁ κ₂ R ∧ R a b

/-- An isomorphism of port graphs that respects the labels. -/
structure PortIso (G : PortGraph V P) (H : PortGraph W P) (κ₁ : V → L) (κ₂ : W → L)
    extends V ≃ W where
  label : ∀ a, κ₁ a = κ₂ (toFun a)
  next : ∀ a p, H.next (toFun a) p = (G.next a p).map toFun

/-- The pairs reached from `(r, s)` by following the same port on both sides. -/
inductive PairReach (G : PortGraph V P) (H : PortGraph W P) (r : V) (s : W) : V → W → Prop
  | root : PairReach G H r s r s
  | step {u u' : V} {v v' : W} (p : P) : PairReach G H r s u v →
      G.next u p = some u' → H.next v p = some v' → PairReach G H r s u' v'

variable {G : PortGraph V P} {H : PortGraph W P} {κ₁ : V → L} {κ₂ : W → L} {r : V} {s : W}

/-- Every port bisimulation relating the roots contains the reached pairs:
from the roots, a port bisimulation has no choice to make. -/
theorem PairReach.le {R : V → W → Prop} (hR : IsPortBisim G H κ₁ κ₂ R) (hrs : R r s)
    {u : V} {v : W} (h : PairReach G H r s u v) : R u v := by
  induction h with
  | root => exact hrs
  | step p _ hu hv ih =>
    have := hR.next _ _ ih p
    rw [hu, hv] at this
    cases this with
    | some h => exact h

/-- The reached pairs agree: equal labels, and the same ports present. -/
def Consistent (G : PortGraph V P) (H : PortGraph W P) (κ₁ : V → L) (κ₂ : W → L)
    (r : V) (s : W) : Prop :=
  ∀ u v, PairReach G H r s u v →
    κ₁ u = κ₂ v ∧ ∀ p, (G.next u p).isSome = (H.next v p).isSome

/-- **The roots are port bisimilar iff the reached pairs agree.** -/
theorem portBisimilar_iff : PortBisimilar G H κ₁ κ₂ r s ↔ Consistent G H κ₁ κ₂ r s := by
  constructor
  · rintro ⟨R, hR, hrs⟩ u v huv
    have hR' := hR.next u v (huv.le hR hrs)
    refine ⟨hR.label u v (huv.le hR hrs), fun p => ?_⟩
    have := hR' p
    cases hu : G.next u p <;> cases hv : H.next v p <;> simp_all
  · intro hc
    refine ⟨PairReach G H r s, ⟨fun u v h => (hc u v h).1, fun u v h p => ?_⟩, .root⟩
    have hp := (hc u v h).2 p
    cases hu : G.next u p <;> cases hv : H.next v p <;> simp_all
    exact .step p h hu hv

/-- A port isomorphism sends each reached first component to its partner. -/
theorem PortIso.pairReach (f : PortIso G H κ₁ κ₂) (hf : f.toEquiv r = s) {u : V} {v : W}
    (h : PairReach G H r s u v) : f.toEquiv u = v := by
  induction h with
  | root => exact hf
  | @step u u' v v' p _ hu hv ih =>
    have := f.next u p
    simp only [Equiv.toFun_as_coe] at this
    rw [ih, hv, hu] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact this.symm

/-- **At most one isomorphism sends the root to `s`**, when every node of `G`
is reachable from the root. -/
theorem portIso_unique (hr : ∀ u, G.Reach r u) (f g : PortIso G H κ₁ κ₂)
    (hf : f.toEquiv r = s) (hg : g.toEquiv r = s) : f.toEquiv = g.toEquiv := by
  ext u
  have key : ∀ u, G.Reach r u → PairReach G H r s u (f.toEquiv u) := by
    intro u hu
    induction hu with
    | root => exact hf ▸ .root
    | @step u u' p _ hu ih =>
      refine .step p ih hu ?_
      have := f.next u p
      simp only [Equiv.toFun_as_coe] at this
      rw [this, hu]
      rfl
  rw [g.pairReach hg (key u (hr u))]

/-- **Isomorphism of rooted port graphs is one parallel traversal.** If every
node of `G` is reachable from `r`, then there is an isomorphism with `r ↦ s`
iff the reached pairs agree and form a bijection (which forces every node of
`H` to be reached from `s`). -/
theorem portIso_iff (hr : ∀ u, G.Reach r u) :
    (∃ f : PortIso G H κ₁ κ₂, f.toEquiv r = s) ↔
      Consistent G H κ₁ κ₂ r s ∧ BijectiveRel (PairReach G H r s) := by
  constructor
  · rintro ⟨f, hf⟩
    have key : ∀ u, G.Reach r u → PairReach G H r s u (f.toEquiv u) := by
      intro u hu
      induction hu with
      | root => exact hf ▸ .root
      | @step u u' p _ hu ih =>
        refine .step p ih hu ?_
        have := f.next u p
        simp only [Equiv.toFun_as_coe] at this
        rw [this, hu]
        rfl
    have hrel : ∀ u v, PairReach G H r s u v ↔ f.toEquiv u = v := fun u v =>
      ⟨f.pairReach hf, fun h => h ▸ key u (hr u)⟩
    refine ⟨fun u v h => ?_, (bijectiveRel_iff_exists_equiv _).2 ⟨f.toEquiv, hrel⟩⟩
    rw [hrel] at h
    subst h
    refine ⟨f.label u, fun p => ?_⟩
    have := f.next u p
    simp only [Equiv.toFun_as_coe] at this
    rw [this]
    cases G.next u p <;> rfl
  · rintro ⟨hc, hb⟩
    obtain ⟨e, he⟩ := (bijectiveRel_iff_exists_equiv _).1 hb
    have hpair : ∀ u, PairReach G H r s u (e u) := fun u => (he u _).2 rfl
    refine ⟨{ toEquiv := e, label := fun u => (hc u (e u) (hpair u)).1, next := ?_ },
      (he r s).1 .root⟩
    intro u p
    have hp := (hc u (e u) (hpair u)).2 p
    show H.next (e u) p = (G.next u p).map e
    cases hu : G.next u p with
    | none =>
      cases hv : H.next (e u) p with
      | none => rfl
      | some y => rw [hu, hv] at hp; simp at hp
    | some x =>
      cases hv : H.next (e u) p with
      | none => rw [hu, hv] at hp; simp at hp
      | some y =>
        simp only [Option.map_some, Option.some.injEq]
        exact ((he _ _).1 (.step p (hpair u) hu hv)).symm

/-- A port isomorphism is an isomorphism of the underlying digraphs that
respects the labels. -/
def PortIso.toIso (f : PortIso G H κ₁ κ₂) :
    Iso G.toDigraph H.toDigraph (labelRel κ₁ κ₂) where
  toEquiv := f.toEquiv
  map_adj a a' := by
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      have := f.next a p
      simp only [Equiv.toFun_as_coe] at this ⊢
      rw [this, hp]
      rfl
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      have := f.next a p
      simp only [Equiv.toFun_as_coe] at this hp
      rw [this] at hp
      cases h : G.next a p with
      | none => rw [h] at hp; cases hp
      | some x =>
        rw [h] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        rw [f.toEquiv.injective hp]
  compat a := f.label a

end MetaGraph
