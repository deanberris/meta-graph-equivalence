import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# The meta-graph

Given two directed graphs `G : Digraph V` and `H : Digraph W` and an
*equivalence function* `E : V → W → Prop` (which pairs of nodes are allowed
to be matched; for labelled graphs typically "same label"), the meta-graph
has the pairs `V × W` as nodes, with an edge `(a, b) ⟶ (a', b')` when

* `E a b` holds on the source pair, and
* `a ⟶ a'` in `G` and `b ⟶ b'` in `H`.

With `E = ⊤` this is exactly the tensor (categorical) product `G × H`.

We also define, relative to the same parameter `E`:

* `IsBisim G H E R` : `R` is a bisimulation between `G` and `H` contained in `E`;
* `Iso G H E`       : an isomorphism `V ≃ W` that respects `E`.

The main results live in `MetaGraph.IsoBisim` and `MetaGraph.Counterexample`.
-/

namespace MetaGraph

variable {V W : Type*}

/-- The meta-graph of `G` and `H` with respect to the equivalence function `E`. -/
def metaGraph (G : Digraph V) (H : Digraph W) (E : V → W → Prop) : Digraph (V × W) where
  Adj p q := E p.1 p.2 ∧ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2

@[simp]
theorem metaGraph_adj (G : Digraph V) (H : Digraph W) (E : V → W → Prop) (p q : V × W) :
    (metaGraph G H E).Adj p q ↔ E p.1 p.2 ∧ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 :=
  Iff.rfl

/-- The "equality" equivalence function for labelled graphs: two nodes may be
matched iff their labels are equal. -/
def labelRel {L : Type*} (lG : V → L) (lH : W → L) : V → W → Prop :=
  fun a b => lG a = lH b

/-- `R` is a bisimulation between `G` and `H` under the equivalence function `E`:
every related pair satisfies `E`, and each step on one side can be matched by a
step on the other side that lands in a related pair. -/
structure IsBisim (G : Digraph V) (H : Digraph W) (E : V → W → Prop)
    (R : V → W → Prop) : Prop where
  sub : ∀ a b, R a b → E a b
  forth : ∀ a b, R a b → ∀ a', G.Adj a a' → ∃ b', H.Adj b b' ∧ R a' b'
  back : ∀ a b, R a b → ∀ b', H.Adj b b' → ∃ a', G.Adj a a' ∧ R a' b'

/-- An isomorphism of digraphs that respects the equivalence function `E`
(for labelled graphs with `E a b := label a = label b`, a label-preserving
isomorphism; for `E = ⊤`, a plain digraph isomorphism). -/
structure Iso (G : Digraph V) (H : Digraph W) (E : V → W → Prop) extends V ≃ W where
  map_adj : ∀ a a', G.Adj a a' ↔ H.Adj (toFun a) (toFun a')
  compat : ∀ a, E a (toFun a)

/-- Bisimulation phrased purely in terms of the meta-graph: `R`, viewed as a set
of meta-nodes, lies inside `E` and every `G`-step (resp. `H`-step) out of a
meta-node in `R` is the projection of a meta-edge into `R`. -/
def IsMetaClosed (G : Digraph V) (H : Digraph W) (E : V → W → Prop)
    (R : V → W → Prop) : Prop :=
  ∀ p : V × W, R p.1 p.2 →
    E p.1 p.2 ∧
    (∀ a', G.Adj p.1 a' → ∃ q, (metaGraph G H E).Adj p q ∧ q.1 = a' ∧ R q.1 q.2) ∧
    (∀ b', H.Adj p.2 b' → ∃ q, (metaGraph G H E).Adj p q ∧ q.2 = b' ∧ R q.1 q.2)

/-- Bisimulations under `E` are exactly the meta-closed sets of meta-nodes. So
computing (the greatest) bisimulation is a computation on the meta-graph alone. -/
theorem isBisim_iff_isMetaClosed (G : Digraph V) (H : Digraph W) (E : V → W → Prop)
    (R : V → W → Prop) : IsBisim G H E R ↔ IsMetaClosed G H E R := by
  constructor
  · intro h ⟨a, b⟩ hab
    refine ⟨h.sub a b hab, ?_, ?_⟩
    · intro a' ha'
      obtain ⟨b', hb', hr⟩ := h.forth a b hab a' ha'
      exact ⟨(a', b'), ⟨h.sub a b hab, ha', hb'⟩, rfl, hr⟩
    · intro b' hb'
      obtain ⟨a', ha', hr⟩ := h.back a b hab b' hb'
      exact ⟨(a', b'), ⟨h.sub a b hab, ha', hb'⟩, rfl, hr⟩
  · intro h
    refine ⟨fun a b hab => (h (a, b) hab).1, ?_, ?_⟩
    · intro a b hab a' ha'
      obtain ⟨⟨x, y⟩, ⟨-, -, hy⟩, rfl, hr⟩ := (h (a, b) hab).2.1 a' ha'
      exact ⟨y, hy, hr⟩
    · intro a b hab b' hb'
      obtain ⟨⟨x, y⟩, ⟨-, hx, -⟩, rfl, hr⟩ := (h (a, b) hab).2.2 b' hb'
      exact ⟨x, hx, hr⟩

/-- Two nodes are bisimilar under `E` if some bisimulation under `E` relates them. -/
def Bisimilar (G : Digraph V) (H : Digraph W) (E : V → W → Prop) (a : V) (b : W) : Prop :=
  ∃ R, IsBisim G H E R ∧ R a b

/-- Bisimilarity is itself a bisimulation (the greatest one). -/
theorem isBisim_bisimilar (G : Digraph V) (H : Digraph W) (E : V → W → Prop) :
    IsBisim G H E (Bisimilar G H E) where
  sub := fun _ _ ⟨_, hR, hab⟩ => hR.sub _ _ hab
  forth := fun a b ⟨R, hR, hab⟩ a' ha' =>
    let ⟨b', hb', hr⟩ := hR.forth a b hab a' ha'
    ⟨b', hb', R, hR, hr⟩
  back := fun a b ⟨R, hR, hab⟩ b' hb' =>
    let ⟨a', ha', hr⟩ := hR.back a b hab b' hb'
    ⟨a', ha', R, hR, hr⟩

theorem IsBisim.le_bisimilar {G : Digraph V} {H : Digraph W} {E : V → W → Prop}
    {R : V → W → Prop} (h : IsBisim G H E R) {a : V} {b : W} (hab : R a b) :
    Bisimilar G H E a b :=
  ⟨R, h, hab⟩

/-- Weakening the equivalence function preserves bisimulations. -/
theorem IsBisim.mono {G : Digraph V} {H : Digraph W} {E E' : V → W → Prop}
    {R : V → W → Prop} (h : IsBisim G H E R) (hE : ∀ a b, E a b → E' a b) :
    IsBisim G H E' R :=
  ⟨fun a b hab => hE a b (h.sub a b hab), h.forth, h.back⟩

end MetaGraph
