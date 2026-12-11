import MetaGraph.Ports
import MetaGraph.Counting
import MetaGraph.Extensional

/-!
# Mixed operands: commutative and ordered instructions (issue #42)

Real instruction sets mix the two cases of #39 and #38. `sub x y` takes its
operands in order. `add x y` takes them as a multiset. A `MixedGraph` gives
each node a list of operands. `comm l` says that the operation with label `l`
is commutative, and an isomorphism must then match the operand lists only up
to permutation (`MixedIso`).

Compilers canonicalise commutative operands by sorting them, for instance by
value number. This file proves that the trick is exact when two conditions hold:

* the sort key is **invariant**: every isomorphism preserves it. This holds
  whenever nodes that are counting bisimilar get equal keys
  (`key_invariant_of_countingBisimilar`), as for the one-pass colouring of #38
  (`countingBisimilar_le_countSig`), hashes included;
* the key has **no ties among distinct operands** of a commutative node
  (`NoTies`).

Then `mixedIso_iff_canon` says that a mixed isomorphism with `r ↦ s` exists iff a port
isomorphism exists between the canonical forms, where port `p` is the
`p`-th operand after sorting. By `portIso_iff` that is one parallel traversal.
Soundness (`MixedIso.ofCanon`) needs neither condition. The traversal never
accepts a wrong pair.

`noTies_of_extensional`: on extensional graphs (value numbering at a
fixpoint, #37), keys that are exactly counting bisimilarity have no ties.

Where distinct operands of a commutative node tie, the matching between them
is not forced, and a search (individualisation) may be needed. This is the
remaining case.
-/

namespace MetaGraph

/-- Each node has a list of operands. -/
structure MixedGraph (V : Type*) where
  ops : V → List V

variable {V W L C : Type*}

/-- The underlying digraph: an edge to each operand. -/
def MixedGraph.toDigraph (G : MixedGraph V) : Digraph V where
  Adj a b := b ∈ G.ops a

/-- An isomorphism respecting labels. Operand lists correspond exactly at ordered
nodes, and up to permutation at commutative ones. -/
structure MixedIso (G : MixedGraph V) (H : MixedGraph W) (κ₁ : V → L) (κ₂ : W → L)
    (comm : L → Prop) extends V ≃ W where
  label : ∀ a, κ₁ a = κ₂ (toFun a)
  ops_comm : ∀ a, comm (κ₁ a) → (H.ops (toFun a)).Perm ((G.ops a).map toFun)
  ops_ord : ∀ a, ¬ comm (κ₁ a) → H.ops (toFun a) = (G.ops a).map toFun

variable {G : MixedGraph V} {H : MixedGraph W} {κ₁ : V → L} {κ₂ : W → L} {comm : L → Prop}

/-- A mixed isomorphism is an isomorphism of the underlying digraphs. -/
def MixedIso.toIso (f : MixedIso G H κ₁ κ₂ comm) :
    Iso G.toDigraph H.toDigraph (labelRel κ₁ κ₂) where
  toEquiv := f.toEquiv
  map_adj a b := by
    show b ∈ G.ops a ↔ f.toEquiv b ∈ H.ops (f.toEquiv a)
    have hmem : f.toEquiv b ∈ H.ops (f.toEquiv a) ↔ f.toEquiv b ∈ (G.ops a).map f.toEquiv := by
      by_cases hc : comm (κ₁ a)
      · exact (f.ops_comm a hc).mem_iff
      · rw [show H.ops (f.toEquiv a) = _ from f.ops_ord a hc]
        rfl
    rw [hmem, List.mem_map_of_injective f.toEquiv.injective]
  compat a := f.label a

/-- Keys that agree on counting bisimilar nodes are invariant under every
mixed isomorphism. -/
theorem key_invariant_of_countingBisimilar {key₁ : V → C} {key₂ : W → C}
    (hkey : ∀ a b, CountingBisimilar G.toDigraph H.toDigraph (labelRel κ₁ κ₂) a b →
      key₁ a = key₂ b)
    (f : MixedIso G H κ₁ κ₂ comm) (a : V) : key₂ (f.toEquiv a) = key₁ a :=
  (hkey a _ (f.toIso.countingBisimilar a)).symm

/-! ## Canonical forms -/

variable [LinearOrder C]

/-- No two distinct operands of a commutative node have the same key. -/
def NoTies (G : MixedGraph V) (κ : V → L) (comm : L → Prop) (key : V → C) : Prop :=
  ∀ a, comm (κ a) → ∀ x ∈ G.ops a, ∀ y ∈ G.ops a, key x = key y → x = y

/-- `canon` is a canonical form of `G`. At commutative nodes it is the operands
sorted by key; elsewhere it is the operands themselves. -/
structure IsCanon (G : MixedGraph V) (κ : V → L) (comm : L → Prop) (key : V → C)
    (canon : V → List V) : Prop where
  perm : ∀ a, comm (κ a) → (canon a).Perm (G.ops a)
  sorted : ∀ a, comm (κ a) → (canon a).Pairwise fun x y => key x ≤ key y
  ord : ∀ a, ¬ comm (κ a) → canon a = G.ops a

omit [LinearOrder C] in
/-- **Extensional graphs have no ties** when equal keys mean counting
bisimilar, as for the one-pass colouring of #38 without hash collisions
(`countSig_le_countingBisimilar`). In compiler terms, after value numbering
to a fixpoint (#37), sorting commutative operands by value number is always
forced. -/
theorem noTies_of_extensional {key : W → C}
    (hext : Extensional H.toDigraph κ₂)
    (hkey : ∀ x y, key x = key y → CountingBisimilar H.toDigraph H.toDigraph (labelRel κ₂ κ₂) x y) :
    NoTies H κ₂ comm key :=
  fun _ _ x _ y _ hxy => hext x y (hkey x y hxy).bisimilar

/-- The port graph of a canonical form: port `p` is the `p`-th operand. -/
def listPortGraph (canon : V → List V) : PortGraph V ℕ where
  next a p := (canon a)[p]?

theorem listPortGraph_ext {canon₁ : V → List V} {canon₂ : W → List W} {e : V ≃ W} {a : V}
    (h : ∀ p : ℕ, (canon₂ (e a))[p]? = ((canon₁ a)[p]?).map e) :
    canon₂ (e a) = (canon₁ a).map e :=
  List.ext_getElem? fun p => by rw [h p, List.getElem?_map]

/-- **Soundness**: a port isomorphism of canonical forms is a mixed
isomorphism. This needs no condition on the keys. -/
def MixedIso.ofCanon {key₁ : V → C} {key₂ : W → C} {canon₁ : V → List V} {canon₂ : W → List W}
    (h₁ : IsCanon G κ₁ comm key₁ canon₁) (h₂ : IsCanon H κ₂ comm key₂ canon₂)
    (e : PortIso (listPortGraph canon₁) (listPortGraph canon₂) κ₁ κ₂) :
    MixedIso G H κ₁ κ₂ comm where
  toEquiv := e.toEquiv
  label := e.label
  ops_comm a hc := by
    show (H.ops (e.toEquiv a)).Perm ((G.ops a).map e.toEquiv)
    have hl : canon₂ (e.toEquiv a) = (canon₁ a).map e.toEquiv := listPortGraph_ext fun p => e.next a p
    have hc₂ : comm (κ₂ (e.toEquiv a)) := e.label a ▸ hc
    exact (h₂.perm _ hc₂).symm.trans (hl ▸ ((h₁.perm a hc).map _))
  ops_ord a hc := by
    show H.ops (e.toEquiv a) = (G.ops a).map e.toEquiv
    have hl : canon₂ (e.toEquiv a) = (canon₁ a).map e.toEquiv := listPortGraph_ext fun p => e.next a p
    have hc₂ : ¬ comm (κ₂ (e.toEquiv a)) := e.label a ▸ hc
    rw [← h₂.ord _ hc₂, ← h₁.ord a hc]
    exact hl

/-- **Completeness**: when the keys are invariant and have no ties, a mixed
isomorphism carries one canonical form onto the other. -/
theorem MixedIso.canon_eq {key₁ : V → C} {key₂ : W → C} {canon₁ : V → List V}
    {canon₂ : W → List W} (h₁ : IsCanon G κ₁ comm key₁ canon₁) (h₂ : IsCanon H κ₂ comm key₂ canon₂)
    (ht₂ : NoTies H κ₂ comm key₂) (f : MixedIso G H κ₁ κ₂ comm)
    (hkey : ∀ a, key₂ (f.toEquiv a) = key₁ a) (a : V) :
    canon₂ (f.toEquiv a) = (canon₁ a).map f.toEquiv := by
  by_cases hc : comm (κ₁ a)
  · have hc₂ : comm (κ₂ (f.toEquiv a)) := f.label a ▸ hc
    have hp : (canon₂ (f.toEquiv a)).Perm ((canon₁ a).map f.toEquiv) :=
      (h₂.perm _ hc₂).trans ((f.ops_comm a hc).trans ((h₁.perm a hc).map _).symm)
    refine hp.eq_of_pairwise (le := fun x y => key₂ x ≤ key₂ y) ?_ (h₂.sorted _ hc₂) ?_
    · intro x y hx _ hxy hyx
      have hy : y ∈ canon₂ (f.toEquiv a) := hp.symm.subset ‹_›
      exact ht₂ _ hc₂ x ((h₂.perm _ hc₂).subset hx) y ((h₂.perm _ hc₂).subset hy)
        (le_antisymm hxy hyx)
    · rw [List.pairwise_map]
      refine (h₁.sorted a hc).imp fun {x y} hxy => ?_
      rw [hkey, hkey]
      exact hxy
  · have hc₂ : ¬ comm (κ₂ (f.toEquiv a)) := f.label a ▸ hc
    rw [h₂.ord _ hc₂, h₁.ord a hc]
    exact f.ops_ord a hc

/-- **Canonicalising commutative operands is exact.** When the canonical forms
use invariant keys, and `H`'s keys have no ties among distinct operands of a
commutative node, then `G ≅ H` with `r ↦ s` iff the canonical port graphs are
isomorphic with `r ↦ s`. That is one parallel traversal (`portIso_iff`). -/
theorem mixedIso_iff_canon {key₁ : V → C} {key₂ : W → C} {canon₁ : V → List V}
    {canon₂ : W → List W} (h₁ : IsCanon G κ₁ comm key₁ canon₁) (h₂ : IsCanon H κ₂ comm key₂ canon₂)
    (ht₂ : NoTies H κ₂ comm key₂)
    (hinv : ∀ f : MixedIso G H κ₁ κ₂ comm, ∀ a, key₂ (f.toEquiv a) = key₁ a) (r : V) (s : W) :
    (∃ f : MixedIso G H κ₁ κ₂ comm, f.toEquiv r = s) ↔
      ∃ e : PortIso (listPortGraph canon₁) (listPortGraph canon₂) κ₁ κ₂, e.toEquiv r = s := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨{ toEquiv := f.toEquiv, label := f.label, next := fun a p => ?_ }, hf⟩
    show (canon₂ (f.toEquiv a))[p]? = ((canon₁ a)[p]?).map f.toEquiv
    rw [f.canon_eq h₁ h₂ ht₂ (hinv f) a, List.getElem?_map]
  · rintro ⟨e, he⟩
    exact ⟨MixedIso.ofCanon h₁ h₂ e, he⟩

end MetaGraph
