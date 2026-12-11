# Cost of the meta-graph approach compared with standard algorithms

Notation: `G = (V₁, E₁)`, `H = (V₂, E₂)`, `nᵢ = |Vᵢ|`, `mᵢ = |Eᵢ|`,
`n = n₁ + n₂`, `m = m₁ + m₂`. `E` is the equivalence function (which pairs
may be matched). `M = metaGraph G H E` (see `MetaGraph/Basic.lean`).

## 1. The meta-graph itself

| quantity | bound |
|---|---|
| meta-nodes | `n₁·n₂` (only the `E`-related ones matter) |
| meta-edges | `Σ_{(a,b) ∈ E} outdeg(a)·outdeg(b) ≤ m₁·m₂` |
| build time | `Θ(n₁n₂ + m₁m₂)` in the worst case |

With `E = ⊤`, `M` is exactly the tensor (categorical) product `G × H`.

## 2. Bisimulation

### Meta-graph fixpoint

`isBisim_iff_isMetaClosed` shows a bisimulation is exactly a set of meta-nodes
that is closed in `M`. The greatest one is found by deleting meta-nodes that
fail the forth or back condition until nothing changes. With counters this
costs the same as building `M`:

* For each live pair `(a,b)` and each successor `a'` of `a`, keep a counter of
  the live successors `(a',b')`. Do the same for the back direction. That is
  `O(m₁n₂ + n₁m₂)` counters.
* When a pair dies, walk its in-edges in `M` and decrement the counters. Each
  meta-edge is visited once.

Total: **`O(n₁n₂ + m₁m₂ + m₁n₂ + n₁m₂)`**, i.e. linear in `|M|`. This confirms
your claim that, for bisimulation, finding the equivalence costs no more
asymptotically than building the meta-graph.

### Partition refinement

The greatest bisimulation on the disjoint union `G ⊎ H`, starting from the
partition induced by labels:

* Kanellakis–Smolka (1983/1990): `O(m·n)`.
* Paige–Tarjan (1987): **`O(m log n)`**, with an output of size `O(n)` (one
  block per class).

### Comparison

* When `m₁ ≈ m₂ ≈ m`, the meta-graph costs `Θ(m²)` against `O(m log n)` for
  partition refinement. For deciding bisimilarity when `E` is label equality
  (an equivalence relation), partition refinement is strictly better, in both
  time and the size of its output.
* Where the meta-graph has an edge: **`E` does not have to be an equivalence
  relation.** Partition refinement needs an initial *partition*. A
  non-transitive `E`, such as a similarity threshold, a tolerance relation or
  a subtyping relation, gives no partition, and refinement cannot even start.
  The meta-graph fixpoint works for any `E : V → W → Prop`. This is the same
  regime in which simulation algorithms work on pairs: Henzinger–Henzinger–Kopke
  is `O(m·n)`.
* The meta-graph also gives you every matching pair explicitly, which is what
  a search for an isomorphism then consumes (see below).

## 3. Isomorphism

### What the Lean development says

`iso_iff_bisim_bijective`: an `E`-respecting isomorphism exists iff some
bijection `e : V₁ ≃ V₂` has a graph that is a bisimulation under `E`.
`Iso.bisimilar`: the graph of every isomorphism lies inside the greatest
bisimulation.

So for isomorphism, the meta-graph fixpoint is a **sound polynomial filter**:
it deletes pairs that no isomorphism can use. After the filter you still have
to *search* for a bijection inside the surviving pairs whose graph is itself
closed. That search is where the difficulty of graph isomorphism lives. The
best known bound is quasi-polynomial (Babai 2016), so "finding the isomorphism
is as fast as building the meta-graph" cannot hold in general unless GI ∈ P.
What it does give is a fast filter.

### Association-graph approach

The association graph (Ambler et al. 1973; Barrow–Burstall 1976) has nodes
for the compatible pairs `(a,b)`, and joins `(a,b)–(a',b')` when `a ≠ a'`,
`b ≠ b'`, and **`a→a' ⇔ b→b'`** (likewise `a'→a ⇔ b'→b`). Isomorphisms
correspond exactly to cliques of size `n₁ = n₂`.

| | meta-graph | association graph |
|---|---|---|
| edge rule | edge ∧ edge (tensor product) | edge ⇔ edge, so non-edges count too (≈ modular product) |
| size | `≤ n₁n₂ + m₁m₂` | `Θ(n₁²n₂²)` edges (dense even for sparse inputs) |
| build | `O(n₁n₂ + m₁m₂)` | `O(n₁²n₂²)` |
| what it decides | bisimulation, exactly, in `O(|M|)` | isomorphism, through max-clique (NP-hard in general) |
| for isomorphism | necessary-condition filter, plus a bijection search | exact, but exponential search |

The difference in the edge rule is the whole story. The meta-graph only
records "edge matched with edge", so it cannot see that `a ↛ a'` while
`b → b'`. Bisimulation ignores exactly that information, and isomorphism
needs it. The bijection condition in `iso_iff_bisim_bijective` recovers it.
Under a bijection, "every edge is matched" in both directions forces
"non-edges are matched too", which is what the association graph encodes
directly.

### How strong the filter is

Plain bisimulation ignores multiplicity. In any two digraphs where every node
has an outgoing edge, the total relation is a bisimulation, so the filter
removes nothing (this is `isBisim_top` in `Counterexample.lean`). Colour
refinement (1-WL) runs in `O((n+m) log n)` and does count multiplicities, so
it is a strictly stronger filter that also costs less. A natural next step for
the meta-graph approach is a **counting / graded** variant: require the
successor matching at each pair to be bijective, not just total in both
directions. Counting bisimulation corresponds to colour refinement and is
much closer to isomorphism.

## Summary

* **Bisimulation:** the meta-graph runs in time linear in its own size,
  `O(m₁m₂)`. That is quadratic against Paige–Tarjan's `O(m log n)`, but it
  works for arbitrary, non-transitive `E`.
* **Isomorphism:** the meta-graph is smaller than the association graph
  (`m₁m₂` against `n₁²n₂²`), but it only gives a filter plus a bijection
  search. It is not a decision procedure. The bijection constraint, not the
  choice of `E`, is what separates the two notions.
