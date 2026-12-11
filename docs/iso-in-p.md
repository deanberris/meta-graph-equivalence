# How far can the bisimulation approach decide isomorphism in polynomial time?

This note places the Lean results on the known map of polynomial-time
isomorphism. It separates what is **proved here** (machine-checked) from what
is **known in the literature** (cited, not formalised) and what is a
**conjecture or direction**.

## The decision procedure the theorems give

For finite `G`, `H` and an equivalence function `E`:

1. **Refine.** Compute counting bisimilarity `CB` inside `E` on the meta-graph.
   This takes polynomial time (`docs/cost-comparison.md` §4).
2. **Reject** if some node has no `CB`-partner. Proved:
   `not_iso_of_left_unmatched` and `not_iso_of_right_unmatched`.
3. **Accept** if `CB` is a bijection. Proved:
   `iso_of_countingBisimilar_bijectiveRel`. If every node of `G` has at most
   one candidate, steps 2–3 are a complete decision. Proved:
   `iso_iff_bijectiveRel_of_functional`.
4. **Branch** otherwise. Pick a node `a₀`, and for each `CB`-candidate `b₀`
   individualise `(a₀, b₀)` and recurse. Proved complete and sound:
   `iso_iff_exists_individualise`.

This is **individualisation–refinement**, the design behind practical
isomorphism tools such as nauty, Traces and bliss, here phrased on the
meta-graph. It runs in polynomial time on any class of instances where the
branching in step 4 is bounded:

> If, for a class of graphs, every branch becomes discrete after at most `d`
> individualisations, the procedure decides isomorphism on that class in
> `n^d · poly(n)`.

So the question "which isomorphism problems does this approach put in P?"
becomes "on which classes is the refinement, or the refinement after `O(1)`
individualisations, discrete or otherwise decisive?"

## Proved here: rooted trees need no branching

`tree_iso_iff_countingBisimilar` (`MetaGraph/Trees.lean`): for out-trees `G`
rooted at `r` and `H` rooted at `s`, possibly infinite and infinitely
branching,

    G ≅ H (respecting E)  ⟺  CB(r, s).

The proof builds the isomorphism top-down from the local successor bijections
that counting bisimulation provides. Rooted-tree isomorphism is therefore
decided by step 1 alone, with no search. This is the meta-graph version of the
classical result that colour refinement (1-WL) identifies trees, and of the
linear-time AHU algorithm (Aho–Hopcroft–Ullman 1974).

Counting is essential even here. `plain_bisim_insufficient_on_trees`: a root
with one leaf child and a root with two leaf children are bisimilar, but not
counting bisimilar and not isomorphic.

**Cost on trees.** Bisimulation on trees is well-founded, so one bottom-up
pass suffices. Sort the children's classes into a multiset and hash it, as
AHU does. That gives `O(n log n)`, or `O(n)` with AHU's level-by-level
bucketing. You do not need the general fixpoint.

## Known, not formalised: the ladder above counting bisimulation

Counting bisimulation looks at one pair of nodes at a time. The natural
generalisation is a **k-dimensional meta-graph**. Its meta-nodes are pairs
of k-tuples `(ā, b̄) ∈ Vᵏ × Wᵏ`, and the counting condition is imposed when
one coordinate is replaced at a time. This is the k-dimensional
Weisfeiler–Leman algorithm (k-WL). Equivalently it is the bijective k-pebble
game of Hella, and equivalence in counting logic with `k+1` variables
(Cai–Fürer–Immerman 1992; Immerman–Lander 1990). It costs `O(n^{k+1} log n)`.

Graph classes known to be identified by k-WL for a fixed `k`, and so in P by
refinement alone with no branching:

| class | dimension | source |
|---|---|---|
| trees, forests | 1 | Immerman–Lander 1990 (proved here for rooted trees) |
| graphs of treewidth ≤ k | about `k` | Grohe–Mariño 1999; sharpened by Kiefer–Neuen 2019 |
| planar graphs | 3 | Kiefer–Ponomarenko–Schweitzer 2017 |
| any class excluding a fixed minor | depends on the minor | Grohe 2012 |
| graphs of bounded rank-width | depends on the bound | Grohe–Neuen 2019 |

(Dimensions are given to the best of my knowledge. Check the papers before
quoting exact constants.)

## The barrier: refinement alone cannot reach all of P

**Cai–Fürer–Immerman (1992).** For every `k` there are pairs of
non-isomorphic graphs, with `O(k)` vertices and **maximum degree 3**, that
k-WL cannot tell apart. Consequences for this project:

* No fixed dimension of the meta-graph, plain or counting, decides
  isomorphism in general.
* Isomorphism of bounded-degree graphs **is** in P, but by group-theoretic
  methods (Luks 1982), not by refinement. So refinement-based methods are
  strictly weaker than the best known polynomial algorithms, even on classes
  that are known to be in P.
* Branching does not rescue a polynomial bound in general either. On CFI-type
  graphs, and on some strongly regular graphs, individualisation–refinement
  needs exponential search (Neuen–Schweitzer 2017, lower bounds for IR
  algorithms).

The smallest form of this barrier is already formalised here.
`counting_bijection_cannot_be_dropped` (two self-loops vs a 2-cycle) is a
pair that counting refinement cannot separate, so the bijection, and hence
branching or higher dimension, is necessary.

## Where this leaves the approach

* **Upper bound, proved:** the meta-graph fixpoint decides isomorphism in
  polynomial time on rooted trees, and on any instance where refinement is
  discrete. Each branching step is sound and complete.
* **Upper bound, by the literature:** lifting the meta-graph to `k`-tuples
  captures every class identified by k-WL. That includes bounded treewidth,
  planar graphs and minor-closed classes.
* **Ceiling, by the literature:** CFI shows that no fixed `k` works. The
  approach cannot settle GI ∈ P on its own, and it does not even capture
  bounded-degree graphs.

## Proposed next formal steps

Tracked as GitHub issues with the `direction` label.

1. **Unrooted trees.** Every tree has a centre of 1 or 2 nodes, and
   isomorphisms preserve centres. Try the `≤ 4` centre pairs as roots, giving
   unrooted tree isomorphism with only `O(1)` branching (#12).
2. **Forests.** `CB` plus a `CB`-respecting bijection between the roots.
   Within each class this is a counting condition, so no search is needed (#13).
3. **k-dimensional meta-graph.** Define it, prove soundness (iso ⇒ k-CB) and
   show that the k = 1 case agrees with `CountingBisimilar`. This gives the
   formal framework for the table above (#14).
4. **A formal CFI instance at k = 1.** We already have a 1-regular example.
   The next step is a 3-regular pair that 1-WL cannot separate, as a step
   toward the general construction (#15).
