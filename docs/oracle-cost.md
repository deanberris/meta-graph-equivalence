# A class oracle on the hypergraph meta-graph: what it costs

Issue #76. This note works out the cost of deciding isomorphism with an
oracle that supplies a class witness, when the meta-graph is built on
hyperedges (#75), and tests a conjecture against the literature.

Nothing here is proved in this repository. Each claim is marked
**reasoned** (our argument, unchecked by Lean), **cited** (status in the
table at the end), or **conjecture**.

## The conjecture

> Abstracting E over hypergraphs and building a meta-graph on those cuts
> down the NP-hardness and gives a quasi-polynomial way to approximate, or
> solve, isomorphism for certain classes of graphs.

## Two corrections to the framing

- **Isomorphism is not known to be NP-hard**, and is believed not to be
  (cited: it is NP-complete only if the polynomial hierarchy collapses;
  from memory). What is NP-hard is the *approximate* problem: maximising
  matched edges, minimising mismatches, and maximum common subgraph
  (cited). The meta-graph is the product in which those problems are
  clique problems, so the hard problem sits right next to the easy one.
- **Quasi-polynomial time for all graphs is already known** (cited: Babai
  2016), and for graphs of treewidth k there is an `n^polylog(k)` test
  (cited: Wiebking 2020). So "quasi-polynomial for certain classes" is
  true in the complexity sense before we start. The open question is
  narrower: what does *this* method, refinement on a meta-graph with no
  group theory, achieve, and at what cost.

## The cost model (reasoned)

Let G and H have n vertices. A witness for G is a family of m hyperedges
(bags) of size at most r covering G, with a join tree.

- A meta-node is a triple: a bag of G, an r-subset of H, and one of up to
  r! bijections between them. With the witness on G only there are at most
  `m · n^r · r!` of them. Without a witness both sides range over all
  r-subsets: `n^(2r) · r!`. **The oracle's effect is to halve the
  exponent**, not to remove it.
- Refinement deletes a triple when some neighbouring bag has no compatible
  surviving triple. Each deletion is found from the overlaps, so the work
  is polynomial in the number of triples: `n^O(r)` in total.
- So the method is polynomial for bounded r, and **quasi-polynomial
  exactly when r is polylogarithmic in n**. This is the precise form of
  the conjecture that the cost model supports: classes of width
  `polylog(n)`.
- With counting, the surviving triples must also glue into one bijection.
  That is the completeness statement still to be proved (#75).

## The cost of the oracle itself

| Witness | Cost of finding it | Status |
| --- | --- | --- |
| Join tree of an alpha-acyclic hypergraph | linear | cited, from memory (Tarjan and Yannakakis 1984) |
| Tree decomposition of width k, k fixed | linear in n, exponential in k | cited, from memory (Bodlaender 1996; later single-exponential approximations) |
| Treewidth in general | NP-hard | cited, from memory |
| Generalised hypertree width at most k | NP-complete already for k = 2 | cited (Fischl, Gottlob and Pichler 2018) |
| Hypertree width at most k, k fixed | polynomial | cited, from memory (Gottlob, Leone and Scarcello) |
| A tuple that makes refinement discrete | checkable in polynomial time; a smallest one is not known to be easy | reasoned |

The oracle may be wrong or suboptimal without harm: the witness is
checked, and a worse witness only raises r.

One point specific to isomorphism: the two graphs' decompositions need not
correspond. The method never needs a decomposition of H. It searches H's
r-subsets for images of G's bags, which is where the `n^r` comes from.

## Where the method stops (cited and reasoned)

- Refinement over meta-nodes of bounded arity is bounded by the
  Weisfeiler–Leman hierarchy (reasoned; to be made precise against
  Scheidt and Schweikardt's guarded counting logic).
- The Cai–Fürer–Immerman graphs need dimension linear in n (cited). So no
  width `o(n)` works for all graphs, and **this method cannot be
  quasi-polynomial for all graphs**. Babai's algorithm gets there with
  group theory, which the meta-graph does not have.
- Making E finer does not escape this: the same graphs have colour classes
  of size 4 (cited, from memory), so small classes are not enough.
- On classes where group-theoretic tests run in `n^polylog(k)`, this
  method runs in `n^O(k)`. It is slower in theory. What it offers is that
  every step is a check that can be verified.

## Approximation (reasoned)

Stopping at width r gives a one-sided test: "distinguished" is certain,
"not distinguished at width r" is not. That is a hierarchy of equivalences
converging to isomorphism, not an approximation of the NP-hard objective
(matched edges). The two should not be confused.

## What could be claimed, if proved

1. A machine-checked cost theorem: with a checked witness of width r for
   G, isomorphism with any H is decided in `m · n^r · r!` triples times a
   polynomial, hence quasi-polynomial for `r = polylog(n)`.
2. The completeness statement behind it (the gluing theorem of #75).
3. Checkers for the witnesses, in Pia, with proved bounds.

Not claimable: a new complexity bound for any class, or any progress on
the general problem.

## Sources

| Claim | Source | Status |
| --- | --- | --- |
| Quasi-polynomial isomorphism | Babai, STOC 2016 | not checked (standard) |
| `n^polylog(k)` for treewidth k | Wiebking, *Graph isomorphism in quasipolynomial time parameterized by treewidth*, ICALP 2020, arXiv 1911.11257 | confirmed (abstract-level summary) |
| Approximate isomorphism is NP-hard | Arvind, Köbler, Kuhnert and Vasudev, *Approximate Graph Isomorphism*, ECCC TR12-078 | secondary (search summary; authors from memory) |
| Maximum common subgraph is hard to approximate | Kann, *On the approximability of the maximum common subgraph problem* | secondary |
| Generalised hypertree width 2 is NP-complete | Fischl, Gottlob and Pichler, PODS 2018, arXiv 1611.01090 | confirmed (abstract-level summary) |
| Linear dimension lower bound | Cai, Fürer and Immerman, Combinatorica 1992 | secondary |
| Treewidth k has dimension at most k | Kiefer and Neuen, see `related-work.md` | confirmed |
