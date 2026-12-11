# Recursive meta-graphs for bisimulation inside an arbitrary `E`

Question: can we build meta-graphs of meta-graphs recursively to reduce the
cost of bisimulation inside an arbitrary `E` on large graphs?

There are two ways to recurse, and only one of them reduces work.

## Up: meta-graphs of meta-graphs (pairs of pairs) — not for bisimulation

Take `M = metaGraph G H E`, and form `metaGraph M M' F`, whose nodes are pairs
of meta-nodes `((a,b),(a',b'))`. Each level squares the size:
`|M_k| ≈ |M|^(2^k)`. For bisimulation this cannot help. The first level
already computes the **exact** greatest bisimulation
(`isBisim_iff_isMetaClosed`), so higher levels can add no information, only
cost. Upward recursion is useful for *isomorphism*: pairs of pairs are a form
of the 2-dimensional (k-tuple) meta-graph, which gains distinguishing power
(`docs/iso-in-p.md`). That is a different goal.

## Down: block graphs of the input — sound pruning, formalised

Abstract each graph into blocks, solve the smaller problem, and use its
answer to discard candidate pairs before touching the full meta-graph.
Recurse on the block graphs. `MetaGraph/Abstraction.lean` makes this precise.

**Block graphs are modal.** For `α : V → A` (any map; the blocks need *not*
form a stable partition):

* `must p p'`: every node of block `p` has a successor in block `p'` (∀∃);
* `may p p'`: some node of block `p` has a successor in block `p'` (∃∃).

A **modal bisimulation** matches each must step on one side with a may step
on the other. On a concrete graph, `must = may = Adj`, and it is exactly
bisimulation (`isModalBisim_ofDigraph`).

**Proved:**

| theorem | content |
|---|---|
| `IsModalBisim.map` | the image of a modal bisimulation under any abstraction is a modal bisimulation of the block graphs (inside the image of `E`) |
| `ModalBisimilar.map` | bisimilar nodes have modally bisimilar blocks: the abstract verdict is a sound over-approximation |
| `modalBisimilar_iff_prune` | restricting `E` to pairs whose blocks are modally bisimilar loses nothing |
| `bisimilar_iff_prune` | the same, for concrete digraphs |
| `bisimilar_iff_prune_two_levels` | a two-level hierarchy: coarser blocks prune the block-level problem, which then prunes the concrete one |

**Why the recursion closes.** The abstract problem is again a modal-graph
problem of the same type. So `modalBisimilar_iff_prune` applies to it
unchanged, with blocks of blocks, and so on up any hierarchy. Every level
only discards pairs that cannot be bisimilar. The bottom level is the
concrete problem, so the final answer is exact.

## The algorithm

Given a hierarchy `V = V₀ → V₁ → … → V_k` (and likewise for `W`), where each
step maps nodes to coarser blocks:

```
E_k := image of E at level k
for i = k down to 0:
    solve modal bisimulation at level i inside E_i      -- counter algorithm, §2 of cost-comparison.md
    E_{i-1} := { (a,b) ∈ image of E at level i-1 :  (block(a), block(b)) survived at level i }
answer = the level-0 solution
```

**Cost per level.** Each concrete edge yields at most one may edge, so a
level's graph is no larger than the level below. On nonempty blocks, must
edges are a subset of may edges. An empty block vacuously has must edges to
everything, but it never appears in the image of `E`, so take `α` to be onto,
or ignore such blocks. Must edges can be computed in `O(m)` by counting, for
each node, the blocks of its successors. A level costs `O(|E_i| + |A_i|·m_B + |B_i|·m_A)`
with the counter algorithm, where `m_A` and `m_B` are that level's edge counts.
If block counts shrink geometrically up the hierarchy, all abstract levels
together cost at most a constant factor more than the bottom level. The
recursion never costs asymptotically more than going straight to the bottom.

**Gain.** The bottom level only has to work on the pairs that survive. The
naive meta-graph shrinks from `Σ_{(a,b) ∈ E} outdeg(a)·outdeg(b)` to the same
sum over the pruned `E₀`. The pruning is large exactly when coarse structure
already separates most candidate pairs. That is the case where `E` is large
(for example, nearly `⊤`) but the graphs differ in shape.

## Where the hierarchy comes from

The pruning power depends on how close `must` is to `may`, that is, on how
close the blocks are to a stable partition:

* **Stable and saturating blocks: one level is exact.** No pair survives
  wrongly (`bisimilar_iff_quotient` in `MetaGraph/Saturation.lean`).
* **Arbitrary blocks: sound, but possibly weak.** If a block mixes nodes
  with and without successors, its must edges vanish and it can prune little.

This suggests a natural hierarchy that costs nothing extra: **the history of
partition refinement itself.** Refine each graph *separately*. Round `j`
splits blocks by which blocks their successors lie in, and costs `O(m)` per
round; Paige–Tarjan's whole run is `O(m log n)`. The partition after round
`j` is stable "to depth `j`". Use the rounds, coarsest first, as the levels.
Then:

* Refining `G` and `H` separately needs no assumption on `E`, so arbitrary,
  non-difunctional `E` is fine. `E` enters only through its image at each
  level.
* If you also split by `E`-rows and `E`-columns, the final level is stable
  and saturating, so the recursion ends exactly in the setting of the
  saturation theorem. That is the `O(|E| + m log n + |P|·m)` bound from
  `cost-comparison.md`.

## Honest limits

* **No worst-case improvement.** An adversarial `E` can make every block pair
  survive at every level, for example when `G` and `H` look identical at every
  coarse level. The bottom level then still costs `O(|E| + n₁m₂ + n₂m₁)`. The
  recursion is a sound, never-asymptotically-worse acceleration, not a new
  worst-case bound. This matches the open question from `cost-comparison.md`:
  for arbitrary `E` the output itself can be `Θ(n₁n₂)`.
* **Composing abstractions loses some precision.** Abstracting in two steps
  `α` then `γ` gives must edges at least as strict as abstracting directly by
  `γ ∘ α`. Two-step must requires the *same* target block for all of a
  block's members, so a hierarchy can prune slightly less than a direct
  coarse abstraction. It is still sound. (Not formalised; the may edges of
  the two coincide.)
* **Related work.** This is the bisimulation analogue of abstraction in model
  checking. Modal (must/may) transition systems are due to Larsen–Thomsen
  (1988); existential abstraction and CEGAR-style refinement are due to
  Clarke et al. (2000). Coarse-to-fine schemes in multilevel graph
  algorithms use the same idea.

## Possible next steps

Tracked as GitHub issues with the `direction` label.

1. Formalise the k-level tower as an induction, generalising
   `bisimilar_iff_prune_two_levels` (#9).
2. Prove that when `α` is a stable partition, `must` and `may` coincide on
   nonempty blocks, so the pruning is exact. This connects
   `Abstraction.lean` to `Saturation.lean` (#10).
3. Benchmark it: implement the counter algorithm with refinement-history
   pruning, and measure the surviving fraction of `E`. Done on synthetic
   workloads in `docs/benchmark.md`; real graph pairs remain (#6).
