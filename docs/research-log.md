# Research log

One entry for each user direction, oldest first. Each points to the commits
and files it produced.

## 2026-12-11

1. **Set up Lean 4 + Mathlib; formalise the meta-graph with the equivalence
   function as a parameter; prove iso = bisimulation + bijection; formalise
   the self-loop vs 2-cycle counterexample; compare costs with partition
   refinement and the association graph.**
   → `MetaGraph/Basic.lean`, `IsoBisim.lean`, `Counterexample.lean`,
   `docs/cost-comparison.md` (PR #1).
2. **Formalise the counting bisimulation variant.**
   → `MetaGraph/Counting.lean` (PR #1).
3. **Can the gap between O(m log n) and O(|M|) be reclaimed for a more
   relaxed E?** Answer: yes for difunctional E; partly via saturation;
   O(|E| + nm) in general.
   → `MetaGraph/Saturation.lean`, `Difunctional.lean`, cost doc update
   (PR #1).
4. **Land PR #1; push toward an upper bound on a subset of isomorphism
   problems that might be in P.**
   → `MetaGraph/Trees.lean`, `Discrete.lean`, `docs/iso-in-p.md` (PR #2).
5. **Recursively build meta-graphs of meta-graphs to reduce large graph
   bisimulation on arbitrary E.** Answer: recursing up cannot help; recursing
   down through modal block graphs gives sound pruning.
   → `MetaGraph/Abstraction.lean`, `docs/recursive-meta-graphs.md` (PR #2).
6. **Benchmark refinement-history pruning.** New rule: commit and push every
   iteration, and keep the prompting direction in the Git history (see
   `CLAUDE.md`).
   → `bench/`, `docs/benchmark.md` (PR #2).
