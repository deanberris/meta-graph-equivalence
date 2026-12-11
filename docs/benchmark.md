# Benchmark: refinement-history pruning

This page measures the pruning scheme from
[recursive-meta-graphs.md](recursive-meta-graphs.md) against the plain
counter algorithm. Both decide the greatest bisimulation inside a candidate
relation `E`.

## What is proved, what is measured

- **Proved in Lean.** The pruning is sound and complete: `bisimilar_iff_prune`
  and `bisimilar_iff_prune_two_levels` in `MetaGraph/Abstraction.lean`. If a
  pair is cut because its blocks are not modally bisimilar in a coarser
  block graph, it is not in the greatest bisimulation. So the pruned run and
  the unpruned run must return the same relation.
- **Proved in Pia.** Every kernel in `bench/pia/Bisim.pia` passes
  `piac --verify`: 236 goals proved and none failed. These goals cover
  memory safety, absence of overflow, and the index bounds of each CSR
  walk. They do not prove that the kernels compute bisimilarity. That part
  is tested, not proved (see below).
- **Tested.** `bench/test_bisim.py` checks the Pia kernels against the
  independent Python reference on 300 random instances, and checks the
  counter algorithm against the naive fixpoint on 400 more. `bench/run.py`
  asserts on every run that pruned equals unpruned. For `n ≤ 250` it also
  checks both against the Python reference.
- **Measured.** Everything below, from one container. Times are the best of
  3 runs, with `piac 0.1.0+1143.2a71facb34a3` (the latest build) and
  `cc -O2`. Treat them as indicative only.

## Set-up

- **Unpruned.** The counter algorithm (`solve_modal` on the concrete
  graphs). It costs O(|E| + n₁m₂ + n₂m₁) steps.
- **Pruned.** The steps are:
  1. Run colour refinement on G ⊎ H and record each round's partition (the
     *refinement history*).
  2. At each chosen level, build the must/may block graph and project the
     current candidates onto block pairs.
  3. Solve the modal bisimulation on the block graph, then cut every
     concrete pair whose block pair died.
  4. Finally, run the counter algorithm on the survivors.
- **Level choice** (`--mode`):
  - `all`: every round.
  - `geometric`: rounds 1, 2, 4, 8, … and the last.
  - `last`: only the stable partition.
- **Work** is the count of elementary steps each kernel reports, split by
  phase:
  - `refine`: colour refinement;
  - `blockgraph`: building the block graphs;
  - `project`: projecting the candidates and cutting pairs;
  - `abstract`: the modal solve on block graphs;
  - `concrete`: the final counter run.
- **Workloads** (seeded; n nodes on each side):

| workload | G, H | E |
| --- | --- | --- |
| `random_top` | independent random digraphs, out-degree 0–4 | ⊤ |
| `random_e30` | as above | random, density 0.3 |
| `tolerance` | H is G permuted, with 5% of edges rewired; weights carried over | \|w(a) − w(b)\| ≤ 0.05 |
| `iso_copy_top` | H is G permuted | ⊤ |
| `layered_top` | 10-layer DAG; H is a permuted copy with 2% of edges rewired | ⊤ |
| `tree_top` | random out-tree; H has 2% of its leaves moved, then permuted | ⊤ |
| `regular_top` | independent 3-out-regular digraphs | ⊤ |

The raw rows are in `bench/results/results_{all,geometric,last}.csv`. To
rerun, use `python3 bench/run.py --mode last` (it needs `piac` on the PATH).

## Results at n = 2000

The *time* and *work* columns are pruned ÷ unpruned, so values below 1 mean
pruning wins. |M| is the size of the naive meta-graph. *Survive* is the
fraction of E still a candidate when the final counter run starts.

| workload | \|E\| | \|M\| | greatest bisim | survive | time `all` | time `geometric` | time `last` | work `last` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| random_top | 4.0M | 16.1M | 159k | 0.040 | 1.41 | 0.94 | **0.78** | 1.01 |
| random_e30 | 1.2M | 4.8M | 45k | 0.040 | 2.56 | 1.65 | 1.23 | 1.84 |
| tolerance | 391k | 2.5M | 0 | 1.000 | 1.29 | 1.02 | 0.92 | 1.00 |
| iso_copy_top | 4.0M | 16.2M | 162k | 0.040 | 1.28 | 0.93 | **0.77** | 1.02 |
| layered_top | 4.0M | 13.4M | 180k | 0.045 | 0.57 | 0.24 | **0.11** | 0.20 |
| tree_top | 4.0M | 4.0M | 834k | 0.209 | 0.92 | 0.60 | **0.35** | 0.45 |
| regular_top | 4.0M | 36.0M | 4.0M | 1.000 | 1.11 | 1.01 | 0.97 | 1.00 |

The trend with n (see the CSVs): the `last` time ratio on `layered_top`
goes 0.49 → 0.23 → 0.15 → 0.11 for n = 250, 500, 1000, 2000. On
`tree_top` it goes 1.15 → 0.62 → 0.45 → 0.35. Pruning wins more as n grows
on the workloads where it wins at all.

### Where the work goes (n = 2000, `last`)

| workload | unpruned | refine | block graph | project | abstract | concrete |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| random_top | 67.3M | 0.2M | 12.6M | 8.0M | 46.1M | 0.8M |
| random_e30 | 23.5M | 0.2M | 12.6M | 8.0M | 22.2M | 0.3M |
| layered_top | 63.4M | 0.2M | 2.8M | 8.0M | 0.1M | 1.5M |
| tree_top | 32.8M | 0.1M | 1.0M | 8.0M | 2.7M | 2.9M |

## Findings

1. **Pruning removes almost all of the concrete work.** Whenever the history
   has any structure, the final counter run shrinks by 11–80×. For example,
   on `random_top` it drops from 67M steps to 0.8M, because 96% of E is cut
   before it starts. Every non-trivial workload ends with *survive* close to
   the size of the answer. So the block-graph abstraction is a close
   over-approximation here.
2. **The cost moves into the abstraction, so the net gain depends on the
   size of the block graph.**
   - When colour refinement leaves few blocks, the abstract solve is
     nearly free, and pruning wins about 3–10× in time. This holds for
     `layered_top` (many equivalent nodes within a layer) and for trees.
   - When refinement almost reaches discrete blocks, the block graph is
     about as large as G, and solving it costs about as much as what it
     saves. This holds for random digraphs, where most nodes get their own
     colour. The step counts then come out about even, and wall time is
     only 20% better.
3. **More levels is worse.** `all` loses everywhere except `layered_top`,
   and `geometric` sits between `all` and `last`. Intermediate levels cut
   little that the final level does not also cut. Each extra level pays
   again for a block graph, a projection and a modal solve.
   - This is consistent with the `bisimilar_iff_prune_two_levels` lemma:
     one level is enough for soundness, and extra levels only help if they
     are cheaper than the cuts they make.
4. **For E = ⊤ (or any difunctional E), the last level is already the
   answer.**
   - The stable partition of G ⊎ H is the coarsest bisimulation
     (`bisimilar_iff_sum_of_difunctional`, `MetaGraph/Difunctional.lean`).
   - So on these workloads, `last` is O(m log n)-style partition refinement
     plus verification.
   - The speed-ups on the ⊤ workloads are the gap described in
     [cost-comparison.md](cost-comparison.md), now measured.
5. **On a non-difunctional E, pruning lost on this benchmark.**
   - On `random_e30`, pruning is 1.2–2.6× slower in every mode. The
     refinement history ignores E, so it prunes only what the structure of
     the graphs alone rules out. E has already cut 70% of the pairs, and the
     abstract solve does not pay for itself.
   - This matches the conjecture in
     [recursive-meta-graphs.md](recursive-meta-graphs.md): pruning helps
     when E is coarse compared with the structural partition.
6. **There are two adversarial cases.**
   - `regular_top`: colour refinement cannot split a regular graph, so the
     history has a single block. Nothing is cut, and the overhead is under
     1%.
   - `tolerance`: the 5% rewiring makes the greatest bisimulation empty,
     but the refinement history does not see the weights, so again nothing
     is cut.
   - Both show that the overhead in the worst case stays small with
     `geometric` or `last`. Under `all`, the dense projection costs up to
     1.3×.

## Known limitations of this benchmark

- **Dense projection.** `project` and `prune` sweep all n₁·n₂ pairs, which
  is 8M steps per level at n = 2000, whatever the number of candidates. A
  sparse candidate list would cost O(|candidates|). That matters most for a
  sparse E like `tolerance`.
- **Plain colour refinement.** The refinement is a signature-hashing
  version, O((n + m) · rounds). It is not Paige–Tarjan's
  O(m log n).
- **Single-threaded, one machine, small n.** Results come from one machine
  at n ≤ 2000, with no attempt to control CPU frequency.
- **Synthetic workloads.** None are real-world graphs.

## Possible next steps

- **E-aware refinement.** Refine G ⊎ H with E's difunctional closure as the
  initial colouring, so the history can see weights and labels. This would
  address finding 5 and the `tolerance` case.
- **Sparse candidates.** Project only the surviving pairs (see the
  limitations above).
- **An adaptive stopping rule.** Skip a level unless its block count is
  well below n.
