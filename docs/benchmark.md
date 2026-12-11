# Benchmark: refinement-history pruning and E-aware pruning

This page compares two pruning schemes against the plain counter algorithm.
All three decide the greatest bisimulation inside a candidate relation `E`.

- **Refinement-history pruning** comes from
  [recursive-meta-graphs.md](recursive-meta-graphs.md). It refines G and H by
  structure alone, then prunes `E` through modal block graphs.
- **E-aware pruning** is added in this round. Colours come from `E` itself,
  and the cut needs no abstract solve.

## What is proved, what is tested, what is measured

- **Proved in Lean.**
  - *Refinement-history pruning* is sound and complete:
    `bisimilar_iff_prune` and `bisimilar_iff_prune_two_levels` in
    `MetaGraph/Abstraction.lean`. Any maps α, β work as the block maps.
  - *E-aware pruning* is sound and complete: `bisimilar_iff_prune_labels` in
    `MetaGraph/EAware.lean`. Suppose every pair of `E` has equal labels under
    some κ₁, κ₂. Then cutting `E` to "same block of the stable partition of
    G ⊎ H refined from κ" leaves bisimilarity unchanged. Both sides have the
    same shape, so the cut can be repeated.
  - It rests on `bisimilar_iff_prune_coarser`: for `E ≤ E'`, cutting `E` to
    `Bisimilar E'` loses nothing. That theorem uses no axioms;
    `bisimilar_iff_prune_labels` uses `propext` and `Quot.sound`.
- **Proved in Pia.** Every kernel in `bench/pia/Bisim.pia` passes
  `piac --verify`, with 1261 goals proved and none failed (the count includes
  the `IR_k`, hanging-class and layered-class kernels, and the result checker
  `check_equitable`, and the one-pass DAG kernel `rank_colours`, whose
  cost bound of `3n + m` loop iterations is also proved, and the
  ordered-operand isomorphism kernels `port_iso` and `check_port_iso`, and
  the topological sort `topo_sinks_first`, also within `3n + m` iterations,
  and the operand canonicaliser `canon_operands`, within `n + 67m`, and the order-aware
  `rank_colours_mixed`, within `3n + m`). The goals cover
  memory safety, absence of overflow and index bounds on *any* input. They
  do not say that the kernels compute bisimilarity, or that colour
  refinement reaches the coarsest stable partition. That rests on the
  partition-refinement literature and on the tests below.
- **Tested.** `bench/test_bisim.py` runs these checks:
  - The Pia kernels match an independent Python reference in all five modes,
    on 300 random instances.
  - The counter algorithm matches the naive fixpoint on 400 more.
  - On 300 instances with a difunctional `E` (equal labels), the *first*
    E-aware cut is already exactly the answer, as the theory predicts.
  - `bench/run.py` asserts on every run that the pruned result equals the
    unpruned one. For n ≤ 250 it also checks against the Python reference.
- **A compiler bug, and why earlier results stand.** piac
  0.1.0+1143.2a71facb34a3 miscompiles a loop that stores `false` into a
  `[bool]` slice. It vectorises the loop into `<N x i1>` stores, which LLVM
  packs as bits, so a slice of 32 or more elements is only partly cleared.
  The proofs are unaffected: they are about the source, and the bug is in
  code generation. A two-line reproducer is in `bench/pia/repro/`; reported
  upstream as pia-language/pia-lang#1263 (P0 for 0.2.0).
  Every affected reset (`renumber`, `components`, `components_sparse`,
  `project`) was called on a freshly zeroed buffer, so the broken store
  only wrote zeros over zeros. All earlier results stand. The bug surfaced
  when `stable_counting` reused `renumber`'s table across rounds. Flags that
  are reused are now stored as `u8`.
- **Measured.** Every number below comes from one container. Times are the
  best of 3 runs, built with `piac 0.1.0+1143.2a71facb34a3` (the latest
  build) and `cc -O2`. They are indicative only.

## Set-up

- **Unpruned.** The counter algorithm (`solve_modal` on the concrete
  graphs), which costs O(|E| + n₁m₂ + n₂m₁).
- **History modes** (`all`, `geometric`, `last`):
  1. Run plain colour refinement on G and on H separately, recording each
     round.
  2. At each chosen level, build the must/may block graphs.
  3. Project the candidates onto block pairs and solve the modal
     bisimulation there.
  4. Cut the pairs whose block pair died.
  5. Run the counter algorithm on the survivors.
  - `all` uses every round, `geometric` uses rounds 1, 2, 4, … and the last,
    and `last` uses only the stable partition.
- **`eaware`:**
  1. Colour every node of G ⊎ H by its connected component in the bipartite
     graph of the current candidates (kernel `components`). This is the
     finest labelling that `E` respects. The argument is short and
     elementary, but not formalised: if `E a b`, `E a' b` and `E a' b'`, any
     respected κ must give `a, b, a', b'` the same label.
  2. Refine to the stable partition of G ⊎ H.
  3. Keep the candidates whose ends share a block (kernel `cut`).
  4. Repeat until nothing changes, then run the counter algorithm on the
     survivors.
  5. If a round splits no component, the cut would remove nothing, so the
     loop stops without making it.
- **`eaware_modal`.** Run `eaware`, then one modal level on the final
  blocks.
- **Work** is the count of elementary steps that the kernels report, split
  by phase:
  - `ecolour`: the components step;
  - `refine`: colour refinement;
  - `blockgraph`: building the block graphs;
  - `project`: projecting and cutting candidates;
  - `abstract`: the modal solve on block graphs;
  - `concrete`: the final counter run.
- **Workloads.** All are seeded, with n nodes on each side.

| workload | G, H | E |
| --- | --- | --- |
| `random_top` | independent random digraphs, out-degree 0–4 | ⊤ |
| `random_e30` | as above | random, density 0.3 |
| `tolerance` | out-degree 1–4; H is G permuted, with 5% of edges rewired | \|w(a) − w(b)\| ≤ 0.05, weights carried over |
| `tolerance_copy` | as above, without rewiring | as above |
| `iso_copy_top` | H is G permuted | ⊤ |
| `layered_top` | 10-layer DAG; H is a permuted copy with 2% of edges rewired | ⊤ |
| `tree_top` | random out-tree; H has 2% of its leaves moved, then permuted | ⊤ |
| `regular_top` | independent 3-out-regular digraphs | ⊤ |
| `regular_labels` | 3-out-regular G; H is G permuted | equal labels out of 8 (difunctional) |
| `regular_tolerance` | 3-out-regular G; H is G permuted | \|w(a) − w(b)\| ≤ 0.05 |

The raw rows are in `bench/results/results_<mode>.csv`. To rerun, use
`python3 bench/run.py --mode eaware` (it needs `piac` on the PATH).

## Results at n = 2000 (dense relations, before #3)

These are the measurements from the E-aware round, made with every relation
held as a dense n₁·n₂ bitmap. Those code paths remain as the `*_dense` modes
(`results_*_dense.csv` for `last` and `eaware`; the git history has the
rest). The default modes now use sparse candidate lists; see
[Sparse candidate lists](#sparse-candidate-lists-issue-3) below.

Each time column is pruned time ÷ unpruned time, so values below 1 mean the
pruning wins. The best mode in each row is in bold. *Survive* is the
fraction of E still a candidate when the final counter run starts. The table
shows it for `last` and for `eaware`.

| workload | \|E\| | greatest bisim | unpruned (s) | `all` | `geometric` | `last` | `eaware` | `eaware_modal` | survive `last` | survive `eaware` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| random_top | 4.0M | 159k | 0.222 | 1.21 | 0.98 | 0.81 | **0.13** | 0.21 | 0.040 | 0.040 |
| random_e30 | 1.2M | 45k | 0.100 | 2.57 | 1.78 | 1.30 | **0.56** | 0.86 | 0.040 | 0.040 |
| tolerance | 391k | 0 | 0.040 | 1.29 | 1.02 | **1.00** | 1.29 | 1.54 | 1.000 | 1.000 |
| tolerance_copy | 392k | 2.0k | 0.040 | 1.24 | 1.04 | **1.01** | 1.29 | 1.56 | 1.000 | 1.000 |
| iso_copy_top | 4.0M | 162k | 0.220 | 1.39 | 1.00 | 0.85 | **0.14** | 0.24 | 0.040 | 0.040 |
| layered_top | 4.0M | 180k | 0.236 | 0.60 | 0.26 | **0.13** | 0.16 | 0.21 | 0.045 | 0.045 |
| tree_top | 4.0M | 834k | 0.093 | 1.03 | 0.57 | **0.33** | 0.43 | 0.47 | 0.209 | 0.209 |
| regular_top | 4.0M | 4.0M | 0.087 | 1.10 | **0.99** | 1.01 | 1.14 | 1.18 | 1.000 | 1.000 |
| regular_labels | 503k | 2.0k | 0.055 | 1.13 | 0.94 | 0.99 | **0.59** | 1.17 | 1.000 | **0.004** |
| regular_tolerance | 391k | 2.0k | 0.041 | 1.24 | 1.04 | **1.03** | 1.27 | 1.51 | 1.000 | 1.000 |

How the `eaware` time ratio changes with n (250 → 500 → 1000 → 2000):
- random_top: 0.33 → 0.20 → 0.16 → 0.13
- layered_top: 0.31 → 0.21 → 0.18 → 0.16
- tree_top: 0.82 → 0.57 → 0.50 → 0.43
- regular_labels: 0.78 → 0.53 → 0.48 → 0.59

### Where the work goes (n = 2000)

| workload | mode | unpruned | ecolour | refine | block graph | project | abstract | concrete |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| random_top | `last` | 67.3M | — | 0.2M | 12.6M | 8.0M | 46.1M | 0.8M |
| random_top | `eaware` | 67.3M | 16.0M | 0.3M | — | 4.0M | — | 0.8M |
| random_e30 | `last` | 23.5M | — | 0.2M | 12.6M | 8.0M | 22.2M | 0.3M |
| random_e30 | `eaware` | 23.5M | 16.0M | 0.2M | — | 4.0M | — | 0.3M |
| layered_top | `last` | 63.4M | — | 0.2M | 2.8M | 8.0M | 0.1M | 1.5M |
| layered_top | `eaware` | 63.4M | 16.0M | 0.3M | — | 4.0M | — | 1.5M |
| regular_labels | `last` | 18.0M | — | 0.02M | — | — | — | 18.0M |
| regular_labels | `eaware` | 18.0M | 16.0M | 0.1M | — | 4.0M | — | 0.05M |
| tolerance | `eaware` | 11.4M | 8.0M | 0.02M | — | — | — | 11.4M |

## Findings: E-aware pruning

1. **The direct cut is as precise as the modal abstraction, and much
   cheaper.**
   - Wherever both cut anything, `eaware` leaves *exactly* the same
     survivors as `last`.
   - It needs no block graph and no abstract solve. The abstract solve was
     the cost that sank `last` on random graphs.
   - On `random_top` and `iso_copy_top`, `eaware` runs at 0.13–0.14× of the
     unpruned time (about 7× faster), against 0.81–0.85× for `last`. On
     `random_e30` it is 1.8× faster where `last` was 1.3× slower. The
     earlier finding that "pruning loses on a non-difunctional E" came from
     the abstract solve, not from pruning as such.
2. **When the labels break symmetry, the first cut is the answer.**
   - On `regular_labels`, structure alone cannot split a regular graph, so
     `last` cuts nothing.
   - The label components plus refinement split it at once. Survivors drop
     to 0.4% of E, which is exactly the answer: 2000 pairs, the
     permutation. The concrete run falls from 18M steps to 0.05M.
   - This is the difunctional case of `bisimilar_iff_prune_labels`, and the
     tests check it on 300 instances.
3. **Adding a modal level after `eaware` never paid off.** `eaware_modal`
   cut nothing more on any workload and always cost more. Once E is folded
   into the colouring, the stable blocks already hold all the information
   the modal abstraction can extract here.
4. **E-aware pruning does nothing for tolerance-style E.**
   - The prediction made in the previous round was wrong. An interval
     relation |w(a) − w(b)| ≤ t chains every node into one component, and
     the component labelling is the finest one E respects. So the labels
     carry no information.
   - These workloads also have no sinks. Plain colour refinement from one
     colour then splits nothing either, so nothing is cut. `eaware` pays
     1.3× for the components step.
   - Getting anything here would need a non-label method, such as the
     modal abstraction with E-dependent block maps (sound by
     `bisimilar_iff_prune`, since any maps work) or the counter algorithm
     itself.
5. **Refinement history still wins on layered DAGs and trees.** There `last`
   is slightly better (0.13 vs 0.16, 0.33 vs 0.43). Refinement leaves few
   blocks, so the abstract solve is nearly free, and `eaware`'s dense
   components step (16M steps) dominates. A sparse candidate list would cut
   that step to O(|E|) in round one and to O(survivors) after.

## Findings: refinement-history pruning (previous round, rerun)

1. **Pruning removes almost all of the concrete work.** Whenever the
   history has any structure, the final counter run shrinks by 11–80×. On
   `random_top` it drops from 67M steps to 0.8M.
2. **The cost moves into the abstraction.**
   - With few blocks the abstraction is cheap, and `last` wins 3–8×
     (`layered_top`, `tree_top`).
   - With nearly discrete blocks the block graph is about as large as G, and
     `last` is only about 20% faster (random graphs).
3. **Fewer levels is better.** `all` loses on almost every workload, and
   `geometric` sits between `all` and `last`.
4. **Adversarial cases cost little.** On the regular and tolerance workloads
   nothing is cut, and `last` and `geometric` cost within a few percent of
   the unpruned run.

## Sparse candidate lists (issue #3)

The candidates are now held as a CSR list by G node (`Pairs` in
`bench/pia_bisim.py`), and the column lists come from the transpose kernel.
These new kernels are proved memory safe in Pia, with 369 goals proved in the
whole file:
- `components_sparse`, `cut_sparse`, `project_sparse` and `prune_sparse` cost
  O(n₁ + candidates) instead of O(n₁·n₂);
- `scatter` writes the survivors into the dense bitmap that the final counter
  run still takes.

E is given in both forms, and building the list is not timed. The tests
check that sparse and dense modes leave identical candidate counts after
every level, and that both match the Python reference.

Time ratios at n = 2000 (pruned ÷ unpruned; same run for both columns of a
mode):

| workload | \|E\| | `eaware` dense | `eaware` sparse | `last` dense | `last` sparse |
| --- | ---: | ---: | ---: | ---: | ---: |
| random_top | 4.0M | **0.13** | 0.18 | 0.80 | 0.81 |
| random_e30 | 1.2M | 0.57 | **0.18** | 1.29 | 1.09 |
| tolerance | 391k | 1.33 | 1.11 | 1.00 | **0.97** |
| tolerance_copy | 392k | 1.35 | 1.05 | 1.00 | **0.99** |
| iso_copy_top | 4.0M | **0.15** | 0.18 | 0.83 | 0.84 |
| layered_top | 4.0M | 0.16 | 0.16 | **0.13** | 0.13 |
| tree_top | 4.0M | 0.41 | 0.50 | **0.34** | 0.38 |
| regular_top | 4.0M | 1.12 | 1.29 | **1.03** | 1.08 |
| regular_labels | 503k | 0.61 | **0.22** | 1.01 | 0.98 |
| regular_tolerance | 391k | 1.32 | **1.03** | 1.02 | 0.99 |

How sparse `eaware`'s time ratio changes with n (250 → 500 → 1000 → 2000):
- random_e30: 0.44 → 0.31 → 0.22 → 0.18
- regular_labels: 0.60 → 0.34 → 0.25 → 0.22

### Findings

1. **When E is sparse, the overhead is gone.**
   - On `random_e30` (30% density), `eaware` goes from 1.8× faster to 5.5×
     faster than unpruned.
   - On `regular_labels` (12.5%), it goes from 1.6× to 4.5× faster. The
     components step falls from 16M steps to 2.0M.
   - On the tolerance workloads, the cost of trying `eaware` drops from
     about 1.33× to 1.03–1.11×. What remains is the components step (O(|E|))
     and `scatter`.
2. **When E is close to ⊤, the dense form wins.** With |E| = n₁n₂, a list
   holds the same number of pairs as the bitmap, but walking a list costs
   more per pair than sweeping bits. It also needs a transpose. So `eaware`
   on `random_top` is 0.18 sparse against 0.13 dense, and `regular_top`
   gets slightly worse.
   - The representation should therefore follow the density of E. That is
     an input to the dispatch rule (#4).
3. **`last` barely moves.** Its cost is the abstract solve and clearing the
   abstract relation, which has k₁·k₂ block pairs, not the projection. With
   nearly discrete blocks, k₁·k₂ is about n₁n₂ anyway.
4. **The final counter run is still dense.** `solve_modal` takes an
   n₁·n₂ bitmap and dense counters, and it sweeps every cell in time. Its
   step count does not include that sweep. So once E is cut to 0.4%
   (`regular_labels`), the concrete run is the floor. Making it sparse is
   tracked as #16.

## Known limitations of this benchmark

- **The final counter run is dense.**
  - The pruning kernels are sparse since #3, but `solve_modal` still takes
    an n₁·n₂ bitmap and dense counters.
  - Its time includes a full sweep of the n₁·n₂ cells, which its step count
    leaves out. So the *work* column under-counts the concrete phase
    compared with the others.
  - Tracked as #16.
- **Plain colour refinement.** It is signature hashing, costing
  O((n + m) · rounds), not Paige–Tarjan's O(m log n). Signatures are 64-bit
  hashes. A collision would merge blocks, which keeps the cut sound but
  could weaken it.
  - Since #8 the result can be checked: `ir.certified` builds a certificate
    and the proved Pia kernel `check_equitable` accepts it only if "same
    colour" is a counting bisimulation (`isCountingBisim_of_cert` in
    `MetaGraph/KernelSpec.lean`). With `ir.CERTIFY = True` every result of
    `ir.stable` is checked; `test_ir`, `test_hanging` and `test_layered` all
    pass that way. On a 3-regular graph with 200,000 nodes the kernel check
    takes 3.5 ms and building the certificate in numpy 133 ms
    (`bench/test_certify.py`).
- **One machine, single-threaded, n ≤ 2000, synthetic workloads.** Real graph
  pairs: #6. Paige–Tarjan and counting refinement: #7. Proving the kernels
  correct, not just memory safe: #8 (checked results), #33 (checked rounds: the certified run
  of `bench/test_rounds.py` takes 0.31 to 0.44 s where the one-call kernel
  takes 0.04 s, most of it the numpy sort that makes the witness) and #56
  (the one-call kernel itself).

## Possible next steps

Each is tracked as a GitHub issue with the `direction` label.

- **Sparse candidates** (#3). Done; see above. A sparse final counter run
  remains (#16).
- **A dispatch rule** (#4). Use `eaware` when E has more than one component or
  the graphs have sinks. Otherwise use `last`, or skip pruning altogether.
  Use the dense representation when E is near ⊤ and the sparse one
  otherwise. All of these conditions are cheap to test.
- **Tolerance-style E** (#5). Try E-dependent block maps in the modal abstraction
  (for example, bucket weights by ⌊w/t⌋). That is sound for any maps, but it
  is untested whether it cuts enough to pay.
