# meta-graph-equivalence

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25362981.svg)](https://doi.org/10.5281/zenodo.25362981)

Every release is archived on Zenodo, and the DOI in the badge resolves to
the latest. The paper describes the release `paper-v0.3`.

| Release | Archive |
| --- | --- |
| `paper-v0.3` | [10.5281/zenodo.25367610](https://doi.org/10.5281/zenodo.25367610) |
| `paper-v0.2` | [10.5281/zenodo.25366723](https://doi.org/10.5281/zenodo.25366723) |
| `paper-v0.1` | [10.5281/zenodo.25362982](https://doi.org/10.5281/zenodo.25362982) |

Repo for exploration of the relation between bisimulation and isomorphism
equivalence using a meta-graph, formalised in Lean 4 with Mathlib.

## The idea

Given digraphs `G : Digraph V`, `H : Digraph W` and an *equivalence function*
`E : V → W → Prop`, the **meta-graph** has nodes `V × W` and an edge
`(a,b) ⟶ (a',b')` iff `E a b ∧ G.Adj a a' ∧ H.Adj b b'`.

## Results at a glance

**Proved in Lean 4 with Mathlib** (no `sorry`; headline theorems use only
`propext`, `Quot.sound` and `Classical.choice`):

- **Isomorphism is bisimulation plus a bijection**, for any equivalence
  function `E` (`iso_iff_bisim_bijective`). Dropping the bijection breaks it
  (`bijection_cannot_be_dropped`).
- **Colour refinement computes counting bisimilarity**, including the
  kernel's stopping rule (`countingBisimilar_iff_crRel_of_card`).
- **Completeness of colour refinement** on explicit classes: graphs discrete
  after `k` individualisations (`iso_iff_exists_tuple`), rooted and
  undirected trees of any size (`tree_iso_iff`), trees hanging from a pinned
  core (`iso_iff_exists_assemblable`, `iso_iff_exists_layered`), and an
  amenability result (`identified_of_layeredAfter`).
- **The compiler setting**: after value numbering, isomorphism is
  bisimilarity of the roots (`gvn_iso_iff_root_bisimilar`); on DAGs one pass
  from the sinks decides it (`countingBisimilar_iff_countSig`); with ordered,
  commutative or mixed operands it is one traversal (`portIso_iff`,
  `mixedIso_iff_canon`, `nfIso_iff_traversal`).

**Proved in Pia**: every kernel in `bench/pia/Bisim.pia` is memory safe and
overflow free on any input, with linear cost bounds (1451 goals). Kernel
results are checked at run time by proved checkers whose contracts the Lean
files `KernelSpec`, `PortSpec` and `RoundSpec` connect to the theorems.

**Measured** (`docs/region-ir.md`, `docs/benchmark.md`): on a generic region
IR, BERT-base (1,773 instructions) and BERT-large (4,497) emitted by two
compilers with different register allocation, spelling and group order
match as isomorphic in one key pass, in 16 ms and 32 ms; a
64,041-instruction scale-up takes 0.49 s. The decision procedures agree
with brute force and with VF2++ (1,230 pairs, n ≤ 1600, no disagreements).

**Not proved**: the program-to-graph translation in `bench/regions.py` is
plain Python; only its renaming step is proved, for straight-line code
(`translate_rename`). Mismatch multiplicities, the fallback sort for
commutative nodes wider than 64 operands, and a direct spec of the one-call
refinement kernel are open (#56, #59). Polynomial time for these classes is
classical and not claimed as new; see `docs/contribution.md` and
`docs/related-work.md`.

## Results (all machine-checked)

| File | Statement |
|---|---|
| `MetaGraph/Basic.lean` | `metaGraph`, `IsBisim`, `Iso` (`E`-respecting), `labelRel`; `isBisim_iff_isMetaClosed`: bisimulations under `E` are exactly the closed sets of meta-nodes; `isBisim_bisimilar`: bisimilarity is the greatest bisimulation |
| `MetaGraph/IsoBisim.lean` | **`iso_iff_bisim_bijective`**: `Nonempty (Iso G H E) ↔ ∃ e : V ≃ W, IsBisim G H E (fun a b => e a = b)`, for **every** `E`; relational form `iso_iff_bisim_bijectiveRel` |
| `MetaGraph/Counterexample.lean` | self-loop vs 2-cycle: bisimilar under label equality, not isomorphic; **`bijection_cannot_be_dropped`**: two self-loops vs 2-cycle on the *same* node set, everything bisimilar, still not isomorphic |
| `MetaGraph/Counting.lean` | counting bisimulation (successors matched one-to-one = a perfect matching in the meta-graph); `counting_strictly_finer`; **`iso_iff_countingBisim_bijective`**; `counting_bijection_cannot_be_dropped` |
| `MetaGraph/Saturation.lean` | **`bisimilar_saturated`**: if self-bisimulations `S`, `T` saturate `E`, the greatest bisimulation inside `E` is a union of blocks; **`bisimilar_iff_quotient`**: it reduces exactly to the quotient graphs |
| `MetaGraph/Difunctional.lean` | `difunctional_iff_exists_labels`; **`bisimilar_iff_sum`**: for difunctional `E`, bisimilarity inside `E` = labelled bisimilarity on `G ⊎ H` (an equivalence, `bisimilar_equivalence`), i.e. Paige–Tarjan's `O(m log n)` setting |
| `MetaGraph/Trees.lean` | **`tree_iso_iff_countingBisimilar`**: rooted out-trees are isomorphic iff their roots are counting bisimilar (no bijection search); `plain_bisim_insufficient_on_trees` |
| `MetaGraph/Discrete.lean` | the fixpoint decides isomorphism when refinement is discrete (`iso_iff_bijectiveRel_of_functional`); **`iso_iff_exists_individualise`**: the branching step of individualisation–refinement |
| `MetaGraph/Abstraction.lean` | modal (must/may) block graphs; **`IsModalBisim.map`**: abstraction is sound; **`bisimilar_iff_prune`**: pruning `E` by the abstract verdict loses nothing, and the step recurses (`bisimilar_iff_prune_two_levels`) |
| `MetaGraph/EAware.lean` | E-aware pruning: **`bisimilar_iff_prune_coarser`** (cut `E` to bisimilarity inside any coarser `E'`) and **`bisimilar_iff_prune_labels`** (cut to same block of the stable partition of `G ⊎ H` refined from any labelling `E` respects; no abstract solve, and it iterates) |
| `MetaGraph/IRDepth.lean` | the class `IR_k`: **`iso_iff_exists_tuple`**. If `G` is discrete after individualising a `k`-tuple (`DiscreteAfter`, a property of `G` alone), then `G ≅ H` for any `H` iff some `k`-tuple of `H` makes counting bisimilarity a bijection. That is `n^k` refinements, polynomial for fixed `k` |
| `MetaGraph/IRBounds.lean` | **`card_aut_le`**: if `G` is discrete after a `k`-tuple then `|Aut G| ≤ n^k`, so the IR depth is at least `log_n |Aut G|`; also **`countingBisimilar_iff_sum`** and **`individualise_labelRel`** (the colour encoding used by `bench/ir.py`) |
| `MetaGraph/Forests.lean` | **`forest_iso_iff_roots`**: out-forests are isomorphic iff some bijection between their roots pairs counting-bisimilar roots, with no search (super-root plus the tree theorem) |
| `MetaGraph/Refinement.lean` | **`countingBisimilar_iff_cbIter`**: the meta-graph refinement (`R₀ = E`; keep `(a,b)` while its successors match bijectively inside the current relation) computes counting bisimilarity exactly, and **`exists_stable_le_card`** proves it stabilises within `|V|·|W|` rounds |
| `MetaGraph/Hanging.lean` | **`iso_iff_exists_assemblable`** (#20): for graphs *hanging after* a tuple (after individualisation, unpinned nodes have one parent and everything is reachable from pinned nodes), `G ≅ H` iff some tuple of `H` makes counting bisimilarity *assemblable* (checked locally, no search beyond the tuple). Contains `IR_k` (**`DiscreteAfter.hangingAfter`**) and rooted trees with `k = 1` (**`IsOutTree.hangingAfter`**) |
| `MetaGraph/Layered.lean` | **`iso_iff_exists_layered`** (#22): the undirected version. Each node's *layer* is its distance from the pinned nodes; a unique parent is required only in the layer below, and every edge must go down a layer, into layer 0, or back to the parent. If `G` is *layered after* a tuple, `G ≅ H` iff some tuple of `H` makes counting bisimilarity (with layers added to labels) layered-assemblable. Contains `IR_k` (**`DiscreteAfter.layeredAfter`**) |
| `MetaGraph/Rooted.lean` | **`tree_iso_iff`**: for a labelled undirected tree `T` (finite or infinite) and any node `c`, `T ≅ H` iff for some node `b` of `H`, counting bisimilarity with `c` individualised against `b` and distances from `c`/`b` added to labels passes the local layered-assembly check. Built on **`SimpleGraph.IsTree.rootedLayered`** (Mathlib trees) and **`iso_iff_exists_rooted`** (layers measured from the individualised nodes) |
| `MetaGraph/Amenable.lean` | **`identified_of_layeredAfter`** (#30): for finite undirected `G` layered after no individualisation and any finite undirected `H`, `G ≅ H` iff colour counts agree, so colour refinement alone identifies `G` (a formal instance of amenability). Also `CountingBisimilar.symm` and `CountingBisimilar.trans` |
| `MetaGraph/ColourRefinement.lean` | **`countingBisimilar_iff_crRel`** (#18): colour refinement as the code runs it (same colour, and the same number of successors in every class) computes counting bisimilarity, and agrees with the pair iteration round by round (`crRel_eq_cbIter`). **`countingBisimilar_iff_crRel_of_card`**: the round at which the number of classes stops growing is already counting bisimilarity, which is the kernel's stopping rule. **`isCountingBisim_of_equitable`**: any equitable partition refining the labels is a counting bisimulation |
| `MetaGraph/KernelSpec.lean` | **`isCountingBisim_of_cert`** (#8): a colouring the proved Pia checker `check_equitable` accepts is a counting bisimulation respecting the labels, so the hashing refinement kernel can never wrongly merge without being caught. **`countingBisimilar_le_of_rounds`**, **`hash_rounds_step`**: rounds that hash (old colour, commutative sum of successor hashes) never split counting bisimilar nodes, whatever the collisions |
| `MetaGraph/Extensional.lean` | **`iso_iff_roots_bisimilar`** (#35): on *extensional* graphs (no two distinct nodes bisimilar; in compiler terms, CSE/GVN at a fixpoint) with every node reachable from the roots, isomorphism under the labels is exactly bisimilarity of the roots, so the bijection comes for free. **`iso_iff_root_bisimilar`**: the single-root case. **`gvn_iso_iff_root_bisimilar`** (#37): the quotient by bisimilarity (the GVN normal form) is extensional, so two rooted programs have isomorphic normal forms iff their roots are bisimilar, with no assumption on the input. Also converse and composition of bisimulations (`IsBisim.symm`, `IsBisim.comp`) |
| `MetaGraph/RankRefinement.lean` | **`bisimilar_iff_setSig`**, **`countingBisimilar_iff_countSig`** (#38): on graphs with no infinite forward path (DAGs), one pass of colouring from the sinks up computes (counting) bisimilarity, with no fixpoint iteration. Each splits into *no wrong splits* for any function of the signature, hashes included, and *no wrong merges* for a collision-free one (checked at run time by #8). Implemented by the Pia kernels `topo_sinks_first` (the order) and `rank_colours` (the pass), each with a proved cost bound of `3n + m` iterations |
| `MetaGraph/Ports.lean` | **`portIso_iff`** (#39): with ordered operands (edges carry their operand position, at most one per position), rooted isomorphism is one parallel traversal from the roots: the pairs it reaches must agree on labels and present ports, and form a bijection. **`portIso_unique`**: at most one isomorphism fixes the root. **`portBisimilar_iff`**: bisimilarity is the agreement alone; the bijection check catches differences in sharing. `PortIso.toIso` links back to digraph isomorphism |
| `MetaGraph/PortSpec.lean` | **`portIso_of_cert`** (#39): a map the proved Pia checker `check_port_iso` accepts is an isomorphism of the CSR port graphs. The traversal itself is the Pia kernel `port_iso`, with a proved cost bound of `3n + m` iterations |
| `MetaGraph/Mixed.lean` | **`mixedIso_iff_canon`** (#42): with mixed operands (commutative instructions take a multiset, the others a tuple), sorting commutative operands by an isomorphism-invariant key reduces isomorphism to the ordered case, so it is again one traversal, provided distinct operands do not tie. **`MixedIso.ofCanon`**: soundness needs no condition. **`key_invariant_of_countingBisimilar`**: keys that agree on counting bisimilar nodes are invariant, as for the one-pass colouring of #38. **`noTies_of_extensional`**: after value numbering (#37) there are no ties. Pia kernel `canon_operands`, with a proved cost bound of `n + 67m` iterations |
| `MetaGraph/MixedTies.lean` | Ties among commutative operands (#45). **`key_invariant_of_mixedWellDefined`**: on a DAG, any order-aware signature (ordered operands in order, commutative ones as a multiset) is preserved by every mixed isomorphism, so it can be the sort key; it separates `sub x y` from `sub y x`. **`mixedIso_iff_mark`**: individualisation is exact; mark a node of H, try each node of G. Pia kernel `rank_colours_mixed`, with a proved cost bound of `3n + m` iterations |
| `MetaGraph/MixedSearch.lean` | Cutting down the tie search (#47). **`MixedIso.refl` / `trans` / `symm`**: mixed isomorphisms form a groupoid. **`mark_of_automorphism`**: candidates in one automorphism orbit succeed or fail together. **`mixedIso_iff_mark_of_orbit`**: when equal keys mean one orbit, any candidate decides, so the search never backtracks. **`key_invariant_of_downWellDefined`**: keys refined by the multiset of a node's users' keys stay invariant; **`MixedIso.relabel`** folds invariant keys into the labels so upward and downward passes can alternate |
| `MetaGraph/Shape.lean` | The general pattern ([docs/generalities.md](docs/generalities.md)). A **`Shape`** says what a node observes of its successors and when two observations count as the same; sets, multisets, tuples and the mixed case are instances. For every shape: **`key_invariant_of_hom`** (one pass from the sinks gives a key every homomorphism preserves; no axioms), **`hom_unique`** (into a normal form there is at most one homomorphism), **`exists_quotient`** (value numbering is a quotient). **`key_invariant_mixed`** recovers the #45 theorem as an instance |
| `MetaGraph/ShapeEquiv.lean` | Equivalence and isomorphism for any regular shape ([docs/findings.md](docs/findings.md)). **`behEq_iff_key`**: one pass decides behavioural equivalence. **`key_invariant_round`**: rounds stay invariant on cyclic graphs (no axioms). **`rooted_shapeIso_iff`**: for value-numbered graphs, a rooted isomorphism exists iff the root keys are equal. **`eShape`**, **`eShape_regular`**: the shape whose labels are compared by an arbitrary equivalence E is regular, so all of this holds for any E |
| `MetaGraph/Twins.lean` | A no-backtracking class (#49). **`twinSwap`**: swapping twins is an automorphism. **`mixedIso_iff_mark_of_twins`**: when the candidates are twins, one of them decides. Pia kernels `twins`, `find_tie`, `refine_mixed_round` |
| `MetaGraph/RoundSpec.lean` | Checked refinement rounds (#33). **`FnCert.fn`**: what the Pia kernel `check_fn` proves (a sorted permutation along which equal keys have equal blocks) makes the blocks a function of the keys. **`no_wrong_splits`**: rounds accepted by the Pia kernel `check_round` never separate counting-bisimilar nodes, whatever the hash collisions. **`blocks_exact`**: with the `check_equitable` certificate, the final blocks are exactly counting bisimilarity |
| `MetaGraph/Mismatch.lean` | Where two graphs differ (#58, [docs/region-ir.md](docs/region-ir.md)). **`exists_local_mismatch`**: if a key of one graph is absent from the other, some node has successors that all have partners while its own observation matches no node of the other graph. The first mismatch is at an instruction, for any shape |
| `MetaGraph/PortedUsers.lean` | **`key_invariant_of_portedDown`** (#58): keys refined by a node's uses, with the operand position at ordered users, are preserved by every mixed isomorphism. Tells apart the operands of one `concat`. Pia kernel `rank_users_ported`, within a proved `2n + m` iterations |
| `MetaGraph/Rename.lean` | **`translate_rename`** (#59): the graph of a straight-line program over named locations is unchanged, node for node, when the locations are renamed by an injective map. The first proved piece of the program-to-graph translation of [docs/region-ir.md](docs/region-ir.md) |
| `MetaGraph/Reorder.lean` | Reordering independent instructions (#59, #68). `Reorder`: adjacent instructions that neither read nor write each other's destination are swapped, repeatedly. **`reorder_giso`**: the graphs are isomorphic by an explicit permutation of node numbers. **`reorder_keys_multiset`**: with each node labelled by the term it computes, the two graphs have the same canonical labels with the same multiplicities, so the nodes listed in canonical order are the same sequence. Locations may be reused |
| `MetaGraph/ReorderRegions.lean` | Reordering inside loops and groups (#68). Nodes are named after what produced them (`instr t`, `entry t`, `exit t`, `carry t r`, `latch t r`), so a graph is a multiset of named nodes and no renumbering is needed. `runN` translates programs with loops and groups (a group is a region without carries; a region's exit takes its operands from a function of the multiset of its nodes). **`instrStep_comm`**: two independent instructions commute in any stack of open regions. **`runN_move`**: an instruction moves across a whole block of loops and groups whose instructions are all independent of it. **`reorder_graphN`**: both kinds of reordering, at any nesting depth and among group members, leave the named graph equal. Swapping two whole regions with each other is not covered |
| `MetaGraph/SCC.lean` | Strongly connected components (#68). **`Iso.sc_iff`**, **`Iso.condensation`**: an isomorphism carries components onto components, so isomorphic graphs have isomorphic condensations. **`condensation_antisymm`**: the condensation has no cycle. **`IsBisim.reach_forth`**: bisimulations match paths. **`sc_map_of_functional_bisim`**: a map that is a bisimulation (a quotient map) sends each component into one component |
| `MetaGraph/AllocLoops.lean` | Register allocation with reuse across loops (#59). Programs are flat lists of instructions, loop-begin and loop-end markers; `run` translates them with entry, exit, `carry` and `latch` nodes as `bench/regions.py` does. **`ValidL`**: reads see the value their location holds, a loop-invariant value's location is not written in the loop, and every carried value is in its location at the loop end. **`translateL_alloc`**: a valid allocation leaves the graph unchanged, node for node, at any nesting depth. **`translateL_two_allocs`**: two valid allocations give equal graphs. Pia kernel `check_alloc_loops` decides validity (memory safety and cost bound proved; agreement with `ValidL` tested) |
| `MetaGraph/Alloc.lean` | Register allocation with reuse (#59). **`Alloc.Valid`**: every source an instruction reads is the value its location holds at that point. **`translate_alloc`**: a valid allocation leaves the graph of a straight-line program unchanged, node for node. **`translate_two_allocs`**: two valid allocations of one program give equal graphs, however differently they reuse locations. Pia kernel `check_alloc` decides validity within a proved `locations + n + reads` iterations |
| `MetaGraph/LocalCanon.lean` | Local canonicalisation. A **`Canonicaliser`** puts an instruction in canonical form from the instruction alone (a fixed traversal of its fields); E is "equal canonical forms". **`nfIso_iff_portIso`**: isomorphism up to E is exactly port isomorphism of the canonicalised graphs, so no keys, sorting or search are needed; **`nfIso_iff_traversal`**: it is one traversal. **`nfShape_regular`**: the equivalence theorems apply. **`mirrorCanon`**: `gt x y` as `lt y x`. Pia kernel `canon_rank` canonicalises and keys in one pass, within a proved `3n + 3m` iterations |
| `bench/` | refinement-history and E-aware pruning benchmark: proved Pia kernels (`bench/pia/Bisim.pia`), Python driver and reference, seven workloads; findings in `docs/benchmark.md` (measured, not proved) |
| `docs/cost-comparison.md` | meta-graph vs partition refinement (bisimulation) and association graph (isomorphism) |
| `docs/recursive-meta-graphs.md` | recursing up (pairs of pairs) vs down (block hierarchies) for bisimulation inside arbitrary `E` |
| `docs/iso-in-p.md` | which isomorphism classes this approach puts in P, and the Cai–Fürer–Immerman barrier |
| `paper/` | the paper in LaTeX, self-contained: statements in ordinary notation with proof sketches and the Lean name of each (`make` in `paper/` builds the PDF); open items in #73 |
| `docs/oracle-cost.md` | what a class oracle with checked witnesses would cost on a meta-graph of hyperedges (reasoned and cited, nothing proved; #76) |
| `docs/contribution.md` | **what is new here and what is not**, against the literature: machine-checked completeness theorems for colour refinement (including tree isomorphism), the local assembly principle, verified kernels |

Takeaway: with `E` held fixed, isomorphism is exactly bisimulation whose
matching is a bijection. The choice of `E` does not separate the two notions.

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean scripts/Axioms.lean   # every declaration: no sorry, standard axioms only
```

The toolchain is pinned in `lean-toolchain` and Mathlib in `lakefile.toml`;
[elan](https://github.com/leanprover/elan) installs both. The workflow in
`.github/workflows/lean.yml` runs the same three steps.

## Rerunning the Pia proofs and the benchmarks

The kernels in `bench/pia/Bisim.pia` are written in
[Pia](https://github.com/pia-language/pia-lang), whose compiler `piac`
proves a program before compiling it. To get `piac`, clone that repository
and build it with Bazel as its
[getting-started page](https://github.com/pia-language/pia-lang/blob/main/docs/getting-started.md)
describes (`bazel build //tools/piac`; the first build compiles parts of
LLVM and takes a while), then put `piac` on your `PATH`.

```sh
piac --verify bench/pia/Bisim.pia        # prove every kernel; ends with "N proved, 0 failed"
python3 bench/test_regions.py            # the tests build the shared library on first use
python3 bench/run.py --mode eaware       # a benchmark; see docs/benchmark.md
```

The Python side needs `numpy` and a C compiler (`cc`) to link the library.
Pia is still changing: the results here were last proved with
`piac 0.1.0+1177.f2b669baea70`, and a later build may need small changes
to the source. `docs/benchmark.md` records which build measured what.

## License

Apache-2.0; see [LICENSE](LICENSE). The Lean dependencies (Mathlib and the
packages it brings in) are fetched by Lake and are not part of this
repository; they are under Apache-2.0, except `lean4-cli`, which is MIT.
