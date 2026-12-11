# meta-graph-equivalence

Repo for exploration of the relation between bisimulation and isomorphism
equivalence using a meta-graph, formalised in Lean 4 with Mathlib.

## The idea

Given digraphs `G : Digraph V`, `H : Digraph W` and an *equivalence function*
`E : V → W → Prop`, the **meta-graph** has nodes `V × W` and an edge
`(a,b) ⟶ (a',b')` iff `E a b ∧ G.Adj a a' ∧ H.Adj b b'`.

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
| `bench/` | refinement-history and E-aware pruning benchmark: proved Pia kernels (`bench/pia/Bisim.pia`), Python driver and reference, seven workloads; findings in `docs/benchmark.md` (measured, not proved) |
| `docs/cost-comparison.md` | meta-graph vs partition refinement (bisimulation) and association graph (isomorphism) |
| `docs/recursive-meta-graphs.md` | recursing up (pairs of pairs) vs down (block hierarchies) for bisimulation inside arbitrary `E` |
| `docs/iso-in-p.md` | which isomorphism classes this approach puts in P, and the Cai–Fürer–Immerman barrier |
| `docs/contribution.md` | **what is new here and what is not**, against the literature: machine-checked completeness theorems for colour refinement (including tree isomorphism), the local assembly principle, verified kernels |

Takeaway: with `E` held fixed, isomorphism is exactly bisimulation whose
matching is a bijection. The choice of `E` does not separate the two notions.

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```
