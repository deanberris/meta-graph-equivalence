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
7. **Use Pia (pia-lang.dev) for the algorithms.**
   → `bench/pia/Bisim.pia` (proved kernels), `bench/pia_bisim.py` (PR #2).
8. **Use the latest Pia compiler and REPL builds, not the 0.1.0 release.**
   → built with `piac 0.1.0+1143.2a71facb34a3`; findings in
   `docs/benchmark.md` and `bench/results/` (PR #2).
9. **Try E-aware refinement.** Colour G ⊎ H by the connected components of
   E, refine, and cut to same-block pairs, iterated. This is about 7× faster
   than unpruned on E = ⊤ and 1.8× on a random E, and exact on label E. It
   does nothing for interval (tolerance) E, which disproves the prediction
   made in entry 8's write-up.
   → `MetaGraph/EAware.lean`, `bench/pia/Bisim.pia` (`components`, `cut`),
   `docs/benchmark.md` (PR #2).
10. **Always commit and push as we go; use issues to track future potential
    directions.** New `CLAUDE.md` rule. Issues #3–#15 (label `direction`)
    cover the open steps from `docs/benchmark.md`,
    `docs/recursive-meta-graphs.md` and `docs/iso-in-p.md`, and those docs
    link to them.
11. **Merge as soon as a PR is green, to keep preserving history as
    understanding evolves.** New `CLAUDE.md` rule: merge commits, never
    squash. PR #2 merged under it.
12. **Work on issue #3, sparse candidate lists.** The pruning kernels are now
    O(n₁ + candidates). This gives 5.5× on a random E (was 1.8×) and 4.5× on
    label E (was 1.6×), and the overhead of `eaware` on interval E drops to
    3–11%. Dense still wins when E is near ⊤. The final counter run is still
    dense, which is now #16.
    → `bench/pia/Bisim.pia` (`*_sparse`, `scatter`), `bench/pia_bisim.py`
    (`Pairs`), `docs/benchmark.md`.
13. **Keep going until we either beat the known lower bounds or have a
    plausible bounded algorithm for isomorphism on a class of graphs in P.**
    - The lower-bound goal is out of reach. The best known hardness is DET
      (Torán 2004), and nothing here moves it.
    - The class goal comes first. `MetaGraph/IRDepth.lean` defines
      `DiscreteAfter` (counting refinement against itself separates every
      node once the tuple `as` is individualised). `iso_iff_exists_tuple`
      proves that isomorphism with any `H` is then decided by `n^|as|`
      counting-refinement fixpoints.
14. **Work on #20: IR_k modulo twins.** (2026-12-11)
    - `MetaGraph/Hanging.lean` proves a class that contains both `IR_k` and
      rooted trees.
    - `iso_of_assemblable` (no class assumption): suppose a counting
      bisimulation `R` has *bi-unique* pairs (each is the other's only
      partner). Suppose also that, outside those pairs, every node has one
      parent and every node is reachable from a pair. Then an isomorphism
      exists, assembled from the local successor bijections.
    - `HangingAfter G κ as` and `iso_iff_exists_assemblable`: if `G` is
      hanging after `as`, then isomorphism is decided by `|W|^|as|` checks
      of that condition.
    - Inclusions: `DiscreteAfter.hangingAfter` and `IsOutTree.hangingAfter`
      (with k = 1).
    → `MetaGraph/Hanging.lean`.
15. **Measure the hanging class against `IR_k`.** (2026-12-11) 960 runs,
    n = 50…1600.
    - Out-trees, 3-regular cores with twin leaves, and 3-regular cores with
      hanging out-trees need k = 0 in the new class. `IR_4` decides none of
      them.
    - Random graphs and 3-regular graphs are unchanged.
    - Undirected trees and CFI stay outside both classes (#22, #19).
    - The reference gained closed-walk and BFS-distance invariants, because
      VF2 and VF2++ stalled on non-isomorphic 3-regular pairs.
    → `docs/iso-in-p.md`, `bench/results/ir_results.csv`.
16. **Port the implementations to Pia where it is much faster than
    Python.** (2026-12-11)
    - New verified kernels: `stable_counting` (the refinement fixpoint in
      one call) and `assemblable_side` (the hanging-class check). The
      hanging method is 3–9× faster and now costs about the same as
      `IR_k`. Refinement on 3-regular graphs is 1.5–2.7× faster.
    - Found a piac code-generation bug: a vectorised store of `false` into
      `[bool]` clears only N/8 bytes. Reproducer in `bench/pia/repro/`.
      Earlier results are unaffected, because every affected buffer was
      freshly zeroed. Reused flags are now `u8`.
    - Next: incremental refinement for the candidate search (#25).
    → `bench/pia/Bisim.pia`, `bench/ir.py`, `docs/iso-in-p.md`,
    `docs/benchmark.md`.
17. **Undirected pendant trees (#22).** (2026-12-11)
    - `Hanging.lean` needs one parent per unpinned node, which fails in
      undirected graphs as soon as a node has degree two. The new class
      measures each node's layer (distance from the pinned nodes) and asks
      for a unique parent only in the layer below; every other edge must
      go into layer 0 or back to the parent.
    - Proved: `iso_of_layeredAssemblable` (generic assembly from layer 0
      down), `iso_iff_exists_layered` (the decision theorem, with `H`'s
      layers computed from `H` alone), `pinned_map`, `dist_map` (layers are
      isomorphism-invariant), and `DiscreteAfter.layeredAfter`.
    - Implemented as `layered_witness` / `decide_layered` in `bench/ir.py`,
      with a new verified Pia kernel, `layered_side`. Checked against brute
      force on 1200 small graphs.
    - Measured over 1800 runs, n = 50…1600, with 0 disagreements.
      Undirected random trees and 3-regular cores with pendant trees need
      **k = 0 at every size**, where `IR_4` fails from n ≈ 100 and the
      hanging class from n ≈ 400–800. The cost is milliseconds.
    - Limit: many small twin components (#28). Fixed along the way: the
      benchmark seeds now come from a stable hash.
    → `MetaGraph/Layered.lean`, `bench/ir.py`, `bench/pia/Bisim.pia`,
    `docs/iso-in-p.md`.
18. **Get to a point that shows the approach contributes something new.**
    (2026-12-11)
    - Literature check:
      - Colour refinement's power is characterised: the graphs it
        identifies are the amenable graphs (Arvind, Köbler, Rattan,
        Verbitsky).
      - McKay–Piperno canonical labelling is formalised in Isabelle
        (Banković et al.).
      - The existing Lean work on Weisfeiler–Leman (DeepMind formal-papers,
        atlas-lean) proves only the invariance direction; atlas-lean
        *states* identification as an open "wanted" item.
    - Exhaustive check: every undirected graph on ≤ 7 nodes in the layered
      class with k = 0 is amenable. So complexity alone is not the novelty.
    - Proved: `iso_iff_exists_rooted` (layers measured from the
      individualised nodes), `SimpleGraph.IsTree.rootedLayered` (every
      undirected tree, of any cardinality, is in that class at any node),
      and `tree_iso_iff` (tree isomorphism by one individualisation,
      counting refinement and a local check).
    → `MetaGraph/Rooted.lean`.
    - `decide_rooted` in `bench/ir.py` implements the theorem and agrees
      with brute force. Trees up to n = 6400 always need `k = 1`.
    - New `docs/contribution.md`: what is new (the completeness direction,
      machine-checked; local assembly for graphs of any cardinality;
      verified kernels tied to theorems), what is not (polynomial time),
      and what would strengthen the claim (#30, #18, #8).
    → `bench/ir.py`, `docs/contribution.md`, `docs/iso-in-p.md`.
19. **Do #30: the formal bridge to amenability.** (2026-12-11)
    - Proved `identified_of_layeredAfter`. For a finite undirected `G`
      layered after no individualisation, and any finite undirected `H`,
      `G ≅ H` iff colour counts agree. So colour refinement alone
      identifies these graphs, which turns the exhaustive check of
      entry 18 into a theorem.
    - Along the way: `CountingBisimilar.symm` and `.trans` (converse and
      composition), walk transfer along counting bisimulations, and layer
      invariance under equal counts.
    → `MetaGraph/Amenable.lean`, `docs/contribution.md`, `docs/iso-in-p.md`.
20. **Work on #18 and #8.** (2026-12-11)
    - #18, proved:
      - `crRel_eq_cbIter`: colour refinement as the code runs it (refine
        by the number of successors in each class) agrees with the pair
        iteration round by round.
      - `countingBisimilar_iff_crRel`: so it computes counting
        bisimilarity.
      - `countingBisimilar_iff_crRel_of_card`: the kernel's stopping rule
        (the number of classes stopped growing) is correct.
      - `isCountingBisim_of_equitable`: equitable partitions are counting
        bisimulations.
      - The bridge is `matching_iff_counts`: inside an equivalence
        relation, a matching of successors exists iff the successors meet
        every class equally often.
    → `MetaGraph/ColourRefinement.lean`.
    - #8: the refinement kernel hashes signatures, so it cannot be proved
      exact. Split the question in two:
      - *No wrong merges*, checked at run time. New Pia kernel
        `check_equitable` (all 691 goals of `Bisim.pia` prove): it accepts
        an untrusted certificate (edge owners, a matching of each node's
        edges onto its block representative's, and its inverse) only if
        its ∀-postconditions hold. `isCountingBisim_of_cert`: those
        postconditions make "same colour" a counting bisimulation.
      - *No wrong splits*, proved for any hash: `crRel_le_of_rounds`,
        `countingBisimilar_le_of_rounds`, `hash_rounds_step`. That the Pia
        code has this shape is left to #33.
      - `ir.certified`, `ir.CERTIFY`; `bench/test_certify.py`: 600 stable
        colourings accepted; 1186 perturbed ones, accepted exactly when
        brute force finds them equitable. 3.5 ms for the check at
        n = 200,000.
    → `MetaGraph/KernelSpec.lean`, `bench/pia/Bisim.pia`, `bench/ir.py`.
21. **Context: the compiler origin of the question.** (2026-12-11)
    - The owner's original setting: proving two instruction DAGs
      equivalent under `E`, where instructions can be equivalent but not
      identical. Relaxing to `E` gave structural equivalence in time linear
      in the edges of both graphs.
    - How it fits what is proved here:
      - The linear-time relation is (counting) bisimilarity. It is linear
        on DAGs by rank-ordered refinement (cited: Dovier, Piazza and
        Policriti).
      - It is equivalence of unfoldings: same computed expressions up to
        `E`.
      - It is isomorphism only once a bijection is added
        (`iso_iff_countingBisim_bijective`). The difference is sharing.
    - Conjecture (#35): on extensional (CSE-normal) rooted graphs,
      bisimilarity under `E` *is* isomorphism. So the linear-time check
      decides DAG isomorphism after value numbering.
    → issue #35.
22. **Prove #35, and list what else could be proved.** (2026-12-11)
    - Proved `iso_iff_roots_bisimilar`. On extensional graphs (CSE/GVN at a
      fixpoint) where every node is reachable from the roots, isomorphism
      is bisimilarity of the roots. Plain bisimulation suffices, and no
      finiteness is needed.
    - Along the way: `IsBisim.symm`, `IsBisim.comp`, `Bisimilar.symm` and
      `Bisimilar.trans` under label relations.
    - New directions: #37 (GVN quotient), #38 (one-pass rank refinement
      and a linear Pia kernel), #39 (ordered operands).
    → `MetaGraph/Extensional.lean`.
23. **Do both #37 and #38.** (2026-12-11)
    - #37 proved:
      - `gvn_extensional`: the quotient by bisimilarity is extensional.
      - `bisimilar_gvn_iff`: passing to the quotient preserves
        bisimilarity.
      - `gvn_iso_iff_root_bisimilar`: so two rooted programs have
        isomorphic GVN normal forms iff their roots are bisimilar.
    → `MetaGraph/Extensional.lean`.
    - #38 proved: on graphs with no infinite forward path, a signature
      colouring (sets of successor colours, or counts of them) computes
      (counting) bisimilarity in one pass. Each half is stated separately:
      - well-defined gives no wrong splits, for any hash;
      - faithful gives no wrong merges.
      `exists_setSig_colouring` builds the colouring by well-founded
      recursion.
    → `MetaGraph/RankRefinement.lean`.
    - Pia kernel `rank_colours`:
      - It checks the given order is sinks first and rejects it otherwise.
      - It has a proved cost bound of `3n + m` iterations, on any input,
        through a run-time edge budget.
      - All 722 goals of `Bisim.pia` prove.
    - `bench/test_rank.py`:
      - 800 random DAGs: the same partition as the fixpoint, certified by
        #8.
      - Invalid orders are rejected.
      - 10⁶ nodes: 55 ms against 214 ms for the fixpoint.
      - The Python topological sort (1.5 s) is not yet a kernel.
    → `bench/pia/Bisim.pia`, `bench/ir.py`.
24. **Do #39: ordered operands.** (2026-12-11)
    - Proved, for port graphs (at most one edge per node and operand
      position):
      - `PairReach.le`: from the roots, every port bisimulation contains
        the pairs reached by following equal ports.
      - `portBisimilar_iff`: bisimilarity is agreement on those pairs.
      - `portIso_iff`: isomorphism is agreement plus a bijection. Only `G`
        needs to be reachable from its root.
      - `portIso_unique`: at most one isomorphism fixes the root.
      - `PortIso.toIso`: the link back to digraph isomorphism.
    → `MetaGraph/Ports.lean`.
    - Pia:
      - `port_iso`, the traversal, with a proved cost bound of `3n + m`
        iterations.
      - `check_port_iso`, with ∀-postconditions. `portIso_of_cert` turns
        its acceptance into a port isomorphism.
      - All 882 goals of `Bisim.pia` prove.
    → `MetaGraph/PortSpec.lean`.
    - `bench/test_ports.py`:
      - 1500 pairs agree with brute force. 751 are isomorphic, and 18 are
        bisimilar but not isomorphic.
      - At 10⁶ nodes: 173 ms, or 252 ms with the certificate.
    - New direction: #42, mixed commutative and ordered operands.
25. **Implement the topological sort in Pia too.** (2026-12-11)
    - New kernel `topo_sinks_first`: Kahn's algorithm on the predecessor
      lists from `transpose`.
      - It returns how many nodes it placed, which is `n` iff the graph is
        acyclic.
      - Its cost bound of `3n + m` iterations is proved for any input,
        through the same run-time edge budget as `rank_colours`.
      - All 931 goals prove.
      - Its order needs no trust, because `rank_colours` validates it.
    - `ir.topo_order` now uses it; the numpy version is kept as
      `topo_order_py`.
    - `test_rank.py`:
      - The order is valid on 800 DAGs and `None` once a back edge is
        added.
      - 10⁶ nodes: about 70 ms against 1.3 s for numpy, so the whole
        one-pass pipeline takes about 140 ms against about 200 ms for the
        fixpoint.
    → `bench/pia/Bisim.pia`, `bench/ir.py`.
26. **Do #42: mixed operands.** (2026-12-11)
    - Proved: sorting commutative operands by invariant keys is exact
      without ties (`mixedIso_iff_canon`) and sound always
      (`MixedIso.ofCanon`).
    - Keys that agree on counting bisimilar nodes are invariant
      (`key_invariant_of_countingBisimilar`), and extensional graphs have no
      ties (`noTies_of_extensional`).
    → `MetaGraph/Mixed.lean`.
    - Pia kernels `sort_slice` and `canon_operands` (cost bound `n + 67m`
      iterations); all 990 goals prove.
      - The first version checked for ties during the insertion sort and so
        missed some; the brute-force test caught it.
      - The fix runs a separate pass after the sort.
      - Splitting the sort into a helper with its own cost bound made the
        cost goal provable at once.
    - `ir.mixed_iso`:
      - keys from the one-pass colouring of the union;
      - the canonical form, with a numpy check that operands were only
        permuted;
      - then the certified traversal of #39.
    - `ir.gvn_normal_form` (#37 in numpy).
    - `bench/test_mixed.py`:
      - 2000 small pairs agree with brute force when decided: 970 iso, 960
        not iso, 70 ties.
      - A raw 10⁶-node DAG ties.
      - Its value-numbered form (8.3·10⁵ nodes) decides in 0.57 s.
    - New direction: #45 (ties).
27. **Do #45: ties among commutative operands.** (2026-12-11)
    - Proved: an order-aware signature is invariant under every mixed
      isomorphism on a DAG (`key_invariant_of_mixedWellDefined`), and
      individualisation is exact (`mixedIso_iff_mark`).
    → `MetaGraph/MixedTies.lean`.
    - Pia kernel `rank_colours_mixed`: order-sensitive fold at ordered
      nodes, commutative sum elsewhere, cost bound `3n + m`; all 1023
      goals prove.
    - `ir.mixed_iso` now uses order-aware keys and, on a tie, marks a tied
      operand and recurses, within limits on marks and passes.
    - `bench/test_mixed.py`, same 2000 pairs as #42:
      - ties fall from 70 to 29 with order-aware keys;
      - one mark resolves each of the 29 (40 candidates tried);
      - all 2000 decided, all agree with brute force (998 iso, 1002 not).
      - A raw 10⁶-node DAG still stops at the pass limit; the value-numbered
        form decides in 0.64 s.
    - New direction: #47 (bound or prune the search).
28. **Work on #47: bound or prune the tie search.** (2026-12-11)
    - Proved: mixed isomorphisms compose and invert; candidates in one
      automorphism orbit are interchangeable (`mark_of_automorphism`); with
      keys that separate orbits the search never backtracks
      (`mixedIso_iff_mark_of_orbit`); keys refined over a node's users are
      invariant (`key_invariant_of_downWellDefined`).
    → `MetaGraph/MixedSearch.lean`.
    - `ir.mixed_keys(updown=1)`: a counting pass over the transpose, then
      another order-aware pass. Used only after a tie.
    - `bench/test_mixed.py`:
      - small pairs needing a mark: 29 → 12;
      - 300 DAGs with duplicated values: pairs needing a mark 153 → 44,
        candidates tried 857 → 58, backtracking isomorphic pairs 117 → 1.
    - Not done: a class proved to have the orbit property, and order-aware
      keys on cyclic graphs. New direction: #49.
29. **Go the other direction: find the generalities.** (2026-12-11)
    - The set, multiset, tuple and mixed cases are instances of one
      structure, `Shape` (observations, renaming, and a relation `sim` for
      "same observation").
    - Proved for every shape: `key_invariant_of_hom`, `hom_unique`,
      `exists_quotient`, `quotient_wellDef`. The #45 theorem follows as an
      instance (`key_invariant_mixed`).
    → `MetaGraph/Shape.lean`, `docs/generalities.md`.
    - The coalgebraic view is from the literature; the doc says so.
    - New direction: #51 (converse, iso = equivalence + bijection,
      individualisation, E as a shape, a generic kernel).
30. **Follow #51 to a reportable finding; include #49; implement in Pia
    with Python references.** (2026-12-11)
    - Equivalence, proved for every regular shape: `behEq_iff_key`,
      `key_invariant_round`; `eShape` makes E a parameter.
    - Isomorphism, proved: `rooted_shapeIso_iff`, `shapeIso_iff_range`,
      `aut_trivial`.
    → `MetaGraph/ShapeEquiv.lean`.
    - #49: `twinSwap`, `mixedIso_iff_mark_of_twins`.
    → `MetaGraph/Twins.lean`.
    - Pia kernels `find_tie`, `twins`, `refine_mixed_round`, each with a
      proved cost bound and a Python reference; 1105 goals prove.
    - Measured: order-aware rounds on cyclic graphs cut ties from 10 to 8
      of 1000; twin pruning skips 2 candidates in 300 graphs (twins are
      rare); symmetric graphs (rook 4×4 vs Shrikhande) are decided
      correctly with a bounded search.
    - Polynomial-time question: a ladder, not a partition.
    → `docs/findings.md`.
    - New direction: #53.
31. **Canonicalisation by local fields: prove it and add the fused Pia
    kernel.** (2026-12-11)
    - Proved: with a canonicaliser that looks only at the instruction,
      isomorphism up to E is port isomorphism of the canonical forms
      (`nfIso_iff_portIso`), hence one traversal (`nfIso_iff_traversal`);
      the shape is regular (`nfShape_regular`); example `mirrorCanon`.
    → `MetaGraph/LocalCanon.lean`.
    - Pia kernel `canon_rank` (helpers `place_slice`, `key_slice`): cost
      bound `3n + 3m`; 1153 goals prove. Splitting both inner loops into
      helpers was needed for the cost goal.
    - `ir.local_iso`, with Python reference `canon_rank_py`.
    - `bench/test_local.py`: 2000 pairs agree with brute force; fused
      pass 0.17 s and whole check 0.75 s at 10⁶ nodes.
32. **Do #33 next: the Pia side of "no wrong splits".** (2026-12-11)
    - Approach: check each round instead of proving the hash table.
      Proving the linear-probing `renumber` functional looked too hard for
      the solver; a checker with an untrusted sort as witness is linear
      and proves.
    - Pia kernels `check_fn` and `check_round` (spec functions `hterm`,
      `ssum`, `sigv`, `sig_at`, `step_at`); 1261 goals prove. `sig_at`
      had to be `@opaque` with a runtime twin, or the quantified
      invariant hung.
    - Proved in Lean: `FnCert.fn`, `no_wrong_splits`, `blocks_exact`
      (standard three axioms).
    → `MetaGraph/RoundSpec.lean`.
    - `ir.stable_certified` runs `refine_counting` and `renumber` round
      by round under the checks, then `check_equitable`.
    - `bench/test_rounds.py`: 600 graphs, 1525 rounds, all accepted, same
      blocks as `stable_counting` and as a brute-force refinement;
      changed signatures, wrong splits and bad witnesses all rejected.
      Certified run 0.31 to 0.44 s against 0.04 s uncertified on 200,000
      to 300,000 nodes.
    - Not covered: the one-call kernel `stable_counting`, the other
      signature kernels, and the hand transcription of Pia contracts into
      Lean structures.
    - New direction: #56.
33. **A region IR with two compilers, and BERT overlaid on it.**
    (2026-12-11)
    - Direction: explore a generic IR with copy, compute, transform and loop, no
      branches, reorderable groups at one dependency level, one-for-one
      respelling between compilers, a first-mismatch report; regions are
      an entry node and an exit node; overlay BERT with a built-in MATMUL
      and SIMD; assume unlimited registers and memory.
    - Model and translation to a rooted acyclic meta-graph (exit nodes
      commutative, carry/latch nodes for loop-carried values).
    → `bench/regions.py`, `docs/region-ir.md`.
    - BERT-base, BERT-large and a 64,041-instruction scale-up, emitted by
      two compilers: isomorphic in one key pass, no search.
    → `bench/bert_regions.py`.
    - Gap found: with indistinguishable weights the heads tie, because
      the user pass of #47 ignores operand positions. Closed by the Pia
      kernel `rank_users_ported` and `key_invariant_of_portedDown`.
    → `MetaGraph/PortedUsers.lean`.
    - First mismatch: `exists_local_mismatch`.
    → `MetaGraph/Mismatch.lean`.
    - 1304 Pia goals prove; `bench/test_regions.py` agrees with a
      kernel-free reference on 600 programs and 597 mutations.
    - Not covered: the translation is unproved Python; repeated identical
      instructions can exhaust the search ("tie"); commutative nodes wider
      than 64 operands use an unproved numpy sort.
    - New direction: #59.
34. **Describe the instruction set generically, for exploration only.**
    (2026-12-11)
    - Reworded `docs/region-ir.md`, `bench/bert_regions.py`, entry 33 and
      issues #58, #59 and PR #60 so the IR is presented as a generic
      region-structured instruction set, not a model of a specific one.
    - No change to code behaviour or results. Earlier commit messages
      keep their wording; history is not rewritten.
35. **Strengthen the findings: a reference check on related published
    work.** (2026-12-11)
    - Checked the citations by web search and recorded a status for each
      (confirmed, secondary, details unread, not checked).
    → `docs/related-work.md`.
    - Corrections: title and authors of the LMCS coalgebraic refinement
      paper; Neuen–Schweitzer is STOC 2018; credit for the colour
      refinement bound.
    - Closest prior work found: generic coalgebraic partition refinement
      (the `Shape` idea is not new), certificates by distinguishing
      formulas, value-graph translation validation for LLVM, the RVSDG
      for regions, and semantic equivalence checkers for ML graphs.
    - Two primary sources could not be opened from the session; nine
      entries remain unchecked.
    - New direction: #62.
36. **Allow the paper hosts and continue the strengthening.**
    (2026-12-11)
    - Added `dash.harvard.edu`, `jtristan.github.io`, `dl.acm.org`,
      `arxiv.org`, `export.arxiv.org` to the environment's allowed hosts.
    - Read Tristan, Govereau and Morrisett (PLDI 2011) in full, the RVSDG
      paper and the outerplanar abstract; the ACM site refused the
      Alpern–Wegman–Zadeck download.
    → `docs/related-work.md`.
    - Finding: the equivalence half of the region comparison is their
      hash-consed value graph on acyclic graphs. The correspondence,
      first mismatch, multiset groups, acyclic loops and proved cost
      bounds are what is particular here.
    - `regions.equivalent`: equality up to sharing, tested on 600 copies
      and 233 programs with a recomputed value.
    - Proved: `translate_rename`, renaming locations leaves the graph of
      a straight-line program unchanged.
    → `MetaGraph/Rename.lean`.
    - Not done: baselines (a nauty binding did not build); loops, groups
      and register reuse in the Lean model of the translation.
37. **Continue with register allocation and reuse.** (2026-12-12)
    - Proved: under an allocation that never reads a value after its
      location was given to another (`Alloc.Valid`), the allocated
      program has the same graph as the value program
      (`translate_alloc`); two valid allocations give equal graphs
      (`translate_two_allocs`). Axioms: propext, Quot.sound.
    → `MetaGraph/Alloc.lean`.
    - Pia kernel `check_alloc` (helper `reads_held`): decides validity
      in one pass, cost bound proved; 1337 goals prove.
    - `bench/test_alloc.py`: three allocators, 1000 programs, equal
      graphs; a buggy allocator is rejected 928 times out of 1000 and
      harmless the other 72; 14 ms for 10⁶ instructions.
    - Not covered: loops and groups in the Lean model; the converse
      (equal graphs imply the programs differ only by allocation).
38. **Continue with loops encoded the way we have it.** (2026-12-12)
    - Lean model of the translation with loops: flat tokens, a stack of
      open regions, entry and exit nodes, `carry` at the first read of a
      location the body writes, `latch` at the loop end.
    - Proved: under `ValidL` (reads see the value their location holds;
      a loop-invariant value's location is not written in the loop;
      carried values are in place at the loop end) the allocated program
      has the same graph (`run_alloc`, `translateL_alloc`); two valid
      allocations give equal graphs (`translateL_two_allocs`). Axioms:
      propext, Quot.sound.
    → `MetaGraph/AllocLoops.lean`.
    - Pia kernel `check_alloc_loops` (helpers `push_exposed`,
      `close_loop`): memory safety and cost bound proved; 1451 goals
      prove. That it decides `ValidL` is tested, not proved.
    - `bench/test_alloc_loops.py`: 1000 programs, 5510 loops; allocators
      that respect loops give equal graphs; without the loop rule 1693
      of 2000 are rejected, all with a different graph; 3286 valid
      random merges all give equal graphs and none of the 4714 invalid
      ones does; 39 ms for 1.27 million tokens.
    - `regions.py`: the loop exit now copies the body's definitions as
      the Lean model does (same behaviour).
    - Not covered: groups, the iteration register, external inputs, the
      converse, and a proof that the Lean model is `regions.graph`.
39. **Show that reordering non-dependent instructions gives an isomorphic
    meta-graph with canonical node labels, and that strongly connected
    component reductions keep isomorphism or equivalence.** (2026-12-12)
    - Proved: swapping adjacent independent instructions, repeatedly,
      gives an isomorphic graph (`reorder_giso`) with the same multiset
      of canonical labels (`reorder_keys_multiset`).
    → `MetaGraph/Reorder.lean`.
    - Proved: isomorphisms carry components onto components and induce an
      isomorphism of condensations; the condensation is acyclic;
      bisimulations match paths; a functional bisimulation maps each
      component into one component.
    → `MetaGraph/SCC.lean`.
    - Axioms: propext, Quot.sound, Classical.choice.
    - `bench/test_reorder.py`: 40,976 swaps and 400 random topological
      orders all isomorphic; 399 of 399 dependent swaps told apart.
    - Not proved: every topological order is a run of swaps; loops and
      groups; any use of components in the kernels. → #68.
40. **Go-public checklist: licence, history wording, region IR wording,
    CI for the Lean proofs, how to get piac.** (2026-12-12)
    - Added `.github/workflows/lean.yml` (`lake build`, a grep for
      `sorry`, and `scripts/Axioms.lean`, which checks the axioms of all
      1416 declarations of the library).
    - README: how to build `piac` and rerun the Pia proofs; a licence
      section; goal count corrected to 1451.
    - Report only, no change: wording in history and whether it needs
      rewriting is the owner's decision.
41. **Go-public decisions.** (2026-12-12)
    - Owner's answers: keep the Git history as it is; leave the issue
      edit history; keep commit metadata; no licence headers or
      copyright line.
    - Added `license = "Apache-2.0"` to `lakefile.toml`.
42. **Continue with #68: reordering in loops and groups.** (2026-12-13)
    - A translation with named nodes (instruction, region entry and exit,
      carry and latch per loop and location), loops and groups; graphs
      are multisets of named nodes.
    - Proved: two independent instructions commute in any stack of open
      regions (`instrStep_comm`); swapping adjacent independent
      instructions at any depth or among group members leaves the named
      graph equal (`reorder_graphN`). Axioms: the standard three.
    → `MetaGraph/ReorderRegions.lean`.
    - `bench/test_reorder.py`: 39,985 swaps inside loops, 1279 shuffled
      groups, 2756 moves of an instruction across a loop and 6 swaps of
      two loops, all isomorphic.
    - Second step, proved: an instruction moves across a whole block of
      loops and groups whose instructions are independent of it
      (`runN_move`, with `instrStep_comm2` across stacks and
      `closeStep_comm`); `Reorder` now includes it.
    - Not proved: swapping two whole regions with each other; the named
      translation against the numbered one; every topological order is a
      run of swaps. → #68.

43. **A LaTeX paper that builds to a PDF for arXiv or a journal; the
    reviewers of the original implementation may become co-authors once
    they consent; the repository owner is first author.** (2026-12-13)
    - `paper/main.tex`, `paper/refs.bib`, `paper/Makefile`: a first full
      draft, 14 pages, built with pdflatex and bibtex with no warnings.
      Sections: the meta-graph; isomorphism is bisimulation with a
      bijection; colour refinement; the compiler case; regions and program
      transformations; kernels; evaluation; related work; limitations.
    - Every Lean name cited was checked to exist in `MetaGraph/`. Numbers
      are those of the docs; nothing was measured again.
    - Authors: the first author only. No co-author is named until they
      agree; the place for them is a comment in the author block.
    - Bibliography entries are marked confirmed, secondary or unchecked.
    - Open before submission (authors, venue, hardware for timings,
      baselines, reference checks, artifact archive) → #73.

44. **Is the meta-graph a hypergraph; would a meta-graph built on
    hypergraphs help; a class oracle; a second paper; then: do the
    reference check on guarded bisimulation and treewidth.** (2026-12-13)
    - Reasoned only, recorded in #75 and #76; the paper is unchanged.
    - Reference check → `docs/related-work.md`, new section. The
      construction with partial bijections on hyperedges is guarded
      bisimulation (Grädel, Otto); its counting refinement and the width
      hierarchy are published (Böker; Scheidt and Schweikardt); treewidth
      k has Weisfeiler–Leman dimension at most k (Kiefer and Neuen).
    - Not found: machine-checked versions, or the isomorphism complexity
      of acyclic hypergraph classes.
    - Consequence: a second paper would be a formalisation and verified
      kernels paper, not a new equivalence.

45. **Proceed with the suggested search: are operand symmetries as
    permutation groups already published?** (2026-12-13)
    - Yes. On terms: congruence closure modulo permutation equations (Kim
      and Lynch, 2021). In tensor algebra: slot symmetry groups and the
      Butler–Portugal canonical form (xPerm). In circuits: NPN matching.
      → `docs/related-work.md`, new section.
    - Not found: the same in a compiler IR comparison, or machine-checked.
    - Consequence: the idea is an extension of `Shape` for the first
      line of work, not the basis of a second paper. → #75.

46. **Continue with the oracle idea and its cost on the hypergraph
    meta-graph. Conjecture from the owner: abstracting E over hypergraphs
    cuts down the NP-hardness and gives a quasi-polynomial approach to
    approximating or solving isomorphism for certain classes.**
    (2026-12-13)
    - → `docs/oracle-cost.md`. Reasoned and cited; nothing proved.
    - Cost: with a width-r witness on G, at most `m · n^r · r!` meta-nodes
      (`n^(2r) · r!` without one), so `n^O(r)`; quasi-polynomial exactly
      when r is polylogarithmic.
    - Corrections: isomorphism is not known NP-hard (the approximate
      problem is); quasi-polynomial time is already known for all graphs
      (Babai) and `n^polylog(k)` for treewidth k (Wiebking), by group
      theory.
    - Limit: refinement alone cannot be quasi-polynomial for all graphs
      (Cai, Fürer and Immerman).
    - Open: the gluing theorem, a machine-checked cost statement, witness
      checkers. → #75, #76.

47. **Make the paper a self-contained PDF: render the mathematics that is
    in Lean in LaTeX, so that reviewers need neither Lean nor access to
    the repository.** (2026-12-14)
    - → `paper/main.tex`, sections 2 to 6 rewritten; 14 pages became 28.
    - Every definition is now given in ordinary notation (assemblable,
      pinned, hanging, layered, colour counts, port graphs, mixed graphs,
      canonical forms, local canonicalisers, shapes, the translation,
      valid allocations, independence, the named model), every result is
      stated in full and followed by a proof or a proof sketch written
      from the Lean proof, and a `Lean:` line names the declarations.
    - New in the text, already proved in Lean: the assembly theorems as
      statements of their own, the bound on automorphisms, out-trees and
      forests, saturation and pruning, the general pattern for shapes,
      individualisation for mixed graphs, strongly connected components.
    - Checked: every Lean name cited exists in `MetaGraph/` or Mathlib;
      the PDF builds with no warnings.
    - Not checked by any tool: that each statement in the paper says what
      the Lean statement says. The paper says so.
    - The artifact link in the paper does not resolve while the repository
      is private; marked as an open note in the PDF. → #73.

48. **Add Sagar Kulkarni as a co-author, with the d-Matrix email
    addresses of both authors.** (2026-12-17)
    - → `paper/main.tex` author block; `paper/README.md`.
    - The affiliation "d-Matrix" is taken from the addresses; the owner
      has not stated it in words.

49. **The repository is public.** (2026-12-17)
    - The owner, with approval, changed the repository's visibility to
      public, and accepted the history as it stands.
    - → `paper/main.tex`: removed the note that the artifact link does
      not resolve. Pinning and archiving a commit stays open. → #73.

50. **Pin a commit and tag a release for the paper.** (2026-12-17)
    - → `paper/main.tex` names the release `paper-v0.1`; the tag is put
      on the merge commit that contains this entry, with the PDF built
      from it attached to the release.
    - Not done: an archive with a DOI (Zenodo), which needs the owner's
      account. → #73.

51. **Archive the release on Zenodo and cite the DOI.** (2026-12-17)
    - → `.zenodo.json` and `CITATION.cff`: title, the two authors,
      licence, for Zenodo's GitHub integration to read at release time.
    - Waiting on the owner: Zenodo's integration is switched on from the
      owner's Zenodo account, and it archives only releases published
      after that. The DOI goes into the paper once it exists. → #73.

52. **Cite the DOI of the archived release.** (2026-12-18)
    - The owner published the release `paper-v0.1` on commit `eb0f760`,
      with the PDF attached, and Zenodo archived it:
      DOI `10.5281/zenodo.25362982`, as given by the owner.
    - → `paper/main.tex` (artifact paragraph), `CITATION.cff`, README
      badge.
    - Checked against Zenodo's record: the DOI resolves, is the DOI of
      this version (`paper-v0.1`, Apache-2.0, both authors, linked to the
      GitHub tag), and the DOI for all versions is
      `10.5281/zenodo.25362981`.

53. **Prepare the arXiv submission package.** (2026-12-18)
    - → `paper/Makefile`: `arxiv.tar.gz` (`main.tex`, `main.bbl`) is
      unpacked and compiled alone with pdflatex, as arXiv does, and the
      target lists the open notes. `paper/arxiv-metadata.md`: the text
      for arXiv's form. `\pdfoutput=1` at the top of `main.tex`.
    - Checked: the bundle builds on its own to the same 28 pages with no
      undefined reference; the plain-text abstract is 1,842 characters.
    - Not ready to submit: four notes are open in the text (date,
      machine and runs behind the timings, further acknowledgements,
      wording of the statement on AI assistance), and 17 references are
      unchecked. → #73.

54. **State the machine behind the timings.** (2026-12-18)
    - The machine of the earlier runs was never recorded and cannot be
      recovered, so every timing in the paper was measured again on one
      machine and the paper states it: a KVM virtual machine, 4 virtual
      cores of an Intel Xeon at 2.10 GHz (model not exposed), 15 GiB,
      Ubuntu 24.04, Linux 6.18; `piac` 0.1.0+1306, Python 3.13.18,
      NumPy 2.5.3; `libbisim.so` rebuilt with that `piac` first.
    - Each number is the median of five runs of `bench/test_rank.py`,
      `test_ports.py`, `test_certify.py`, `bert_regions.py` and
      `test_alloc_loops.py`; the slowest run was at most 1.5 times the
      fastest. `test_certify.py` now prints the kernel check alone.
    - Changed in the paper (old, new): sinks-first order and one pass
      about 70 ms each, 108 and 125 ms; fixpoint about 200, 277 ms;
      port traversal 173 and 252, 112 and 170 ms; certificate check 3.5,
      5.6 ms; BERT-base 12, 16 ms; BERT-large 28, 32 ms (also in the
      abstract and README); 96 layers of 64 heads 0.43, 0.49 s; validity
      kernel 39, 26 ms. Counts and outcomes are unchanged.
    - Timings in `docs/` are left as the record of the earlier runs.

55. **The date is the day the paper is published out of draft.**
    (2026-12-18)
    - → `paper/main.tex`: the date line is the draft notice while
      `\drafttrue`, and the day of the build with `\draftfalse`.
      `paper/README.md` says to fix the date in words once published.

56. **Acknowledge the reviewers of the draft.** (2026-12-18)
    - → `paper/main.tex`: the acknowledgements thank Sree Ganesan, Jeremy
      Roberson and Mehrnoosh Heidarpour, all at d-Matrix, for their
      reviews of the draft, as the owner asked. `paper/README.md`.
    - One note is left open in the paper: the wording of the statement
      on AI assistance. → #73.

57. **The statement on AI assistance stands; name the harness and the
    models.** (2026-12-18)
    - The owner confirmed the wording. → `paper/main.tex` now names the
      harness and the two models, taken from the `Co-Authored-By`
      trailers of the commits (56 and 33 commits).
    - No open note is left in the paper's text. Still open before
      submission: unchecked references and baselines. → #73.

58. **Complete the reference checks.** (2026-12-18)
    - The 17 entries entered from memory and the 5 known through later
      papers were checked against Crossref records (authors, title,
      venue, volume, pages, year); every DOI now in `refs.bib` resolves.
      The four with no DOI (Milner; Aho, Hopcroft and Ullman; Aczel;
      Weisfeiler and Leman) were checked against the reference list of a
      paper that cites them, named in `refs.bib`.
    - Corrections: Mazurkiewicz starts on page 278, not 279; for
      Weisfeiler and Leman 9 is the issue, not the volume; the RVSDG
      paper is cited in its journal version (ACM TECS 19(6), 2020).
      Added: 22 DOIs and the pages of 8 entries.
    - Not done: the five in the group "not read" (Stepp, Tate and Lerner;
      Blom and Orzan; Zemlyachenko, Korneenko and Tyshkevich; Alpern,
      Wegman and Zadeck; Downey, Sethi and Tarjan) could not be read from
      here, as the publishers' sites refuse the fetch. Each is cited for
      one standard attribution only. → #73.


59. **Read Alpern, Wegman and Zadeck (POPL 1988), from a copy the owner
    supplied.** (2026-12-18)
    - Read in full. Their congruence on the value graph of one SSA
      program (same label, congruent corresponding operands, maximal
      fixed point, by Hopcroft's refinement in `O(E log E)`) is
      bisimilarity of a port graph with itself. They also handle a
      commutative operator by counting operands per block, and label the
      loop-entry φ by nesting depth.
    - → `paper/main.tex`, related work: the one-line attribution is
      replaced by what the paper does and how ours differs (two programs,
      a bijection, proofs). `docs/related-work.md` row rewritten; it had
      said "almost linear time", which is the bound of Reif and Lewis
      that they compare against, not theirs.
    - `refs.bib`: moved out of "not read". Four remain there. → #73.

60. **Read Downey, Sethi and Tarjan (JACM 1980), from a copy the owner
    supplied.** (2026-12-18)
    - Read in full. Congruence closure is the least relation where
      Alpern, Wegman and Zadeck take the greatest. On an acyclic graph
      with the identity as the starting relation it finds the common
      subexpressions in `O(m)`, from the sinks up. §4.1 treats unordered
      successors by sorting on class numbers, allows a mix of ordered and
      unordered nodes, and notes the link to rooted tree isomorphism.
    - Consequence: linear-time detection of equal subexpressions within
      one acyclic graph, with commutative and mixed operands, is prior
      work. → `paper/main.tex`, related work, now says so and states what
      is ours (two graphs, the bijection, ties between equal commutative
      operands, proofs). `docs/related-work.md` row rewritten.
    - `refs.bib`: moved out of "not read". Three remain there (Stepp,
      Tate and Lerner; Blom and Orzan; Zemlyachenko et al.). → #73.
61. **The owner has no access to the remaining three references and
    accepts them as cited; the reference checks are complete, so the
    paper is versioned as `paper-v0.2`.**
    - Stepp, Tate and Lerner (CAV 2011), Blom and Orzan (STTT 2005) and
      Zemlyachenko, Korneenko and Tyshkevich (1985) stay in the "not
      read" group of `paper/refs.bib`: records checked, text not read,
      cited only for the attribution later papers give them. The header
      of `refs.bib` and `paper/README.md` record the acceptance.
    - The artifact paragraph of `paper/main.tex` now names the release
      `paper-v0.2` and cites the DOI that resolves to the latest archive
      (10.5281/zenodo.25362981), because the DOI of the new version
      exists only after the release is published. `CITATION.cff`,
      `README.md` and `paper/arxiv-metadata.md` follow.
    - Next: the owner publishes the release `paper-v0.2` on the merge
      commit; Zenodo then mints its DOI. → #73.
62. **The owner published the release `paper-v0.2`; checked it and
    recorded its DOI.**
    - GitHub: the release is published, not a draft; the tag points at
      `d4fb2f2`, the merge commit of #90; the attached PDF is 520,917
      bytes, the size of the build.
    - Zenodo: version `paper-v0.2`, DOI 10.5281/zenodo.25366723, both
      authors, Apache-2.0, linked to the tag. → `README.md` lists the
      DOI of each release. The paper keeps citing the DOI that resolves
      to the latest archive. → #73.
63. **A workflow that builds the paper and publishes its releases.**
    - This session cannot push tags or create releases, so the owner
      published `paper-v0.1` and `paper-v0.2` by hand. →
      `.github/workflows/paper.yml`.
    - On a pull request that touches the paper: checks that the release
      named in `CITATION.cff` is the one named in `paper/main.tex`,
      builds the PDF and the arXiv bundle, and keeps both as a build
      artifact. This is the PDF job that #73 listed as optional.
    - On a push to main: the same, then, if no tag of that name exists,
      creates the release on the pushed commit with the PDF attached.
      The current name, `paper-v0.2`, exists, so merging this changes
      nothing.
    - Not yet observed: a release made this way being archived by
      Zenodo. The first bump will show it. → #73.
64. **The paper goes out of draft as `paper-v0.3`; the archive's creator
    is the first author alone.**
    - `paper/main.tex`: `\draftfalse`; the date is written out, 18
      December 2026; the artifact paragraph names `paper-v0.3` and says
      "this paper" where it said "this draft". 29 pages, no warnings, no
      open notes.
    - The owner corrected an assumption of entry 51: Sagar Kulkarni is
      an author of the paper, not a creator of the archive. →
      `.zenodo.json` and the `authors` of `CITATION.cff` name the first
      author only; `preferred-citation` carries the paper's two authors.
      The archives of `paper-v0.1` and `paper-v0.2` were made with both
      names and can only be edited by the owner on Zenodo.
    - Merging this is the release: `.github/workflows/paper.yml` creates
      `paper-v0.3` on the merge commit, for the first time. → #73.
65. **Checked the first release made by the workflow.**
    - GitHub: `paper-v0.3` was published by the workflow on `20e6628`,
      the merge commit of #93, with `meta-graph-paper-v0.3.pdf` attached.
    - Zenodo archived it: DOI 10.5281/zenodo.25367610, version
      `paper-v0.3`, Apache-2.0, the first author as its only creator.
      So a release made by the workflow is archived like one made by
      hand. → `README.md` lists the DOI. → #73.
66. **Venue choices from the owner, recorded.**
    - arXiv first, with cs.LO primary and cross-lists to cs.DM and
      cs.DS; cs.PL optional. → `paper/arxiv-metadata.md` (it suggested
      cs.LO with cs.PL only).
    - Journal of first choice: Logical Methods in Computer Science;
      fallback: Annals of Formalized Mathematics. What each requires is
      in the venue item of #73. The requirements are as relayed from the
      owner's venue notes; they were not checked against the journals'
      pages in this session.
    - Nothing has been submitted or posted. → #73.
