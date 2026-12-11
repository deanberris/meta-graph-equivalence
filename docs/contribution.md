# What this project contributes, and what it does not

This page states what is new here, against the literature as we found it on
2026-12-11 (reference check: [related-work.md](related-work.md)). Each claim is labelled as **proved** (in Lean, in this
repository), **measured** (in `bench/`), **cited** (from the literature) or
**not claimed**.

## In one paragraph

The project gives a **machine-checked account of when colour refinement
decides graph isomorphism**, in Lean 4 with Mathlib. It is built on one
principle. Isomorphism is counting bisimulation that is a bijection. Such a
bijection can be *assembled* from a counting bisimulation by a local,
linear-time check, with no search. From that principle the project proves
decision theorems for a hierarchy of classes:
- graphs that become discrete after `k` individualisations (`IR_k`);
- out-trees;
- graphs with trees hanging from a pinned core;
- undirected graphs with pendant trees;
- **undirected trees of any cardinality**, with one individualisation.

The statements allow arbitrary labels, and the assembly theorems allow
arbitrary node-compatibility relations `E`. The algorithms that implement
these theorems run on verified Pia kernels, and they agree with brute force
and with VF2++.

**What is not new:** that these classes are decidable in polynomial time.
That is classical, and the project's own measurements are consistent with
it.

## New, as far as we could find

### 1. The completeness direction, machine-checked in Lean (proved)

Colour refinement has two directions:
- **Soundness, or invariance:** isomorphic graphs get the same colours.
- **Completeness, or identification:** on a class `X`, the same colours
  imply isomorphism.

Existing Lean work on Weisfeiler–Leman proves the first direction. The
DeepMind *formal-papers* library proves `wlColor_iso` and
`wlColorMultiset_iso`, together with results on GNN expressivity. The
*atlas-lean* project defines WL identification and dimension, but lists
the identification results as "wanted", that is, not proved. We found no
Lean proof of completeness for any class.

This repository proves completeness for the following classes, with only
the axioms `propext`, `Quot.sound` and `Classical.choice`:

| theorem | class | file |
| --- | --- | --- |
| `iso_iff_bisim_bijectiveRel` | isomorphism = bisimulation + bijection (any `E`) | `IsoBisim.lean` |
| `iso_iff_exists_tuple` | `IR_k`: discrete after `k` individualisations | `IRDepth.lean` |
| `IsOutTree.hangingAfter` | out-trees, including infinite ones, with `k = 1` | `Hanging.lean` |
| `iso_iff_exists_assemblable` | pinned core with hanging out-trees | `Hanging.lean` |
| `iso_iff_exists_layered` | undirected pendant trees on a pinned core | `Layered.lean` |
| **`tree_iso_iff`** | **undirected trees of any cardinality, one individualisation** | `Rooted.lean` |
| **`identified_of_layeredAfter`** | **colour counts alone identify finite undirected graphs layered after no individualisation** | `Amenable.lean` |

The closest formal work is in Isabelle/HOL. Banković, Drecun and Marić
verify McKay and Piperno's canonical-labelling *scheme*: a search tree with
certificates of (non-)isomorphism. That result is general, but it describes
a search procedure. It does not say for which classes refinement alone, or
refinement with a bounded number of individualisations, decides
isomorphism. A recent paper (arXiv 2611.18391) shows that colour refinement
distinguishes connected rooted outerplanar graphs. We could not confirm
whether that paper includes a formal proof.

`tree_iso_iff` is a classical fact, due to Edmonds and to Immerman and
Lander, restated in a form that applies to any `H` and to trees of any
cardinality:

> For a labelled undirected tree `T` and any node `c`, `T ≅ H` iff for some
> node `b` of `H`, counting bisimilarity with `c` individualised against `b`
> and each node's distance from `c` (resp. `b`) added to its label passes
> the local layered-assembly check.

Its proof uses Mathlib's `SimpleGraph.IsTree`. Path uniqueness gives each
node a unique parent in the breadth-first layering. Adjacent nodes cannot
lie at the same distance, because the shortest path to one would extend to
a second path to the other.

`identified_of_layeredAfter` is the formal bridge to amenability (#30).
Take a finite undirected `G` that is layered after the empty tuple, and any
finite undirected `H`. Then `G ≅ H` iff every node has as many
counting-bisimilar partners across as its colour class has members on its
own side, on both sides. That is exactly what equal colour counts in the
stable refinement of `G ⊎ H` say. So on undirected graphs the local check
on `H`'s side is implied by the counts, and these graphs are amenable in the
sense of Arvind, Köbler, Rattan and Verbitsky. The proof:
- carries pinned nodes across by counting;
- shows that layers are invariant, by transferring walks along the
  successor matchings and reversing them by symmetry;
- pulls the parent, reach and edge conditions back to `G`.

It also proves that counting bisimilarity has a converse and composes
(`CountingBisimilar.symm` and `.trans`, which need only `Quot.sound`). The
exhaustive check of all graphs on ≤ 7 nodes (below) agrees with the
theorem.

### 2. A local assembly principle that also covers infinite graphs (proved)

`iso_of_assemblable` (`Hanging.lean`) and `iso_of_layeredAssemblable`
(`Layered.lean`) hold for any counting bisimulation `R` between digraphs of
any cardinality. Suppose `R` is bi-unique on a core, and that outside the
core every node has a unique parent in the layer below and is reached from
the core. Then an isomorphism exists. It is built along `R`'s local
successor bijections.

These statements are not about finite colour counts. Finite colour-count
arguments, such as amenability, do not apply to infinite graphs. For rooted
trees the statement is folklore in modal logic: graded-bisimilar unravelled
trees are isomorphic. The general form, with pinned cores, layers and edges
back to the parent, is one we have not found stated.

For directed graphs the local check adds strict power over the refinement
it uses, because that refinement sees successors only. For example, take
pinned `p` and `q` with `p → x` and `q → y`, where `x` and `y` are sinks.
Its graded-bisimilar partner `p → x`, `q → x`, with `y` isolated, passes
every successor count but fails the unique-parent check. A formal version
of this example is not done yet.

### 3. Verified kernels, each tied to a theorem (proved and measured)

The kernels in `bench/pia/Bisim.pia` are proved by `piac --verify` to be
memory safe and free of overflow on every input. There are 1304 goals, none
failed. They cover refinement to the fixpoint, the hanging check, the
layered check (`layered_side`) and the result checker (`check_equitable`). Each Python procedure in `bench/ir.py`
names the Lean theorem it implements:

| procedure | theorem |
| --- | --- |
| `decide` | `iso_iff_exists_tuple` |
| `decide_hanging` | `iso_iff_exists_assemblable` |
| `decide_layered` | `iso_iff_exists_layered` |
| `decide_rooted` | `iso_iff_exists_rooted` and `tree_iso_iff` |

All of them agree with brute-force isomorphism on 600 to 1200 small graphs
each. At scale they agree with known truth or with VF2++: 1230 pairs at
n ≤ 1600 with 0 disagreements. `decide_rooted` decides random trees with
6400 nodes in about 10 ms, always with `k = 1`.

That the stable colouring of colour refinement *is* counting bisimilarity
is now proved (#18). It is `countingBisimilar_iff_crRel_of_card`, and it
covers the kernel's own stopping rule.

The refinement kernel compares 64-bit hashes, so it is not proved correct.
Its *results* are now checked instead (#8, `MetaGraph/KernelSpec.lean`):

- **No wrong merges, checked.** The Pia kernel `check_equitable` is proved
  to accept a certificate only when its postconditions hold, and
  `isCountingBisim_of_cert` shows those postconditions make "same colour" a
  counting bisimulation that respects the labels. The check is linear and
  takes 3.5 ms on 600,000 edge slots.
- **No wrong splits, proved for any hash of the right shape.**
  `countingBisimilar_le_of_rounds` and `hash_rounds_step`: rounds whose
  colour is a function of the old colour and a commutative sum of hashed
  successor colours never separate counting bisimilar nodes, whatever the
  collisions.
- **The Pia rounds have this shape, by a proved check (#33).** The Pia
  kernel `check_round` accepts a round only when every signature is the
  specified function of the node's block and the wrapping sum of the hashes
  of its successors' blocks, and the new blocks are a function of the
  signatures (witnessed by an untrusted sort, which the kernel checks).
  `no_wrong_splits` (`MetaGraph/RoundSpec.lean`) reads those postconditions
  as the hypotheses of `countingBisimilar_le_of_rounds`; `blocks_exact` adds
  the `check_equitable` certificate and concludes that the blocks are
  exactly counting bisimilarity. `ir.stable_certified` runs the same kernels
  as `stable_counting` round by round under these checks
  (`bench/test_rounds.py`).

The step from the Pia `ensures` clauses to the Lean structure
`EquitableCert` is a manual transcription, field for field.

### 4. The compiler setting: when the linear-time check is isomorphism (proved)

The question started in compilers: two instruction DAGs, equivalent under
`E` where instructions can be equivalent but not identical. On DAGs that
relaxation is checkable in time linear in the edges, because bisimilarity is
computable by rank (cited: Dovier, Piazza and Policriti). What it decides is
equal unfoldings: the same expressions up to `E`. Isomorphism also needs the
sharing to agree.

`iso_iff_roots_bisimilar` (`MetaGraph/Extensional.lean`, #35) says when the
two coincide. If both graphs are *extensional*, meaning CSE/GVN has run to a
fixpoint, and every node is reachable from the roots, then isomorphism under
the labels is exactly bisimilarity of the roots. Acyclicity and finiteness
are not needed for this.

The fact itself is classical. It is the uniqueness of the bisimulation
collapse, as in Aczel's strongly extensional graphs and minimal automata.
What is new here is the machine-checked statement for any label relation
`E`, tied to the iso = bisimulation + bijection theorem.

Two further results remove the remaining assumptions and give the linear
bound:

- **The GVN normal form** (#37): the quotient by bisimilarity is
  extensional and bisimilar to the graph. So two rooted programs have
  isomorphic normal forms iff their roots are bisimilar, with no assumption
  on the input (`gvn_iso_iff_root_bisimilar`).
- **One pass on DAGs** (#38, `MetaGraph/RankRefinement.lean`):
  - Colouring each node from its label and its successors' colours, sinks
    first, computes bisimilarity (successor sets) or counting bisimilarity
    (successor counts), with no fixpoint (`bisimilar_iff_setSig`,
    `countingBisimilar_iff_countSig`).
  - The proof splits the way a hashing implementation needs. *No wrong
    splits* holds for any function of the signature. *No wrong merges*
    needs no collisions, which the checker of #8 tests.
  - The Pia kernel `rank_colours` has a proved cost bound of `3n + m` loop
    iterations on any input.
  - The sinks-first order it needs comes from the Pia kernel
    `topo_sinks_first` (Kahn's algorithm, also within `3n + m` iterations).
    That order is not trusted, because `rank_colours` rejects any order in
    which a successor comes later.
  - On a random DAG with 10⁶ nodes and 3.2·10⁶ edges, the order takes about
    70 ms (numpy took 1.3 s) and the pass about 70 ms. Together that is
    against about 200 ms for the fixpoint, with the same partition
    (`bench/test_rank.py`). Timings vary by about a factor of 2 between
    runs.

- **Ordered operands** (#39, `MetaGraph/Ports.lean`):
  - Instruction operands are positional. With each edge labelled by its
    operand position, a rooted graph is deterministic. Isomorphism needs
    neither search nor CSE: it is one parallel traversal from the roots.
  - The pairs reached must agree on labels and present ports
    (`portBisimilar_iff`) and form a bijection (`portIso_iff`). At most one
    isomorphism fixes the root (`portIso_unique`). The bijection check is
    what separates a shared subexpression from a duplicated one.
  - The Pia kernel `port_iso` does the traversal within a proved `3n + m`
    iterations. Its answer is certified by `check_port_iso`
    (`portIso_of_cert`).
  - On 1500 small pairs it agrees with brute force. 18 of those pairs are
    bisimilar but not isomorphic.
  - On a DAG with 10⁶ nodes and 2.7·10⁶ edges it takes 173 ms, or 252 ms
    with the certificate.

Still open:

- **Mixed operands** (#42, `MetaGraph/Mixed.lean`):
  - Compilers sort the operands of commutative instructions by value
    number. `mixedIso_iff_canon` proves this exact. Sorting by any key that
    isomorphisms preserve reduces mixed isomorphism to the ordered case of
    #39, provided no two distinct operands of a commutative node tie.
    Soundness needs no condition (`MixedIso.ofCanon`).
  - Keys are invariant when they agree on counting bisimilar nodes
    (`key_invariant_of_countingBisimilar`), as the one-pass colouring of #38
    does. After value numbering there are no ties
    (`noTies_of_extensional`).
  - The Pia kernel `canon_operands` sorts within a proved `n + 67m`
    iterations and reports ties.
  - On 2000 small pairs, every decided one agrees with brute force, and 70
    tie. A value-numbered DAG with 8·10⁵ nodes is decided in 0.57 s,
    including keys, canonical form, traversal and certificate.
- **Ties** (#45, `MetaGraph/MixedTies.lean`):
  - Order-aware keys: a mixed signature hashes ordered operands in order
    and commutative ones as a multiset.
    `key_invariant_of_mixedWellDefined` proves any such signature invariant
    on a DAG, so it can be the sort key. The Pia kernel
    `rank_colours_mixed` computes it within a proved `3n + m` iterations.
  - Individualisation: `mixedIso_iff_mark` proves that marking one node b
    of H and trying each node a of G decides isomorphism exactly.
    `ir.mixed_iso` marks a tied operand and recurses, within a limit on
    marks and passes.
  - Measured on the same 2000 pairs: order-aware keys cut the ties from 70
    to 29, and one mark resolves each of the 29 (40 candidates tried in
    all). Every pair is now decided and agrees with brute force.
- **Cutting down the search** (#47, `MetaGraph/MixedSearch.lean`):
  - Keys that also look at a node's users are invariant
    (`key_invariant_of_downWellDefined`), and invariant keys can join the
    labels (`MixedIso.relabel`), so passes up and down can alternate. On a
    tie, `ir.mixed_iso` runs one round of this before it marks anything.
  - Candidates in one automorphism orbit succeed or fail together
    (`mark_of_automorphism`). When equal keys mean one orbit, any candidate
    decides and the search never backtracks
    (`mixedIso_iff_mark_of_orbit`); the cost is one pass per mark.
  - Measured on the 2000 small pairs: pairs needing a mark fall from 29 to
    12. On 300 DAGs of 20 to 160 nodes with a third of the values
    duplicated, pairs needing a mark fall from 153 to 44, candidates tried
    from 857 to 58, and isomorphic pairs that backtracked from 117 to 1.
    Both settings give the same verdicts.
  - Not claimed: a polynomial bound on the search. No class of graphs is
    proved to have the orbit property; see #49. On a raw 10⁶-node DAG,
    with many identical leaves, the search still stops at its pass limit;
    value numbering first removes every tie (`noTies_of_extensional`).

Still open:

- #56: the same round certificates for the other signature kernels, and a
  direct spec of the one-call kernel `stable_counting` (#33 settles the
  round-by-round run of counting refinement by checking).

## Not new, and not claimed

- **Polynomial time.** Trees are decidable in linear time (Aho, Hopcroft
  and Ullman). Colour refinement identifies exactly the *amenable* graphs,
  and these are recognisable in `O((n + m) log n)` (Arvind, Köbler, Rattan
  and Verbitsky). With `k` individualisations, refinement decides its class
  in `n^O(k)`. Our classes sit inside these known ones.
  - *Measured*, and now *proved* in general (`identified_of_layeredAfter`):
    every undirected graph on ≤ 7 nodes in the layered class with `k = 0`
    is amenable. We checked all 1252 graphs of the atlas
    against every other graph of the same order.
- **Speed.** Mature tools such as nauty, Traces and VF2++ are faster in
  general. Our kernels take milliseconds on our families, but we do not
  claim a speed record.
- **Beyond refinement.** CFI graphs leave every class here, as they leave
  every fixed `IR_k`. Refinement alone cannot reach all of P (see
  `iso-in-p.md`).

## What would strengthen the claim

- #56: with the round checks of #33 (done), #18 (done) and the result
  checker of #8 (done), counting refinement is checked end to end when run
  round by round. A direct spec of the one-call kernel, and generating the
  Lean certificate structures from the Pia contracts instead of reading
  them, would remove the remaining manual steps.
- The directed counterexample of section 2, formalised. It shows that
  `identified_of_layeredAfter` needs symmetry.
- Twin components (#28) and incremental refinement (#25).

## Sources

- V. Arvind, J. Köbler, G. Rattan, O. Verbitsky, *Graph Isomorphism, Color
  Refinement, and Compactness*, Computational Complexity 2017;
  [arXiv 1502.01255](https://arxiv.org/pdf/1502.01255),
  [ECCC TR15-032](https://eccc.weizmann.ac.il/report/2015/032/).
- M. Banković, I. Drecun, F. Marić, *A proof system for graph
  (non)-isomorphism verification*, LMCS 2023;
  [arXiv 2112.14303](https://arxiv.org/pdf/2112.14303).
- [*Color Refinement Distinguishes Connected Rooted Outerplanar
  Graphs*](https://arxiv.org/pdf/2611.18391), arXiv 2611.18391.
- Lean WL formalisations:
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  (`PaperLib/Combinatorics/SimpleGraph/WeisfeilerLehman.lean`) and
  [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)
  (`CSLibExt/Computability/WLIdentification.lean`).
- M. Otto, *Graded modal logic and counting bisimulation*,
  [arXiv 1910.00039](https://arxiv.org/pdf/1910.00039).
- [Colour refinement algorithm](https://en.wikipedia.org/wiki/Colour_refinement_algorithm),
  Wikipedia.
