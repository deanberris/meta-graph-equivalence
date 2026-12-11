# Findings: equivalence, isomorphism, and where polynomial time stops

This note reports what following #51 and #49 established. Each claim is
marked **proved** (in Lean, `lake build` with no `sorry`), **verified**
(a Pia kernel proved memory safe with a cost bound), **measured**
(`bench/test_mixed.py`), or **cited**.

## 1. Equivalence: one pass decides it, for any E and any operand discipline

Setting. A *shape* says what a node observes of its successors and when
two observations count as the same (`MetaGraph/Shape.lean`). The shape
`eShape E comm` compares instruction labels by an arbitrary equivalence
`E`, and operand lists in order or as multisets according to the label.
This is the compiler setting: instructions that are equivalent but not
identical.

Two nodes are *behaviourally equivalent* when homomorphisms into a common
graph identify them. This is the shape-generic form of bisimilarity.

**Proved** (`MetaGraph/ShapeEquiv.lean`), for every regular shape, hence
for every `E` (`eShape_regular`) and for sets (`setShape_regular`):

- `behEq_iff_key`: on graphs with no infinite forward path, a key computed
  in one pass from the sinks, with no collisions, is equal on two nodes
  exactly when they are behaviourally equivalent.
  - `key_eq_of_behEq` (no wrong splits) holds for any hash.
  - `behEq_of_key_eq` (no wrong merges) needs no acyclicity.
- `key_invariant_round`: on graphs with cycles, each refinement round
  keeps keys invariant. It uses no axioms.
- `exists_quotient`: the keys form the value-numbered graph.

**Verified.** `rank_colours_mixed` computes the keys on a DAG within
`3n + m` loop iterations, and `refine_mixed_round` does one round on
any graph within `n + m`.

What this adds to the original meta-graph idea: the linear-time
equivalence check does not depend on the choice of `E` or on whether
operands are ordered. It depends on three things only: observations can be
hashed consistently with "same", the graph has no infinite forward path,
and hashes do not collide.

Limit: the hash-collision condition is an assumption of the theorems. The
kernels of this section are not proved to compute their signatures (#56).
For counting refinement the gap is closed by checking each round (#33,
`MetaGraph/RoundSpec.lean`): a run that the proved Pia checkers accept
returns exactly counting bisimilarity, collisions or not.

## 2. Isomorphism: equivalence plus a bijection that is often free

**Proved**, for every regular shape:

- `rooted_shapeIso_iff`: if keys are injective on both graphs
  (value-numbered) and every node is reachable from its root, a
  root-preserving isomorphism exists exactly when the two root keys are
  equal. So on normal forms, isomorphism *is* equivalence of the roots.
- `shapeIso_iff_range`: without roots, isomorphism is equality of the
  two sets of keys.
- `hom_unique`, `aut_trivial`: such graphs are rigid and the matching
  is unique.

When keys are not injective, distinct nodes tie and the matching between
them is not forced. For mixed graphs:

- `mixedIso_iff_mark` (**proved**): marking one node and trying each
  candidate is exact.
- `mixedIso_iff_mark_of_orbit`, `mixedIso_iff_mark_of_twins`
  (**proved**): if the tied candidates are related by symmetries, in
  particular if they are twins, one candidate decides and the search does
  not backtrack.
- `find_tie` and `twins` (**verified**, within `n + m` and
  `deg + indeg` iterations) implement the tie finder and the twin test.
  Each agrees with a Python reference on every tested input.

### Local canonicalisation: the case with no search at all

If each instruction is put in canonical form by looking only at the
instruction itself (a fixed traversal of its fields, as in `gt x y` to
`lt y x`), and E is "equal canonical forms", then:

- **Proved** (`MetaGraph/LocalCanon.lean`): isomorphism up to E is exactly
  port isomorphism of the canonicalised graphs (`nfIso_iff_portIso`), which
  is one traversal (`nfIso_iff_traversal`). Ties cannot occur, because
  every operand has a fixed position. The canonicaliser must not look at
  which nodes the operands are (`Canonicaliser.natural`); that is the whole
  condition.
- **Verified**: the kernel `canon_rank` canonicalises and computes the
  ordered keys in one pass, within `3n + 3m` loop iterations. It rejects a
  rule that does not permute each operand list.
- **Measured** (`bench/test_local.py`): 2000 small pairs agree with brute
  force; the kernel matches its Python reference bit for bit; at 10⁶
  nodes the fused pass takes about 0.17 s and the whole check, both graphs
  and the certified traversal included, about 0.75 s.

A local canonicaliser cannot order the operands of a commutative
instruction, since that depends on the operands. That case still needs
value numbers (section 2 above).

## 3. Does this partition the graphs with polynomial-time isomorphism?

Short answer: **no, not as a partition. It gives a ladder**, with a
linear-time test for the bottom rung.

| Rung | Condition | Cost | Status |
|---|---|---|---|
| 0 | no ties after one pass (includes all value-numbered graphs) | one pass, `O(n + m)` on DAGs | proved; the condition is itself checked in one pass |
| 1 | ties, but tied candidates are symmetric (orbit property) | one pass per mark, `O(n (n + m))` | proved given the property; the property is proved only for twins |
| d | at most d marks with free choice | `O(n^d (n + m))` | exactness proved; the bound follows by counting candidates |
| top | no bound on marks | exponential search | isomorphism of DAGs is as hard as graph isomorphism (cited) |

Why it is not a partition of the polynomial cases:

- The rungs are sufficient conditions. A graph can sit on a high rung of
  this method and still be easy by another method. The 12-cycle needs 8
  marks here; cycles are trivially easy.
- An exact description of the polynomial cases would settle the
  complexity of graph isomorphism, which is open (cited: quasipolynomial
  by Babai 2016).
- The number of marks is related to the Weisfeiler–Leman dimension, and
  no fixed dimension suffices for all graphs (cited: Cai, Fürer and
  Immerman 1992). `docs/iso-in-p.md` covers this side.

**Measured.**

| Family | Result |
|---|---|
| 2000 small random pairs | all agree with brute force; 27 tie after one pass; 10 need a mark once keys also look at users |
| 300 DAGs with a third of the values duplicated | keys over users: 44 need marks; 0 of 228 isomorphic pairs backtrack. Without: 153 need marks, 115 backtrack |
| twin pruning on the same 300 | 2 candidates skipped: twins are rare here |
| 1000 pairs that may have cycles | ties: 10 with counting keys, 8 with order-aware rounds |
| value-numbered DAG, 5.6·10⁵ nodes | decided in one pass, 0.33 s |
| cycles, Petersen, rook 4×4, Shrikhande (as commutative DAGs) | correct; isomorphic pairs need 7 to 13 marks and 15 to 43 candidates; rook vs Shrikhande refuted with 3 marks and 1296 candidates |

The rook and Shrikhande graphs have the same parameters and no key can
tell their nodes apart, so they show the search doing real work and still
ending.

## What is and is not claimed

- New here: a small machine-checked statement of the pattern with "same
  observation" as a parameter, covering any `E`; the reduction of
  isomorphism of normal forms to root equivalence for every regular
  shape; verified kernels with cost bounds.
- Not new: the coalgebraic view, hash-consing, value numbering and
  individualisation–refinement are all in the literature. The citations
  were checked on 2026-12-11; `related-work.md` gives the status of each
  and the published work closest to these claims.
- Not claimed: any new polynomial class for graph isomorphism, or a
  characterisation of the polynomial cases.

Open directions: #53.
