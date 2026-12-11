# The general pattern behind the results

The work so far went from the general idea (a meta-graph with an
equivalence E as a parameter) down to special cases: sets of successors,
multisets, ordered operands, mixed operands. This note goes the other way.
It asks what the special cases share, and states that once.

## What repeats

Each case has a different notion of "what a node sees of its successors",
and the same theorems were proved for each:

| Case | A node sees | File |
|---|---|---|
| Bisimulation | label, **set** of successors | `RankRefinement.lean` (sets) |
| Counting bisimulation | label, **multiset** of successors | `RankRefinement.lean` (counts) |
| Ordered operands | label, **tuple** of successors | `Ports.lean` |
| Mixed operands | label, tuple or multiset by the label | `Mixed.lean`, `MixedTies.lean` |

## Proved once, for all cases (`MetaGraph/Shape.lean`)

A `Shape` packages the notion of observation: the type of observations,
how to rename successors, which successors occur, and when two observations
count as the same. A graph is a map from nodes to observations. The four
cases are instances (`setShape`, and `mixedShape` with `comm` always
false, always true, or by label).

Three theorems hold for every shape. All are proved in Lean.

1. **One pass gives an invariant** (`key_invariant_of_hom`). On a graph
   with no infinite forward path, a key computed from a node's observation,
   with successors replaced by their keys, is preserved by every
   homomorphism. A hash is such a key. The proof uses no axioms.
   - It is stronger than the per-case theorems in one respect: it holds for
     homomorphisms, which need not be bijections, not only for
     isomorphisms.
   - `key_invariant_mixed` recovers the theorem of #45 as an instance.
2. **Into a normal form there is at most one homomorphism**
   (`hom_unique`). If the target's keys are injective, as after value
   numbering, two homomorphisms from a well-founded graph agree. So
   matching against a normal form is a function problem and needs no
   search, whatever the shape. This is the general form of
   `portIso_unique` and of the uniqueness half of
   `iso_iff_root_bisimilar`.
3. **Value numbering is a quotient** (`exists_quotient`,
   `quotient_wellDef`). A key with no collisions makes the set of keys a
   graph of the same shape, with the key a homomorphism onto it, and that
   graph is its own normal form. This is the general form of `gvn` (#37).

## What this says about the original idea

- The equivalence function E of the meta-graph compares instructions. In a
  shape, the relation `sim` compares observations. The mixed case is
  already an example of the relaxation described for compilers:
  `add x y` and `add y x` are different observations that count as the
  same. Whether every E-aware bisimulation of `EAware.lean` is a shape is
  not proved; see #51.
- The linear-time result is a property of the pattern and does not depend
  on the particular E. It needs three things: observations that can be
  hashed consistently with `sim`, no infinite forward path, and a normal
  form on one side. Then theorem 1 gives the keys in one pass, and theorem
  2 says the match is forced.
- Search enters only where theorem 2's hypothesis fails: distinct nodes
  with equal keys (ties, #45 and #47).

## From the literature (cited, not proved here)

- Viewing transition systems as coalgebras of a functor, with bisimulation
  as the induced equivalence, is standard (Aczel and Mendler 1989; Rutten,
  "Universal coalgebra", 2000).
- Partition refinement generic in the functor exists (Dorsch, Milius,
  Schröder and Wißmann, "Efficient Coalgebraic Partition Refinement",
  CONCUR 2017; journal version "Efficient and Modular Coalgebraic
  Partition Refinement", LMCS 2020). See `related-work.md`.
- So the pattern itself is not new. What is here is a small, axiom-light
  Lean statement of the part the compiler setting uses, with `sim` as a
  parameter, and the instances tied to verified kernels.

## Since then

`MetaGraph/ShapeEquiv.lean` proves the converse (`behEq_iff_key`), the
isomorphism theorem for normal forms (`rooted_shapeIso_iff`) and the shape
with the parameter E (`eShape`). See [findings.md](findings.md). Still
open, in #53: individualisation for any shape, the link from `eShape` to
the E-aware bisimulation of `EAware.lean`, and one generic kernel.
