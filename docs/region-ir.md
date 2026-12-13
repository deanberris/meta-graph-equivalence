# A region IR and BERT over it

Issue #58. An exploration on a generic region-structured IR: a small
instruction set chosen to exercise the meta-graph approach, not tied to
any particular machine. Every number below is from this model.

## The IR

- Four instructions: `copy` (data movement), `compute`, `transform`,
  `loop`. No branches. Loops nest.
- A machine with as many registers and as much memory as a program asks
  for. Instructions name locations.
- Two compilers spell one instruction differently, one instruction for one:
  A sets an optional field of `compute`; B uses another instruction
  (`computex`) with the sources in the reverse order.
- A group of instructions at the same dependency level may be emitted in
  any order. Programs are race free.
- A comparison reports the first mismatch.

## From program to meta-graph

`bench/regions.py`, function `graph`. Locations disappear; what is left
is a rooted acyclic graph.

- A node per instruction. Its operands are the instructions that last
  wrote its sources, in source order. Operand 0 is the entry node of the
  region the instruction is in.
- A region (the program, a loop, a group) is an entry node and an exit
  node. The exit takes the region's sinks, the members no other member
  uses, as a multiset. Exit nodes are the only commutative nodes, and that
  is what makes group order irrelevant.
- A value carried round a loop is a `carry` node (entry, value before the
  loop) that the body reads, closed by a `latch` node (carry, value at the
  end of the body). No back edge is needed, so the graph stays acyclic.
- The iteration register is the loop's entry node.

There are two questions one can ask, and `regions.py` answers both:

- `equivalent`: do the programs compute the same thing up to sharing?
  The keys of the two exit nodes are equal. A value computed once and
  used twice equals the same value computed twice. This is what a
  hash-consed value graph decides.
- `compare`: do they match instruction for instruction? This is stricter,
  and returns the correspondence or the first mismatch.

The comparison (`compare`) uses what is already in the repository:

1. The spelling is a local canonicaliser, so the Pia kernel `canon_rank`
   rewrites it in one pass (`MetaGraph/LocalCanon.lean`).
2. Order-aware keys (`rank_colours_mixed`) are computed for both graphs.
3. If some key of one program has no partner in the other, the first such
   instruction in program order is reported.
4. Otherwise `mixed_iso` builds the node correspondence.

## What is proved, and what is not

Proved in Lean (axioms: `propext`, `Classical.choice`, `Quot.sound`):

- `exists_local_mismatch` (`MetaGraph/Mismatch.lean`): if a key of one
  graph is absent from the other, there is a node whose successors all
  have partners but whose own observation matches no node of the other
  graph. So the first mismatch is at an instruction, not below it. Holds
  for any shape.
- `key_invariant_of_portedDown` (`MetaGraph/PortedUsers.lean`): a key
  computed from a node's old key and the multiset of its uses, where a use
  by an ordered user includes the operand position, is preserved by every
  mixed isomorphism. This is new in this step; see "What BERT showed".
- The earlier results the pipeline rests on: `nfIso_iff_portIso`,
  `key_invariant_mixed`, `mixedIso_iff_mark`.

Proved in Pia: memory safety and cost bounds of the kernels, including the
new `rank_users_ported` (at most 2n + m loop iterations) and
`check_alloc` and `check_alloc_loops`. 1451 goals prove.

- `translate_rename` (`MetaGraph/Rename.lean`): for straight-line code,
  renaming locations by an injective map gives the same graph, node for
  node. This is the "locations disappear" step, for a model of the
  translation written in Lean.

- `translate_alloc`, `translate_two_allocs` (`MetaGraph/Alloc.lean`):
  register allocation with reuse. A program is written over values and an
  allocation sends values to locations, not necessarily one to one. The
  allocation is valid when every source read is the value its location
  holds at that point. A valid allocation leaves the graph unchanged, so
  two valid allocations of one program give equal graphs. The Pia kernel
  `check_alloc` decides validity in one pass (14 ms on 10⁶ instructions).
  `bench/test_alloc.py`: on 1000 programs, three allocators (a location
  per value, and two reuse orders that need about a third as many
  locations) give graphs equal node for node; an allocator that frees a
  location one read early is rejected in 928 cases, all with a different
  graph, and accepted in the 72 where the early free was harmless.

- `run_alloc`, `translateL_alloc`, `translateL_two_allocs`
  (`MetaGraph/AllocLoops.lean`): the same across loops, encoded as above.
  The Lean model is a flat list of instructions, loop-begin and loop-end
  markers, translated with a stack of open regions: operand 0 is the
  region's entry, a location the body writes and reads first is read
  through a `carry` node made at that read, each carry gets a `latch` at
  the loop end, and after the loop a location the body touched has the
  body's last value. An allocation is valid (`ValidL`) when
  1. every source read is the value its location holds at that point;
  2. a loop body that reads a value it has not written, and never writes
     it, does not write that value's location (the register of a
     loop-invariant value is not reused inside the loop);
  3. at the end of a loop body every carried value is in its location.

  A valid allocation leaves the graph unchanged, node for node, at any
  nesting depth. The Pia kernel `check_alloc_loops` decides the three
  conditions in one pass plus one look at each exposed read per enclosing
  loop (39 ms on 1.27 million tokens with 134,262 loops).
  `bench/test_alloc_loops.py`, on 1000 programs with 5510 loops:
  allocators that keep a live-in value's location to the end of the loop
  are accepted and give graphs equal node for node with about 40% of the
  locations; the same allocators without that rule are rejected 1693
  times out of 2000, each time with a different graph; of 8000 random
  merges of names, the 3286 valid ones all give an equal graph. Tested,
  not proved: that the kernel decides exactly `ValidL` (it agreed with a
  direct transcription of `ValidL` on all 13,000 allocations), and that
  the Lean model and `regions.graph` are the same translation (compared
  on outputs only). In the model the operands of an exit node are an
  arbitrary function of the nodes emitted so far and the region's entry,
  which is what `regions.py` computes.

- `reorder_giso`, `reorder_keys_multiset` (`MetaGraph/Reorder.lean`):
  instructions that do not depend on each other may be emitted in either
  order. Two instructions are independent when neither writes a location
  the other reads or writes. Swapping adjacent independent instructions,
  any number of times, gives an isomorphic graph, by an explicit
  permutation of node numbers; and when each node is labelled with the
  term it computes, both graphs have the same labels with the same
  multiplicities, so listing the nodes in canonical label order gives one
  sequence for both. Straight-line code, locations may be reused.
  `bench/test_reorder.py`: on 400 allocated programs, 40,976 such swaps
  and a random topological order of each dependency graph all compare as
  isomorphic; swapping one dependent pair is told apart in 399 of 399.
  Not proved: that every topological order is a run of adjacent swaps (the
  standard fact about traces).

- `reorder_graphN` (`MetaGraph/ReorderRegions.lean`): the same inside
  loops and groups. In a numbered graph a swap inside a loop body also
  moves the carry and latch nodes, so here a node is named after what
  produced it: the instruction, the region it opens or closes, or the
  carried location of a loop. A graph is a multiset of named nodes. Two
  kinds of reordering leave that multiset equal:
  1. swapping adjacent independent instructions, at any nesting depth or
     among the members of a group (`instrStep_comm`);
  2. moving an instruction across a whole block of loops and groups whose
     instructions are all independent of it (`runN_move`).

  A group is a region without carries. A region's exit node takes its
  operands from a function of the multiset of the region's nodes, so the
  order its members were emitted in cannot matter: this is the commutative
  exit node, built into the type. `bench/test_reorder.py`, on 300
  allocated programs with loops: 39,985 swaps of the first kind and 2756
  moves of the second all compare as isomorphic, and so do 1279 top-level
  groups (and more inside loops) against the same groups with members
  shuffled. Not proved (#68): swapping two whole regions with each other,
  such as two independent loops or two group members that are loops (6
  such swaps tested, all isomorphic; the group shuffles include some);
  and that the named translation and the numbered one of
  `AllocLoops.lean` give the same graph up to naming. They are separate
  definitions.

- Graphs with cycles (`MetaGraph/SCC.lean`). An isomorphism carries
  strongly connected components onto components, so isomorphic graphs
  have isomorphic condensations, and the condensation is acyclic: the
  acyclic methods apply to it first. A bisimulation matches paths, and a
  map that is a bisimulation sends each component into one component;
  components may merge. A bisimulation that is not a map need not keep
  components (a self-loop against an infinite path; remark, not
  formalised). No kernel uses this yet (#68).

Not proved:

- The translation in `regions.py` itself. It is plain Python, and the Lean
  model covers instructions and loops but not groups, the iteration register
  or external inputs, and only one direction: a valid allocation gives an
  equal graph. In the 4714 random merges that were not valid no graph was
  equal, but the converse is not proved. That two programs have isomorphic graphs
  exactly when they differ by renaming, respelling and group order is
  otherwise an argument from the construction, not a theorem.
- The mismatch report counts multiplicities; the theorem covers only a key
  that is absent.
- `ir.canon_py`, the numpy fallback for commutative nodes with more than
  64 operands.

These are tracked in #59.

## What BERT showed

`bench/bert_regions.py` lays BERT over the IR with liberties:
`compute matmul` is a built-in matrix product whose optional field means
"transpose the second operand" (so `Q Kᵀ` is one instruction, which B
respells); SIMD is whole-tensor elementwise `compute`; `transform` covers
softmax, layer norm and GELU; each dependency level of the attention block
is one group across the heads. Compiler A gives every value its own
register. Compiler B keeps weights in memory, reuses registers, respells
and reorders group members.

| Model | Instructions | A locations | B locations | Result |
| --- | --- | --- | --- | --- |
| BERT-base, layers written out | 1773 | 1664 registers | 49 registers + 508 memory | isomorphic, 12 ms |
| BERT-large, layers written out | 4497 | 4280 registers | 65 registers + 1300 memory | isomorphic, 28 ms |
| BERT-base, one loop over layers | 200 | 187 registers | 137 registers + 46 memory | isomorphic, 2 ms |
| 96 layers of 64 heads | 64,041 | | | isomorphic, 0.43 s |

Every case took one key pass and no search. The times include translating
both programs in Python, which is most of the 0.43 s. Every returned
correspondence was checked directly against the two graphs.

Mismatch reports:

- Head 1 of layer 7 reading head 0's K in B is reported at exactly that
  instruction of B (line 1112).
- Twelve layers against eleven is reported where the eleventh layer ends.

**A gap found and closed.** When weights of the same kind are made
indistinguishable, the heads of a layer have equal keys, and only the
position at which each feeds `concat` tells them apart. The pass over
users of #47 counts users without positions, so all the heads stayed tied
and the search gave up. The new pass `rank_users_ported` includes the
operand position at ordered users, and with it these cases also take one
key pass and no search.

## Published relatives

Comparing two compilers' output through a shared, normalised value graph
is established in translation validation (Tristan, Govereau and Morrisett,
PLDI 2011), regions with loop variables are those of the RVSDG, and
published tools check ML compute graphs for semantic equivalence at scale.
This experiment is a structural check only. See
[related-work.md](related-work.md).

## Limits seen

- Two identical instructions with the same sources in one region are
  interchangeable. Each such pair costs the search a mark and a key pass,
  and past its limit the comparison answers "tie" (never a wrong answer).
  A random program of 2000 instructions did this under one seed.
- `equivalent` holds for all 600 copies in the test below, and for 233
  programs in which one value is recomputed, which `compare` rejects.
- `bench/test_regions.py` checks 600 small random programs against a
  reference search that uses no Pia kernel: all 600 respelled, renamed and
  reordered copies are isomorphic; of 597 single-instruction changes, the
  31 that leave the program equivalent and the 566 that do not are all
  classified as the reference does.
- Loop counts start at 1. One instruction for several is not modelled.
