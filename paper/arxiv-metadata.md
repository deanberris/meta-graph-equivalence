# arXiv submission form

What to enter on arXiv's submission form, next to the upload of
`arxiv.tar.gz` (`make arxiv.tar.gz`). The fields marked *suggested* are
the authors' to decide.

**Title**

Graph Isomorphism as Bisimulation with a Bijection: A Machine-Checked Meta-Graph Approach to the Equivalence of Compiler Instruction Graphs

**Authors**

Dean Michael Berris (d-Matrix), Sagar Kulkarni (d-Matrix)

**Abstract** (plain text; arXiv's limit is 1,920 characters)

We study when two directed graphs are isomorphic up to a node compatibility relation E that is a parameter of the problem, as when two compilers emit instructions that are equivalent but not identical. The meta-graph of G and H under E has the compatible pairs of nodes as its nodes and the paired edges as its edges. Bisimulations under E are exactly its closed sets, and we prove that an isomorphism under E is exactly a bisimulation under E that is a bijection, for every E; the bijection cannot be dropped. From this one statement we derive, and check in Lean 4 with Mathlib, (i) completeness theorems for colour refinement: graphs that are discrete after k individualisations, trees hanging from a pinned core, undirected trees of any cardinality, and an instance of amenability; (ii) the compiler case: after value numbering, rooted isomorphism is bisimilarity of the roots, on acyclic graphs one pass from the sinks decides it, and with ordered, commutative or mixed operands it is one traversal; and (iii) invariance of the graph of a region-structured program under renaming of locations, valid register allocation with reuse across loops, and reordering of independent instructions. The algorithms run on kernels that are proved memory safe, overflow free and linear in cost, and whose answers are checked at run time by proved checkers that the Lean development connects to the theorems. On a generic region IR, two encodings of BERT-large (4,497 instructions) that differ in register allocation, instruction spelling and group order are matched instruction for instruction in 32 ms. Polynomial-time decidability of these classes is classical and is not claimed; what is new is the machine-checked completeness direction, a local assembly principle that also covers infinite graphs, and kernels tied to the theorems they implement.

**Comments** (*suggested*)

29 pages. Lean 4 proofs, kernels and measurements: https://doi.org/10.5281/zenodo.25362981

**Categories** (*suggested*)

Primary cs.LO (Logic in Computer Science); cross-list cs.DM (Discrete
Mathematics) and cs.DS (Data Structures and Algorithms). cs.PL
(Programming Languages) is an optional further cross-list, for the
compiler case. The journal of first choice (see #73) requires cs.LO
among the categories.

**Licence** (*suggested*)

CC BY 4.0. This is the licence of the paper on arXiv; the code stays under Apache-2.0.

**First submission**

arXiv may ask a first-time submitter to a category for an endorsement
from an established author in it. A posted version can be replaced by a
new version but not withdrawn from the record.
