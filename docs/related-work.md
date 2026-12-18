# Related published work: a reference check

Checked on 2026-12-11 by web search; the section on hypergraphs was added
on 2026-12-13. Open directions: #62, #75, #76.

How to read the status column:

- **confirmed**: authors, title, venue and the claim we rely on were found
  in a publisher, arXiv or repository record.
- **secondary**: the claim was found only in later papers or an
  encyclopedia that cite the source.
- **details unread**: the record was found, but the full text could not be
  opened from this session, so anything beyond the abstract is not checked.
- **not checked**: still cited from memory.

Nothing here is proved in this repository.

## Corrections made to earlier notes

- The journal version of the generic partition refinement paper has a
  different title and author order from the conference paper:
  "Efficient and Modular Coalgebraic Partition Refinement" (Wißmann,
  Dorsch, Milius, Schröder, LMCS 16(1), 2020). `generalities.md` now gives
  both.
- Neuen and Schweitzer's lower bound is an arXiv preprint of 2017 and a
  STOC paper of 2018. `iso-in-p.md` said only 2017.
- The `O((m + n) log n)` bound for colour refinement is credited to Cardon
  and Crochemore (1982) and Paige and Tarjan (1987); Berkholz, Bonsma and
  Grohe made the result canonical and proved a matching lower bound for a
  broad class of algorithms.

## Work closest to the claims here

| Topic | Source | What it does | Relation to this repository | Status |
| --- | --- | --- | --- | --- |
| Refinement generic in the observation | Dorsch, Milius, Schröder, Wißmann, *Efficient Coalgebraic Partition Refinement*, CONCUR 2017; journal version LMCS 2020 | One partition refinement algorithm for coalgebras of many functors; instances match the best known bounds for transition systems, Markov chains, automata and colour refinement | The `Shape` generalisation is the same idea. It is not new as mathematics. Theirs covers cyclic systems in `O(m log n)`; ours states the acyclic one-pass case with "same observation" as a parameter and checks it in Lean | confirmed |
| Same, faster in practice | Jacobs, Wißmann, *Fast Coalgebraic Bisimilarity Minimization*, POPL 2023 | Generic minimisation with `O(m log n)` calls to a functor-specific action | A baseline we have not run | confirmed |
| Certificates for (in)equivalence | Wißmann, Milius, Schröder, *Explaining Behavioural Inequivalence Generically in Quasilinear Time* (arXiv 2105.00669); LMCS version *Quasilinear-time Computation of Generic Modal Witnesses for Behavioural Inequivalence* | Distinguishing formulas as certificates of inequivalence, in `O((m + n) log n)`; equivalence is certified by a coalgebra morphism | Our `check_equitable` certificate is the morphism kind. Our first-mismatch report is weaker than a distinguishing formula: it gives a place, not a reason. We found no checker of such certificates verified in a proof assistant; that is an absence in our search, not a claim that none exists | confirmed |
| Certificates for isomorphism | Banković, Drecun, Marić, *A proof system for graph (non)-isomorphism verification*, LMCS 19(1), 2023 | McKay and Piperno's canonical labelling as a proof system; certificates checked by an independent checker; central results in Isabelle/HOL | The closest verified work on isomorphism. Theirs covers general graphs and a full search; ours covers classes where refinement or one pass suffices, with kernels proved for cost | confirmed |
| Comparing two compilers' output by value graphs | Tristan, Govereau, Morrisett, *Evaluating Value-Graph Translation Validation for LLVM*, PLDI 2011 | Read in full. One hash-consed value graph is built for both functions, so equal computations are the same node and the best-case comparison is O(1). Rewrite rules that mirror the optimiser normalise the graph, for example `gt 10 a ↓ lt a 10`. Loops are μ and η nodes of gated SSA, which make the graph cyclic; cycles are matched by tracing pairs of μ nodes in parallel, with a Hopcroft-style partitioning as a fallback. The answer is yes or an alarm. No cost bound beyond the best case and no machine-checked proof are given | The closest compiler prior art. Its notion is equivalence up to sharing, which `regions.equivalent` now also decides; its `gt`/`lt` rule is exactly our one-for-one respelling. What differs here: `compare` matches instruction for instruction and returns the correspondence; a first mismatch is reported; group order is a multiset; loops stay acyclic (carry and latch nodes), so no cycle matching is needed; the kernels have proved cost bounds. What it has and we do not: real LLVM, memory, branches, and one-for-several rewrites | confirmed |
| Same question by equality saturation | Stepp, Tate, Lerner, CAV 2011 (cited by the above) | Translation validation for LLVM by saturating with equalities | One instruction for several, which we do not model, is what such rewriting handles | secondary |
| Value numbering as partitioning | Alpern, Wegman, Zadeck, *Detecting Equality of Variables in Programs*, POPL 1988 | Read in full (2026-12-18). Congruence on the value graph of one SSA program, cyclic if there are loops: same label and congruent corresponding operands, as the maximal fixed point, computed optimistically by Hopcroft's partition refinement in `O(E log E)`. Extensions: φ nodes for `if` that carry the predicate, loop-entry φ labelled by nesting depth, commutative operators by counting operands per block (§4.2), constants | Their congruence is bisimilarity of a port graph with itself, so the equivalence half of the port and mixed-operand results on one program is theirs, including a treatment of commutativity. Not there: two programs, a bijection between them, the tie-breaking question for mixed operands, machine-checked proofs | read in full |
| Common subexpressions | Downey, Sethi, Tarjan, *Variations on the Common Subexpression Problem*, JACM 27(4), 1980 | Read in full (2026-12-18). Congruence closure of an equivalence `C` on a graph with ordered successors: the finest equivalence containing `C` closed under "equivalent corresponding successors". `O(m log m)` in general by signatures and "modify the smaller half"; `O(m)` when the quotient is acyclic, fixing classes from the sinks up, which finds common subexpressions of an acyclic graph in linear time (§3, §5). §4.1: unordered successors by sorting successors by class number, some nodes ordered and some not, and the acyclic unordered case generalises rooted tree isomorphism | The least-fixed-point dual of Alpern–Wegman–Zadeck. Linear-time equal subexpressions within one acyclic graph, with commutative and mixed operands, is theirs; it is the equivalence half of our rank colouring and mixed-operand results. Not there: two graphs and a bijection between them, ties between equal commutative operands, machine-checked proofs | read in full |
| Regions and loops without back edges | Reissmann, Meyer, Bahmann, Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers* (arXiv 1912.05036) | Read. Nodes that contain regions; a theta node is a tail-controlled loop whose body runs at least once, with loop variables routed through it. Its common node elimination defines two nodes as congruent when they are the same computation with pairwise congruent inputs | Our entry/exit nodes with `carry` and `latch` are the same device, and our loop counts also start at 1. Its congruence is our equivalence on ordered operands | confirmed |
| Hashing up to a non-trivial equivalence | Maziarz, Ellis, Lawrence, Fitzgibbon, Peyton Jones, *Hashing Modulo Alpha-Equivalence*, PLDI 2021 | Finds all classes of subexpressions equal up to renaming of bound variables | An instance of "E is a parameter" that our local canonicaliser does not cover: the canonical form there depends on context | confirmed |
| Unique representation of cyclic terms | Mauborgne, *An Incremental Unique Representation for Regular Trees*, Nordic Journal of Computing, 2000 | Maximal sharing for infinite regular trees; equality in constant time | Hash-consing for the cyclic case, where we fall back to refinement rounds | confirmed |
| Equivalence of ML compute graphs | Bang, Nam, Chun, Jhoo, Lee, *SMT-Based Translation Validation for Machine Learning Compiler*, CAV 2022 | Validates MLIR passes with an SMT encoding of tensor operations and loops | Semantic and far more general than the BERT overlay, at solver cost | confirmed |
| Same, at scale | *Verifying Computational Graphs in Production-Grade Distributed Machine Learning Frameworks* (Scalify), arXiv 2509.10694 | Equality saturation with Datalog-style reasoning; reports models up to Llama-3.1-405B in minutes and maps discrepancies back to source | The published point of comparison for the BERT experiment. Ours is structural equality up to a one-for-one respelling only | confirmed |
| Signature-based refinement | Blom and Orzan, distributed bisimulation reduction by signatures (2003) | Partition refinement by recomputing a signature per state until a fixpoint | Our hashed rounds are this technique | secondary |
| Rank-based bisimulation | Dovier, Piazza, Policriti, *An efficient algorithm for computing bisimulation equivalence*, TCS 2004 (conference version CAV 2001) | Linear time on well-structured (acyclic) graphs | The one-pass case is theirs; we prove it and bound the kernel's cost | confirmed |
| Canonical colour refinement | Berkholz, Bonsma, Grohe, *Tight Lower and Upper Bounds for the Complexity of Canonical Colour Refinement*, Theory of Computing Systems (arXiv 1509.08251) | Canonical stable colouring in `O((m + n) log n)` | Background for the cost comparison | confirmed |
| Graphs identified by colour refinement | Arvind, Köbler, Rattan, Verbitsky, *Graph Isomorphism, Color Refinement, and Compactness*, Computational Complexity 26(3), 2017 | Amenable graphs: recognisable in `O((n + m) log n)`; trees are amenable | As cited in `contribution.md` | confirmed |
| Limits of the method | Neuen, Schweitzer, *An exponential lower bound for individualization-refinement algorithms for graph isomorphism*, STOC 2018 | Asymmetric graphs on which every such algorithm takes `2^Ω(n)` | As cited in `iso-in-p.md` | confirmed |
| Hardness on DAGs | Zemlyachenko, Korneenko, Tyshkevich, *Graph isomorphism problem*, J. Soviet Math. 29(4), 1985 | Isomorphism of directed acyclic graphs is as hard as graph isomorphism | As cited in `findings.md` | secondary |
| Counting bisimulation | Otto, *Graded modal logic and counting bisimulation*, arXiv 1910.00039 | Graded modal logic is the counting-bisimulation-invariant fragment | As cited | confirmed |
| Outerplanar graphs | Coste, Csikós, Viennot, *Color Refinement Distinguishes Connected Rooted Outerplanar Graphs*, arXiv 2611.18391 | Abstract read. Colour refinement distinguishes connected outerplanar graphs once one vertex, the root, is individualised; a dichotomy lemma is formalised in Rocq | A rooted class decided by refinement after one individualisation, like the rooted classes here | confirmed |
| Weisfeiler–Leman in Lean | `google-deepmind/formal-papers` (`PaperLib/Combinatorics/SimpleGraph/WeisfeilerLehman.lean`); `facebookresearch/atlas-lean` (`CSLibExt/Computability/WLIdentification.lean`); also `lukeyf/ilg-wl` (arXiv 2609.16412) | Lean 4 developments about WL refinement | Both cited files exist at those paths; their contents were not re-read. The third was found in this check | confirmed (existence) |

## Hypergraphs, guarded bisimulation and treewidth

Checked on 2026-12-13 by web search, for the directions in #75 and #76.
Same status words as above. "Abstract read" means the arXiv abstract was
fetched and read; nothing beyond it was.

| Topic | Source | What it does | Relation to #75 | Status |
| --- | --- | --- | --- | --- |
| Guarded bisimulation | Grädel and Otto, *The Freedoms of (Guarded) Bisimulation* (survey); Andréka, van Benthem and Németi for the guarded fragment | A guarded bisimulation is a non-empty set of partial isomorphisms between guarded sets (in a hypergraph, the hyperedges), with back-and-forth conditions that require agreement on the overlap. The survey derives it from a hypergraph version of ordinary bisimulation | This is the "triple" construction of #75: a hyperedge of each side and a bijection between them, compatible on overlaps. The construction is not new | secondary (definition read in an encyclopedia summary and in later papers; the survey itself was not opened) |
| Acyclic covers | Otto, *Highly Acyclic Groups, Hypergraph Covers and the Guarded Fragment*, LICS 2010 and JACM | Every finite hypergraph has finite bisimilar covers that are conformal and avoid short cycles; the guarded fragment captures the guarded-bisimulation-invariant first-order properties in finite models | Shows that plain guarded bisimilarity is far from isomorphism: any hypergraph is guarded bisimilar to a locally acyclic one. A counting version is needed, as for graphs | confirmed (record and abstract-level summary; full text not opened) |
| Guarded bisimulation, categorically | Abramsky and Marsden, *Comonadic semantics for guarded fragments*, arXiv 2008.11094 | Guarded bisimulation games as comonads; back-and-forth bisimulation as spans of open morphisms; the coalgebras correspond to guarded tree decompositions | The coalgebraic reading of the same construction, and the link from guards to tree decompositions that #75 conjectured | abstract read |
| Colour refinement on hypergraphs | Böker, *Color Refinement, Homomorphisms, and Hypergraphs*, arXiv 1903.12432 | A colour refinement for hypergraphs that fails to distinguish G and H iff they have equal homomorphism counts from every connected Berge-acyclic hypergraph; reduced to a coloured incidence graph | Matches the incidence-graph route of #75 and its Berge-acyclic limit. That route is known | abstract read |
| Refinement with guards and counting | Scheidt and Schweikardt, *Color Refinement for Relational Structures*, arXiv 2407.16022 | Relational Colour Refinement distinguishes exactly what the guarded fragment with counting distinguishes, and exactly what homomorphism counts from acyclic connected structures distinguish | The counting, guarded refinement #75 asked for exists, with its logical and combinatorial characterisations | abstract read (the search summary supplied the acyclicity statement) |
| Width above one | Scheidt and Schweikardt, *Counting Homomorphisms from Hypergraphs of Bounded Generalised Hypertree Width: A Logical Characterisation*, arXiv 2303.10980 | A 2-sorted guarded counting logic GC^k with k hyperedge variables; equivalence in it is homomorphism indistinguishability over generalised hypertree width at most k | The hypergraph analogue of "k individualisations", indexed by hyperedges, not vertices | abstract read |
| Treewidth and Weisfeiler–Leman | Kiefer and Neuen, *The Power of the Weisfeiler-Leman Algorithm to Decompose Graphs*, SIAM J. Discrete Math. 36(1), 2022 (arXiv 1908.05268) | The 2-dimensional algorithm finds the 3-connected components; graphs of treewidth at most k have Weisfeiler–Leman dimension at most k, and at least about k/2 | That refinement on k-tuples identifies treewidth-k graphs is known. #75's bounded-treewidth corollary would be a new proof of a weaker bound at best | confirmed (abstract read; the bound on treewidth is from the search summary and the abstract's last, cut-off sentence) |
| Same, earlier and in few rounds | Grohe and Verbitsky, ICALP 2006; Levet, Rombach and Sieger, *Logarithmic Weisfeiler–Leman and Treewidth*, arXiv 2303.07985 | (4k+3)- and then (3k+4)-dimensional refinement identifies treewidth-k graphs in O(log n) rounds | Background | abstract read (second); secondary (first) |
| Isomorphism for bounded treewidth | Bodlaender, SWAT 1988 (journal 1990); Lokshtanov, Pilipczuk, Pilipczuk and Saurabh, arXiv 1404.0818 | Polynomial time for fixed treewidth; later fixed-parameter tractable, 2^O(k^5 log k) n^5 | Polynomial time for this class is classical | secondary (search summaries only) |
| Hypergraph isomorphism | Luks (2^O(n)); Babai and Codenotti (bounded rank, moderately exponential); Neuen, ICALP 2020 | General and bounded-rank upper bounds | Background for the cost of the triple construction | secondary |
| Formalisations | Doczkal and Pous, treewidth and minors in Coq | Treewidth at most two and an excluded-minor characterisation | No machine-checked guarded bisimulation, hypergraph refinement, or Weisfeiler–Leman result on treewidth was found. That is an absence in one search, not a claim that none exists | secondary |

Not found: the complexity of isomorphism for alpha-, beta- or
gamma-acyclic hypergraphs. The remark in #75 that unbounded-rank
alpha-acyclic isomorphism is as hard as graph isomorphism (add one
hyperedge containing every vertex) is our own argument, not a citation.

What this changes for #75 and #76:

- The triple construction is guarded bisimulation. The incidence-graph
  refinement, its counting guarded version, and the width hierarchy above
  it are all published. None of that can be claimed as new.
- What is not in what we found: machine-checked proofs of any of it; a
  completeness (identification) theorem stated as "a counting guarded
  bisimulation whose bijections glue is an isomorphism", with a local
  assembly condition; kernels with proved cost bounds; and operand
  symmetries as permutation groups in a compiler setting. Each of these
  still needs its own check before it is claimed.
- A second paper would therefore be, like the first, a formalisation and
  verified-implementation paper, not a paper with a new equivalence.

Sources:

- https://en.wikipedia.org/wiki/Guarded_logic
- https://www2.mathematik.tu-darmstadt.de/~otto/papers/bisim13.pdf (not opened)
- https://www2.mathematik.tu-darmstadt.de/~otto/papers/lics2010.pdf (not opened)
- https://arxiv.org/abs/2008.11094
- https://arxiv.org/abs/1903.12432
- https://arxiv.org/abs/2407.16022
- https://arxiv.org/abs/2303.10980
- https://arxiv.org/abs/1908.05268
- https://arxiv.org/abs/2303.07985
- https://arxiv.org/abs/1404.0818
- https://arxiv.org/abs/2002.06997
- https://hal.archives-ouvertes.fr/hal-02316859v2/file/graphscoq.pdf

## Operand symmetries as permutation groups

Checked on 2026-12-13 by web search, for #75. Same status words as above.

| Topic | Source | What it does | Relation to #75 | Status |
| --- | --- | --- | --- | --- |
| Terms with permuted arguments | Kim and Lynch, *Congruence Closure Modulo Permutation Equations*, EPTCS 342, 2021 (arXiv 2109.03720); earlier Avenhaus and others on permutative equations | Congruence closure for function symbols whose arguments may be permuted by given permutation equations, in polynomial time for a fixed set of such symbols | This is the idea, on terms: "an operand permutation group per symbol". Congruence closure on a term DAG is value numbering, so the equivalence half is published | abstract read |
| Tensor expressions | Butler–Portugal algorithm; Martín-García, *xPerm*, Comp. Phys. Commun. 179, 2008 (arXiv 0803.0862); Niehoff, *Faster Tensor Canonicalization* (arXiv 1702.08114); Li, Shao and Liu (arXiv 1604.06156) | Canonical form of a tensor product under slot symmetries given as permutation groups (strong generating sets) and renaming of dummy indices; a double-coset problem; polynomial in common cases, factorial in the worst | The closest worked system: each operator carries a slot symmetry group, and equality is graph isomorphism under those groups. Mature, with implementations | abstract read |
| Circuits | NPN Boolean matching, for example Zhang, Yang, Hung and Zhang (arXiv 1708.04597) | Matching Boolean functions up to input permutation and negation by canonical forms; input symmetries prune the search | The same use of per-gate input symmetries in technology mapping | abstract read |
| Hypergraphs with cosets | Grohe, Neuen and Wiebking, *Isomorphism Testing for Graphs Excluding Small Minors*, SIAM J. Comput. 52(1), 2023 (arXiv 2004.07671); Neuen, ICALP 2020 | Group-theoretic isomorphism tests; the search summary says the first defines hypergraphs whose hyperedges carry coset labels that restrict how they may be matched | If the summary is right, "which bijections a hyperedge admits" is a standard device in isomorphism algorithms | secondary (abstract read, but the coset-labelled hypergraphs are from the search summary only) |
| Compilers | LLVM GVN and NewGVN (source and commit messages) | Sort the first two operands of commutative instructions by value number; swap operands and predicate of comparisons | Practice covers the full group on two operands and one swap with relabelling, which is what `Mixed.lean` and `LocalCanon.lean` model | secondary (search summaries of commit messages) |

Not found: a compiler or IR comparison that gives each instruction a
general permutation group of operand symmetries, and any machine-checked
treatment. One search each; an absence here is weak evidence.

What this changes for #75:

- Operand symmetries as permutation groups are not new either. The term
  form is congruence closure modulo permutation equations, and tensor
  algebra systems have used slot symmetry groups for decades.
- For this repository the honest claim would be narrow: a `Shape`
  instance for a permutation group per label, the proof that it is
  regular, and hence the existing one-pass and value-numbering theorems
  for it, machine-checked. That is an extension of the first paper's
  results, not a result that carries a second paper.

Sources:

- https://arxiv.org/abs/2109.03720
- https://arxiv.org/abs/0803.0862
- https://arxiv.org/abs/1702.08114
- https://arxiv.org/abs/1604.06156
- https://arxiv.org/abs/1708.04597
- https://arxiv.org/abs/2004.07671
- https://llvm.org/docs/doxygen/GVN_8cpp_source.html (not opened)

## Baselines

Not run. A Python binding for nauty did not build in the session, and no
coalgebraic refiner was tried. The only outside reference points remain
the brute-force and VF2++ comparisons in `bench/`. Tracked in #62.

## Not checked in this round

Aczel and Mendler 1989; Rutten 2000; Babai 2016; Cai, Fürer and Immerman
1992; Aho, Hopcroft and Ullman 1974; McKay and Piperno 2014; Ambler et al.
1973; Barrow and Burstall 1976; Clarke et al. 2000.

## What this changes in the claims

- The generalisation to any observation (`Shape`) is a mechanised
  restatement of a known idea, not a new one. `findings.md` and
  `generalities.md` already said the pattern is not new; the journal
  reference is now right.
- The region comparison has direct published relatives in translation
  validation. After reading Tristan, Govereau and Morrisett in full: the
  equivalence half of our result (hash both programs, compare the roots)
  is their method on acyclic graphs, and is not new. What they do not
  have, and this repository does: an instruction-for-instruction
  correspondence, a first-mismatch report with a proof that it is local,
  group order as a multiset, loops kept acyclic, and proved cost bounds.
  What they have and we do not: a real compiler, memory, branches and
  one-for-several rewrites. Alpern, Wegman and Zadeck has since been read
  (see the table): congruence within one program, as a maximal fixed point
  by partition refinement, is theirs.
- For compute graphs of ML models, published tools decide a much stronger
  (semantic) equivalence. The BERT result here should be described as a
  fast structural pre-check, not as a competitor.

## Sources

- https://arxiv.org/abs/1705.08362 and https://arxiv.org/abs/1806.05654
- https://arxiv.org/abs/2204.12368
- https://arxiv.org/abs/2105.00669 and https://arxiv.org/abs/2203.11175
- https://arxiv.org/abs/2112.14303 and https://lmcs.episciences.org/8898
- https://doi.org/10.1145/1993498.1993533
- https://research.ibm.com/publications/detecting-equality-of-variables-in-programs
- https://projects.csail.mit.edu/jacm/References/downeyst1980:758.html
- https://arxiv.org/abs/1912.05036
- https://arxiv.org/abs/2105.02856
- https://www.di.ens.fr/~mauborgn/publi/njc7.pdf
- https://doi.org/10.1007/978-3-031-13188-2_19
- https://arxiv.org/abs/2509.10694
- https://arxiv.org/abs/0912.2550 (follow-up that describes the signature method)
- https://air.uniud.it/handle/11390/877173
- https://arxiv.org/abs/1509.08251
- https://arxiv.org/abs/1502.01255
- https://arxiv.org/abs/1705.03283
- https://en.wikipedia.org/wiki/Graph_isomorphism_problem
- https://arxiv.org/abs/1910.00039
- https://arxiv.org/abs/2611.18391
- https://arxiv.org/abs/2609.16412
