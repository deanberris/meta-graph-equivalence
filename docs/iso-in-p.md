# How far can the bisimulation approach decide isomorphism in polynomial time?

This note places the Lean results on the known map of polynomial-time
isomorphism. It separates what is **proved here** (machine-checked) from what
is **known in the literature** (cited, not formalised) and what is a
**conjecture or direction**.

## The decision procedure the theorems give

For finite `G`, `H` and an equivalence function `E`:

1. **Refine.** Compute counting bisimilarity `CB` inside `E` on the meta-graph.
   This takes polynomial time (`docs/cost-comparison.md` §4).
2. **Reject** if some node has no `CB`-partner. Proved:
   `not_iso_of_left_unmatched` and `not_iso_of_right_unmatched`.
3. **Accept** if `CB` is a bijection. Proved:
   `iso_of_countingBisimilar_bijectiveRel`. If every node of `G` has at most
   one candidate, steps 2–3 are a complete decision. Proved:
   `iso_iff_bijectiveRel_of_functional`.
4. **Branch** otherwise. Pick a node `a₀`, and for each `CB`-candidate `b₀`
   individualise `(a₀, b₀)` and recurse. Proved complete and sound:
   `iso_iff_exists_individualise`.

This is **individualisation–refinement**, the design behind practical
isomorphism tools such as nauty, Traces and bliss, here phrased on the
meta-graph. It runs in polynomial time on any class of instances where the
branching in step 4 is bounded:

> If, for a class of graphs, every branch becomes discrete after at most `d`
> individualisations, the procedure decides isomorphism on that class in
> `n^d · poly(n)`.

So the question "which isomorphism problems does this approach put in P?"
becomes "on which classes is the refinement, or the refinement after `O(1)`
individualisations, discrete or otherwise decisive?"

## Proved here: rooted trees need no branching

`tree_iso_iff_countingBisimilar` (`MetaGraph/Trees.lean`): for out-trees `G`
rooted at `r` and `H` rooted at `s`, possibly infinite and infinitely
branching,

    G ≅ H (respecting E)  ⟺  CB(r, s).

The proof builds the isomorphism top-down from the local successor bijections
that counting bisimulation provides. Rooted-tree isomorphism is therefore
decided by step 1 alone, with no search. This is the meta-graph version of the
classical result that colour refinement (1-WL) identifies trees, and of the
linear-time AHU algorithm (Aho–Hopcroft–Ullman 1974).

Counting is essential even here. `plain_bisim_insufficient_on_trees`: a root
with one leaf child and a root with two leaf children are bisimilar, but not
counting bisimilar and not isomorphic.

**Cost on trees.** Bisimulation on trees is well-founded, so one bottom-up
pass suffices. Sort the children's classes into a multiset and hash it, as
AHU does. That gives `O(n log n)`, or `O(n)` with AHU's level-by-level
bucketing. You do not need the general fixpoint.

## Proved here: a polynomial class with a proved decision procedure (`IR_k`)

`MetaGraph/IRDepth.lean` and `MetaGraph/IRBounds.lean` turn the branching
procedure into a decision procedure for an explicit class of graphs. Every
step of its correctness is proved.

**The class.** Write `DiscreteAfter G κ as`: once the labels `κ` are applied
and the nodes of the tuple `as` are individualised, counting refinement of
`G` against itself relates each node only to itself. This is a property of
`G` alone. For a fixed `k`, let `IR_k` be the class of labelled graphs that
have such a tuple with `|as| ≤ k`. `IR_0` is the class of graphs whose
colour refinement is already discrete.

**The theorem** (`iso_iff_exists_tuple`). If `DiscreteAfter G κ₁ as`, then for
*every* labelled `H`:

    G ≅ H  ⟺  ∃ bs ∈ W^|as|,  CB inside the labels, with as individualised
              against bs, is a bijection.

`H` does not need to be in the class. For `k = 0` the condition reads
`G ≅ H ⟺ CB is a bijection` (`iso_iff_bijectiveRel_of_discrete`).

**The algorithm.** For a fixed `k` it runs in polynomial time.

1. Find a witness `as` for `G`. Either try all `≤ n^k` tuples, each checked
   by one refinement of `G`, or use greedy individualisation, which gives an
   upper bound on the depth.
2. Try the tuples `bs` of `H`. Only tuples that are counting-bisimilar at
   each stage need to be tried (`iso_iff_exists_individualise`), and there
   are at most `n^k` of them. Each costs one counting-refinement fixpoint.
3. Answer "isomorphic" iff some `bs` makes the stable colouring of `G ⊎ H` a
   bijection.

The total is `O(n^k)` refinements, each of at most `|V|·|W|` rounds
(proved). Each refinement is
`O((n + m) log n)` with a Paige–Tarjan-style implementation (cited), or
`O((n + m) · rounds)` with the hashing rounds used in `bench/`.

**What exactly is proved and what is cited.**
- *Proved in Lean*:
  - the equivalence above (`iso_iff_exists_tuple`);
  - the reduction of the pair problem to colouring one graph, `G ⊎ H`
    (`countingBisimilar_iff_sum`);
  - that individualising is a relabelling (`individualise_labelRel`), which
    is what the code implements.
  - that the meta-graph refinement terminates and is exact, with a proved
    round bound (`countingBisimilar_iff_cbIter`, `MetaGraph/Refinement.lean`).
    The round `R_{i+1}(a,b) = R_i(a,b) ∧ ∃ bijection succ a ≃ succ b
    inside R_i`, started from `E`, reaches counting bisimilarity after at
    most `|V|·|W|` rounds.
- *Cited, not formalised*:
  - each round is polynomial (bipartite perfect matching; when `E` is an
    equivalence, comparing multisets of successor classes);
  - the hashing colour refinement in `bench/` implements those rounds. It
    compares multisets through 64-bit hashes, so a collision could merge
    classes. A coarser colouring is *not* automatically safe: it can pair a
    node of `G` with a node of `H` that are not counting bisimilar. Such a
    merge is now caught by a verified check of the kernel's output (#8,
    below);
  - the overall running times.
- *Proved since* (#18, `MetaGraph/ColourRefinement.lean`): the equivalence
  between multisets and bijections (`matching_iff_counts`). So colour
  refinement, as the code runs it, agrees with `cbStep` round by round, and
  its stopping rule is correct (`countingBisimilar_iff_crRel_of_card`).
- *Proved since* (#8, `MetaGraph/KernelSpec.lean`): a colouring accepted by
  the Pia checker `check_equitable` is a counting bisimulation
  (`isCountingBisim_of_cert`; the Pia `ensures` clauses are transcribed into
  `EquitableCert` by hand), and hashed rounds never split counting
  bisimilar nodes (`countingBisimilar_le_of_rounds`, `hash_rounds_step`).
  A round of the Pia kernels that the proved checker `check_round` accepts
  has the hashed-round shape, so checked runs never split counting bisimilar
  nodes and, with `check_equitable`, return exactly counting bisimilarity
  (`no_wrong_splits`, `blocks_exact` in `MetaGraph/RoundSpec.lean`, #33; the
  Pia `ensures` clauses are again transcribed by hand).
- *Tested*:
  - `bench/ir.py` agrees with brute-force isomorphism on 600 small labelled
    digraph pairs (`bench/test_ir.py`);
  - it agrees with networkx's VF2 on every decided instance in
    `bench/ir_run.py`.

**A proved limit of the class** (`card_aut_le`). If `G` is discrete after a
tuple of length `k`, then `|Aut(G)| ≤ n^k`. The reason is that an
automorphism is determined by its values on the tuple
(`Iso.toEquiv_eq_of_agree`). Hence

    IR-depth(G)  ≥  log_n |Aut(G)|.

Any family with super-polynomially many automorphisms leaves every fixed
`IR_k`. Two examples:
- Trees with many twin leaves have exponentially many automorphisms. They
  are handled instead by the tree theorem, which needs no discreteness.
- Coloured CFI graphs over a 3-regular base with `b` nodes have `10b` nodes
  and `2^(b/2 + 1)` automorphisms (the cycle space of the base; cited). So
  their depth is `Ω(n / log n)`.

This is a lower bound for *this method*, not for graph isomorphism.
Neuen–Schweitzer (arXiv 2017, STOC 2018) prove a stronger statement: an exponential lower
bound for every individualisation–refinement algorithm, even with
automorphism pruning.

**Literature context (cited, not formalised).**
- Almost all graphs are in `IR_0`. For `G(n, 1/2)`, colour refinement is
  discrete with high probability (Babai–Erdős–Selkow 1980), which gives
  linear average-case canonical labelling.
- Random regular graphs defeat `IR_0`, because colour refinement cannot
  split a regular graph, but they are typically handled after
  individualising very few vertices (Kučera 1987 gives linear average time
  for regular graphs).
- So, as expected, `IR_k` is a known polynomial class. What is new here is
  the machine-checked decision procedure and the proved depth lower bound in
  the meta-graph framework.

## Proved here: a larger class, with pinned cores and hanging trees (#20)

`MetaGraph/Hanging.lean` proves a class that contains both `IR_k` and rooted
trees. It has the same algorithm shape: `|W|^k` tuples, each costing one
counting refinement plus a linear check.

**Assembly without search** (`iso_of_assemblable`). This holds for any `E`
and any counting bisimulation `R`. Call `(a, b)` *bi-unique* if `R a b` and
each is the other's only `R`-partner. Suppose that in both graphs:
- every node with no bi-unique partner has at most one parent;
- every node is reachable from a node that has one.

Then `G ≅ H`. The isomorphism starts at the bi-unique pairs and follows the
local successor bijections that `R` provides, as in the tree proof:
- unique parents make it a function and injective;
- reachability makes it total and surjective.

**The class** (`HangingAfter G κ as`). After individualising `as`, a node is
*pinned* if refinement of `G` against itself relates it to no other node.
`G` is in the class if:
- every unpinned node has at most one parent;
- every node is reachable from a pinned node.

The picture is an `IR_k` core with out-trees hanging from it, full of twins.

**The theorem** (`iso_iff_exists_assemblable`). If `G` is hanging after `as`,
then for every `H`:

    G ≅ H  ⟺  ∃ bs ∈ W^|as|,  CB with as individualised against bs
              is assemblable.

**The inclusions:**
- `DiscreteAfter.hangingAfter`: `IR_k` is in the class with the same tuple.
- `IsOutTree.hangingAfter`: every out-tree is in it with `k = 1`, namely its
  root. This includes infinite trees.

The class is strictly larger than every `IR_k`. A star with `n` leaves is an
out-tree, but it has `n!` automorphisms, so by `card_aut_le` it is outside
every fixed `IR_k`.

**What is proved, cited and tested.**
- *Proved in Lean*: the four results above. Their axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
- *Proved since* (#18, `MetaGraph/ColourRefinement.lean`): the colour
  classes of stable refinement give counting bisimilarity. In code, "pinned" is therefore a
  singleton cell, and "bi-unique" is a colour with one node on each side.
- *Tested*: `bench/test_hanging.py` checks `bench/ir.py`'s
  `hanging_witness` and `decide_hanging` against brute-force isomorphism on
  900 small labelled digraphs: random digraphs, out-forests, and cores with
  hanging trees. All agree.

**The limit for undirected graphs.** In a symmetric digraph, every node of
degree ≥ 2 has at least two parents. So for undirected graphs the class
only absorbs twin *leaves* hanging from an `IR_k` core, not deeper pendant
trees. The layered class below removes this limit (#22).

**Measurements** (`bench/ir_run.py --methods ir,hanging`, `kmax = 4`, 5
graphs per size, each with an isomorphic and a perturbed partner). This is
the first run, from #20. `bench/results/ir_results.csv` now holds the rerun
in the layered section below, which adds the `layered` method. Each cell gives the tuple length `k` found by
greedy search, or "—" if none was found within `kmax`. All 614 decided pairs
agree with the reference: permuted copies are isomorphic by construction,
and perturbed pairs are checked by closed-walk and BFS-distance invariants,
falling back to VF2++.

| workload (n = 50 … 1600) | `IR_k` | hanging class |
| --- | --- | --- |
| `gnp_half`, `gnp_sparse` | k = 0 at every size | k = 0 at every size |
| `regular3` (random 3-regular) | k = 1 (once 2) | the same |
| `outtree` (random out-tree) | — at every size | **k = 0** at every size |
| `regular3_twins` (0–3 twin leaves per node) | — at every size | **k = 0** at every size |
| `regular3_trees` (out-trees on a 3-regular core) | — at every size | **k = 0** at every size |
| `tree` (undirected random tree) | some found at n = 50, then — | k ≤ 4 up to n = 200 (18/20), then — (#22) |
| `cfi` (coloured CFI) | k = 2–4 up to n = 100, then — | the same |

Times range from milliseconds to under a second. In this run the hanging
check was still a Python loop, so it was 2–7× slower on dense random graphs
(0.21 s against 0.03 s at n = 1600). On 3-regular graphs the two methods
cost the same (0.76 s at n = 1600).

**Ported to Pia.** Two kernels now do this work: `stable_counting` (the
whole refinement fixpoint in one call) and `assemblable_side` (in-degrees
and reachability). Both pass `piac --verify` as memory safe and free of
overflow. On 3000 random graphs they agree exactly with the Python-driven
versions, which `bench/ir.py` keeps as `stable_py` and
`assemblable_side_py`. Best of 3 runs at n = 1600:

| case | Python-driven | Pia | speed-up |
| --- | --- | --- | --- |
| hanging, `gnp_half` iso / perturbed | 0.267 / 0.118 s | 0.037 / 0.037 s | 7.3× / 3.2× |
| hanging, `gnp_sparse` iso / perturbed | 8.4 / 3.9 ms | 1.0 / 1.2 ms | 8.9× / 3.3× |
| hanging, `outtree` iso / perturbed | 4.3 / 2.1 ms | 0.5 / 0.6 ms | 8.7× / 3.7× |
| `IR_k` and hanging, `regular3` perturbed | 1.56 / 1.53 s | 1.00 / 1.02 s | 1.6× / 1.5× |
| `IR_k`, `gnp_half` iso | 21 ms | 21 ms | 1.0× |

After the port, the hanging check costs about the same as `IR_k`. What
remains on non-isomorphic 3-regular pairs is algorithmic: about `n`
candidate tuples, each refined from scratch (#25).

Reading the results:
- The new class takes in exactly the twin-heavy families that every `IR_k`
  misses. Finite out-trees need **k = 0**: the root's subtree is strictly
  the largest, so refinement pins the root.
- Undirected trees show the limit stated above (#22).
- CFI stays outside both classes, as `card_aut_le` predicts for `IR_k`.
  Hanging trees do not help there, because every CFI node has many parents.

## Proved here: undirected pendant trees, by layers (#22)

`MetaGraph/Layered.lean` lifts the hanging class to undirected graphs. It
does not orient edges by hand. It measures each node's **layer**: its
distance from the pinned nodes. A unique parent is then required only in
the layer below.

**Generic assembly** (`iso_of_layeredAssemblable`). This holds for any `E`
and any counting bisimulation `R`. Let `dG` and `dH` be layerings that `R`
respects. Suppose that on both sides:
- layer 0 is matched bi-uniquely;
- every node outside layer 0 has exactly one parent in the layer below;
- every node is reached from layer 0 by steps that each go down one layer;
- every edge goes down one layer, or into layer 0, or back up to a node one
  layer above (`a → c` with `c → a` and `d a = d c + 1`).

Then `G ≅ H`. The map is built from layer 0 downwards, by induction on the
layer, along the local successor bijections that `R` provides. The "back
up" edges are what undirected graphs add: the matching of each child's
successors contains its parent, and parents in the layer above are already
determined.

**The class** (`LayeredAfter G κ as`). Individualise `as`. Each node's layer
is its distance (`dist`) from the pinned nodes. `G` is in the class if the
four conditions hold for `G` alone, with layer 0 being exactly the pinned
nodes.

**The theorem** (`iso_iff_exists_layered`). If `G` is layered after `as`,
then for every `H`:

    G ≅ H  ⟺  ∃ bs ∈ W^|as|,  CB of (labels, layers) with as individualised
              against bs satisfies the conditions.

`H`'s layers are computed from `H` and `bs` alone, by the same definition.
Completeness needs layers to be isomorphism-invariant. `pinned_map` and
`dist_map` prove this by transporting counting bisimilarity, walks and
individualisation along an isomorphism. Each candidate costs:
- two refinements, one per side, to find the pinned nodes;
- one breadth-first search per side;
- one refinement of `G ⊎ H` with layers added to the labels;
- a linear check.

**The inclusions:**
- *Proved*: `DiscreteAfter.layeredAfter`, so `IR_k` is in the class with
  the same tuple.
- *Tested, not proved*: undirected trees, and undirected pendant trees
  hanging from an `IR_k` core. The argument for trees rests on a cited
  fact: on (vertex-coloured) trees, colour refinement's cells are the
  automorphism orbits. This is standard (it goes back to the tree case of
  Immerman and Lander, 1990), and it is not formalised here.
  - So the pinned nodes are the fixed points of the automorphism group.
    In a tree these form a connected subtree, since the path between two
    fixed nodes is fixed.
  - Breadth-first layers from a connected subtree of a tree give every
    other node exactly one parent, and every edge goes down a layer or
    back to the parent.
  - The centre is always fixed, unless there are two centres swapped by an
    automorphism; individualising one of them fixes the other. So `k ≤ 1`.
  - A Lean proof would extend `IsOutTree.hangingAfter`. It is not done.

**What is proved, cited and tested.**
- *Proved in Lean*: `iso_of_layeredAssemblable`, `iso_iff_exists_layered`,
  `layeredAssemblable_of_iso`, `pinned_map`, `dist_map` and
  `DiscreteAfter.layeredAfter`. Their axioms are `propext`,
  `Classical.choice` and `Quot.sound` (`pinned_map` needs only the first
  and last of these).
- *Proved since* (#18): stable refinement computes counting
  bisimilarity (`countingBisimilar_iff_crRel_of_card`).
- *Tested*: `bench/test_layered.py` checks `layered_witness` and
  `decide_layered` in `bench/ir.py` against brute-force isomorphism. It
  uses 1200 small labelled graphs from four families: random undirected
  graphs, undirected trees, undirected cores with pendant trees, and
  random digraphs. All agree, and random trees needed `k ≤ 1`. The test
  also compares the verified Pia kernel `layered_side` with the Python
  reference on random layer-0 masks.

**Measurements**: see the table below, method `layered`.

**The limit.** Pinning works by individualisation, so twin *components*
each cost one more individualisation. On `gnp_pendant` (a sparse random
core with isolated nodes and small isomorphic components) the greedy
witness needs `k` to grow with `n`: it finds none within `kmax = 4` from
n = 400, and needs k = 16–21 at n = 800. Deciding components separately
and matching them as multisets would remove this limit (#28).

**Measurements, with the layered method** (`bench/ir_run.py --methods
ir,hanging,layered`, `kmax = 4`, n = 50 … 1600, 5 graphs per size, each with
an isomorphic and a perturbed partner; 1800 runs, about a minute in all;
data in `bench/results/ir_results.csv`). Seeds are now stable across runs:
the old `hash()` seeds varied with Python's per-process string hashing.
Each cell gives the `k` found on the isomorphic pairs, or "—" where none was
found within `kmax`. All 1230 decided pairs agree with the reference. The
last column is the median time per pair at n = 1600.

| workload | `IR_k` | hanging | layered | time: hanging / layered |
| --- | --- | --- | --- | --- |
| `gnp_half`, `gnp_sparse` | k = 0 | k = 0 | k = 0 | 35 / 46 ms, 1.4 / 1.8 ms |
| `regular3` | k = 1 (≤ 4 at n = 50) | the same | the same | 0.52 / 0.50 s |
| `outtree`, `regular3_twins`, `regular3_trees` | — | k = 0 (once 1) | k = 0 (once 1) | ≈ 1 ms each |
| `tree` (undirected random tree) | k ≤ 3 up to n = 100 (some), then — | k ≤ 4 up to n = 400 (some), then — | **k = 0 at every size** | 1.7 / 3.3 ms |
| `regular3_pendant` (undirected pendant trees on a 3-regular core) | k ≤ 4 at n = 50 (3/5), then — | k ≤ 4 up to n = 800, then — | **k = 0 at every size** | 1.4 / 1.9 ms |
| `gnp_pendant` (pendant trees on a sparse random core) | k = 2 at n = 50 (1/5), then — | k ≤ 4 up to n = 200 (some), then — | the same (#28) | 1.3 / 3.3 ms |
| `cfi` | k = 2–3 up to n = 100, then — | the same | k = 3 up to n = 100, then — | under 3 ms (no tuple found) |

Reading the results:
- Undirected trees, the target of #22, need **k = 0** at every size.
  Refinement already pins a connected core (the centre's orbit), as the
  tree argument above predicts. The same holds for undirected pendant trees
  on a 3-regular core.
- Every family the hanging class decides, the layered class decides with
  the same `k`.
- `layered_witness` tries greedy search first, then falls back to the
  `IR_k` witness, which `DiscreteAfter.layeredAfter` proves is a valid
  tuple. So it finds a tuple whenever `IR_k` does, though not always as
  short a one: on CFI at n = 50 the greedy succeeds with k = 3, where
  `IR_k` needs only 2.
- Cost: the verified Pia kernel `layered_side` does the breadth-first
  search and all three checks in one pass. With it, the layered method
  costs 1–2.5× the hanging method, all in the millisecond range except on
  3-regular graphs. Those are dominated by the candidate search (#25).

## Proved here: undirected trees with one individualisation

`MetaGraph/Rooted.lean` measures layers from the individualised nodes
themselves (`rootLayer`), not from every pinned node. The resulting class,
`RootedLayered G as`, is purely graph-theoretic. The file proves:
- `iso_iff_exists_rooted`, the decision theorem for this class;
- `SimpleGraph.IsTree.rootedLayered`: every undirected tree, finite or
  infinite, is in the class at any single node;
- `tree_iso_iff`, which follows from the two.

This settles #12 without centres. `bench/ir.py`'s `rooted_witness` and
`decide_rooted` implement the theorem and agree with brute force. On random
trees up to n = 6400 they always use `k = 1`, at about 9 ms per pair
(`bench/results/rooted_results.csv`). Graphs with cycles need many
individualisations in this class, so `decide_layered` remains the practical
procedure for them. See `docs/contribution.md` for how this relates to the
literature.

## Proved here: colour counts alone suffice on undirected layered graphs (#30)

`MetaGraph/Amenable.lean` proves `identified_of_layeredAfter`. For a finite
symmetric `G` with `LayeredAfter G κ []` and any finite symmetric `H`,
`G ≅ H` holds iff colour counts agree. That is, every node's
counting-bisimilarity class on its own side has as many members as it has
partners across. The local check on `H`'s side therefore adds nothing on
undirected graphs, and these graphs are amenable. The exhaustive check of
all graphs on ≤ 7 nodes agrees (`docs/contribution.md`). On digraphs with
successor-only refinement the check does add power: pinned `p` and `q`
with `p → x` and `q → y` have the same counts as `p → x`, `q → x` with `y`
isolated. This example is stated but not formalised.

## Known, not formalised: the ladder above counting bisimulation

Counting bisimulation looks at one pair of nodes at a time. The natural
generalisation is a **k-dimensional meta-graph**. Its meta-nodes are pairs
of k-tuples `(ā, b̄) ∈ Vᵏ × Wᵏ`, and the counting condition is imposed when
one coordinate is replaced at a time. This is the k-dimensional
Weisfeiler–Leman algorithm (k-WL). Equivalently it is the bijective k-pebble
game of Hella, and equivalence in counting logic with `k+1` variables
(Cai–Fürer–Immerman 1992; Immerman–Lander 1990). It costs `O(n^{k+1} log n)`.

Graph classes known to be identified by k-WL for a fixed `k`, and so in P by
refinement alone with no branching:

| class | dimension | source |
|---|---|---|
| trees, forests | 1 | Immerman–Lander 1990 (proved here for rooted trees) |
| graphs of treewidth ≤ k | about `k` | Grohe–Mariño 1999; sharpened by Kiefer–Neuen 2019 |
| planar graphs | 3 | Kiefer–Ponomarenko–Schweitzer 2017 |
| any class excluding a fixed minor | depends on the minor | Grohe 2012 |
| graphs of bounded rank-width | depends on the bound | Grohe–Neuen 2019 |

(Dimensions are given to the best of my knowledge. Check the papers before
quoting exact constants.)

## The barrier: refinement alone cannot reach all of P

**Cai–Fürer–Immerman (1992).** For every `k` there are pairs of
non-isomorphic graphs, with `O(k)` vertices and **maximum degree 3**, that
k-WL cannot tell apart. Consequences for this project:

* No fixed dimension of the meta-graph, plain or counting, decides
  isomorphism in general.
* Isomorphism of bounded-degree graphs **is** in P, but by group-theoretic
  methods (Luks 1982), not by refinement. So refinement-based methods are
  strictly weaker than the best known polynomial algorithms, even on classes
  that are known to be in P.
* Branching does not rescue a polynomial bound in general either. On CFI-type
  graphs, and on some strongly regular graphs, individualisation–refinement
  needs exponential search (Neuen–Schweitzer 2017, lower bounds for IR
  algorithms).

The smallest form of this barrier is already formalised here.
`counting_bijection_cannot_be_dropped` (two self-loops vs a 2-cycle) is a
pair that counting refinement cannot separate, so the bijection, and hence
branching or higher dimension, is necessary.

## Where this leaves the approach

* **Upper bound, proved:** the meta-graph fixpoint decides isomorphism in
  polynomial time on rooted trees and rooted forests, and on the class `IR_k` for every fixed
  `k` (`iso_iff_exists_tuple`, with `n^k` refinements). Each branching step
  is sound and complete.
* **Lower bound for the method, proved:** IR-depth ≥ `log_n |Aut(G)|`
  (`card_aut_le`). With the cited CFI automorphism count, the depth on CFI
  graphs grows like `n / log n`.
* **Upper bound, by the literature:** lifting the meta-graph to `k`-tuples
  captures every class identified by k-WL. That includes bounded treewidth,
  planar graphs and minor-closed classes.
* **Ceiling, by the literature:** CFI shows that no fixed `k` works. The
  approach cannot settle GI ∈ P on its own, and it does not even capture
  bounded-degree graphs.

## Proposed next formal steps

Tracked as GitHub issues with the `direction` label.

1. **Unrooted trees.** Every tree has a centre of 1 or 2 nodes, and
   isomorphisms preserve centres. Try the `≤ 4` centre pairs as roots, giving
   unrooted tree isomorphism with only `O(1)` branching (#12).
2. **Forests.** Done in `MetaGraph/Forests.lean`. `forest_iso_iff_roots`:
   out-forests are isomorphic iff some bijection between their roots pairs
   only `CB`-related roots. The proof adds a super-root (`addRoot`) and
   applies the tree theorem.
3. **k-dimensional meta-graph.** Define it, prove soundness (iso ⇒ k-CB) and
   show that the k = 1 case agrees with `CountingBisimilar`. This gives the
   formal framework for the table above (#14).
4. **A formal CFI instance at k = 1.** We already have a 1-regular example.
   The next step is a 3-regular pair that 1-WL cannot separate, as a step
   toward the general construction (#15). Proving the CFI automorphism count
   would also turn the `IR_k` depth bound into a formal statement that CFI
   graphs leave every fixed `IR_k` (#19).
5. **End-to-end correctness of `IR_k`.** That colour refinement computes
   counting bisimilarity is now proved (#18,
   `MetaGraph/ColourRefinement.lean`). Its results are now checked
   by a proved Pia kernel (#8, `MetaGraph/KernelSpec.lean`). Its rounds are checked too
   (#33, `MetaGraph/RoundSpec.lean`): a run accepted by `check_round` and
   `check_equitable` returns exactly counting bisimilarity. What remains is
   a direct spec of the one-call kernel (#56) and the polynomial cost bound
   in Pia (#21).
6. **A larger proved class.** Done in `MetaGraph/Hanging.lean` (#20): pinned
   cores with hanging out-trees. Next is the undirected version, which needs
   orientation away from the core (#22).
