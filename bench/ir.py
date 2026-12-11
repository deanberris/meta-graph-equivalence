"""Isomorphism for graphs discrete after k individualisations.

This is the executable side of `MetaGraph/IRDepth.lean`. Refinement runs in
the Pia kernel `refine_counting` (counting, i.e. multiset, colour
refinement); Python only sequences the steps.

* `witness(G)` greedily individualises nodes of G until counting refinement
  of G against itself is discrete (`DiscreteAfter`). The tuple it returns
  bounds G's individualisation depth from above.
* `decide(G, H, as)` searches for a tuple `bs` of H that makes counting
  bisimilarity a bijection (`iso_iff_exists_tuple`). It tries only
  candidates that are counting bisimilar at each stage, which
  `iso_iff_exists_individualise` justifies.

Both compute counting bisimilarity as "same colour in the stable counting
refinement of the disjoint union". Two Lean theorems justify the encoding:
- `countingBisimilar_iff_sum` reduces the pair problem to one labelled graph;
- `individualise_labelRel` shows that individualising is a relabelling, and
  `colouring` implements exactly that relabelling.
That the stable refinement computes counting bisimilarity of one labelled
graph is the standard correctness of colour refinement; it is cited, not
formalised.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

import pia_bisim as P
from pia_bisim import CSR, U32, lib, sl


@dataclass
class Count:
    refinements: int = 0
    steps: int = 0


def renumber(sgn: np.ndarray, count: Count) -> tuple[np.ndarray, int]:
    n = sgn.size
    cap = 2 * n + 1
    keys = np.zeros(cap, dtype=np.uint64)
    ids = np.zeros(cap, dtype=np.uint32)
    used = np.zeros(cap, dtype=np.bool_)
    blk = np.zeros(n, dtype=np.uint32)
    stats = np.zeros(1, dtype=np.uint64)
    k = lib().renumber(*sl(sgn), *sl(keys), *sl(ids), *sl(used), *sl(blk), *sl(stats))
    count.steps += int(stats[0])
    return blk, int(k)


_ws: dict[tuple[str, int], tuple] = {}


def _scratch(kind: str, n: int) -> tuple:
    """Reusable kernel buffers for a graph of n nodes."""
    key = (kind, n)
    if key not in _ws:
        if kind == "stable":
            cap = 2 * n + 1
            _ws[key] = (np.zeros(n, np.uint32), np.zeros(n, np.uint32), np.zeros(n, np.uint64),
                        np.zeros(cap, np.uint64), np.zeros(cap, np.uint32), np.zeros(cap, np.uint8),
                        np.zeros(1, np.uint64))
        else:
            _ws[key] = (np.zeros(n, np.uint32), np.zeros(n, np.uint8), np.zeros(n, np.uint32),
                        np.zeros(1, np.uint64))
    return _ws[key]


def stable(g: CSR, init: np.ndarray, count: Count) -> tuple[np.ndarray, int]:
    """The stable counting refinement of g from the colouring init, computed
    to the fixpoint in one call of the Pia kernel `stable_counting`."""
    blk, nblk, sgn, keys, ids, used, stats = _scratch("stable", g.n)
    init = np.ascontiguousarray(init, dtype=np.uint64)
    k = lib().stable_counting(U32(g.n), *sl(g.off), *sl(g.adj), *sl(init), *sl(blk), *sl(nblk),
                              *sl(sgn), *sl(keys), *sl(ids), *sl(used), *sl(stats))
    count.refinements += 1
    count.steps += int(stats[0])
    return blk.copy(), int(k)


def stable_py(g: CSR, init: np.ndarray, count: Count) -> tuple[np.ndarray, int]:
    """The same fixpoint driven from Python one round at a time (kept as a
    cross-check for `stable`)."""
    blk, k = renumber(init.astype(np.uint64), count)
    count.refinements += 1
    while True:
        sgn = np.zeros(g.n, dtype=np.uint64)
        count.steps += int(lib().refine_counting(U32(g.n), *sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn)))
        nb, k2 = renumber(sgn, count)
        if k2 == k:
            return blk, k
        blk, k = nb, k2


def colouring(labels: np.ndarray, tuple_nodes: list[int], offset: int) -> np.ndarray:
    """The labelling of `individualise_labelRel`: each node's colour is its
    label paired with the position at which it was individualised (0 if it
    was not). The pair is encoded as label * offset + position."""
    c = labels.astype(np.uint64) * np.uint64(offset)
    for i, x in enumerate(tuple_nodes):
        c[x] += np.uint64(i + 1)
    return c


def witness(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """Greedy individualisation-refinement on G alone: individualise the first
    node of a largest non-singleton cell until the colouring is discrete."""
    offset = kmax + 1
    chosen: list[int] = []
    while True:
        blk, k = stable(g, colouring(labels, chosen, offset), count)
        if k == g.n:
            return chosen
        if len(chosen) == kmax:
            return None
        sizes = np.bincount(blk, minlength=k)
        big = int(np.argmax(sizes))
        chosen.append(int(np.flatnonzero(blk == big)[0]))


def decide(g: CSR, h: CSR, lg: np.ndarray, lh: np.ndarray, as_: list[int], count: Count) -> bool:
    """`iso_iff_exists_tuple`: G ≅ H iff some tuple bs makes the stable colouring
    of G ⊎ H a bijection (each colour holds exactly one node of each side)."""
    n1, n2 = g.n, h.n
    if n1 != n2:
        return False
    s = P.sum_csr(g, h)
    lab = P.dense_ids(np.concatenate([lg, lh])).astype(np.uint64)
    offset = np.uint64(len(as_) + 1)

    def colours(bs: list[int]) -> np.ndarray:
        c = lab * offset
        for i, (a, b) in enumerate(zip(as_, bs)):
            c[a] += np.uint64(i + 1)
            c[n1 + b] += np.uint64(i + 1)
        return stable(s, c, count)[0]

    def search(bs: list[int]) -> bool:
        blk = colours(bs)
        left = np.bincount(blk[:n1], minlength=int(blk.max()) + 1)
        right = np.bincount(blk[n1:], minlength=int(blk.max()) + 1)
        if (left != right).any():
            return False  # some colour is unmatched: no isomorphism on this branch
        if len(bs) == len(as_):
            return bool((left <= 1).all())
        a = as_[len(bs)]
        for b in np.flatnonzero(blk[n1:] == blk[a]):
            if search(bs + [int(b)]):
                return True
        return False

    return search([])


# ---------------------------------------------------------------------------
# Pinned core plus hanging trees (`MetaGraph/Hanging.lean`, issue #20).


def indegree(g: CSR) -> np.ndarray:
    return np.bincount(g.adj[: int(g.off[g.n])], minlength=g.n)


def reach_from(g: CSR, sources: np.ndarray) -> np.ndarray:
    """Nodes reachable from the boolean mask `sources` (breadth-first)."""
    seen = sources.copy()
    frontier = np.flatnonzero(seen)
    while frontier.size:
        nxt = []
        for a in frontier:
            for b in g.adj[g.off[a] : g.off[a + 1]]:
                if not seen[b]:
                    seen[b] = True
                    nxt.append(b)
        frontier = np.array(nxt, dtype=np.int64)
    return seen


def assemblable_side(g: CSR, indeg: np.ndarray, matched: np.ndarray) -> bool:
    """One side of `Assemblable`, in the Pia kernel `assemblable_side`: nodes
    outside the bi-unique pairs have at most one parent, and every node is
    reachable from a bi-unique node. (`indeg` is recomputed by the kernel;
    the argument is kept for `assemblable_side_py`.)"""
    deg, seen, queue, stats = _scratch("side", g.n)
    m = np.ascontiguousarray(matched, dtype=np.bool_)
    return bool(lib().assemblable_side(U32(g.n), *sl(g.off), *sl(g.adj), *sl(m), *sl(deg),
                                       *sl(seen), *sl(queue), *sl(stats)))


def assemblable_side_py(g: CSR, indeg: np.ndarray, matched: np.ndarray) -> bool:
    """The same check in Python (kept as a cross-check)."""
    if (indeg[~matched] > 1).any():
        return False
    return bool(reach_from(g, matched).all())


def hanging_witness(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """Greedy search for a tuple after which G is `HangingAfter`: pinned nodes
    are the singleton cells of the stable refinement of G with the tuple
    individualised. While some unpinned node has two parents, individualise
    in the largest cell of such nodes; otherwise, in the largest cell of
    unreached nodes."""
    offset = kmax + 1
    indeg = indegree(g)
    chosen: list[int] = []
    while True:
        blk, k = stable(g, colouring(labels, chosen, offset), count)
        sizes = np.bincount(blk, minlength=k)
        pinned = sizes[blk] == 1
        bad = (~pinned) & (indeg > 1)
        if not bad.any():
            if assemblable_side(g, indeg, pinned):
                return chosen
            bad = ~reach_from(g, pinned)
        if len(chosen) == kmax:
            return None
        cand = np.flatnonzero(bad)
        csz = np.bincount(blk[cand], minlength=k)
        big = int(np.argmax(csz))
        chosen.append(int(cand[blk[cand] == big][0]))


def decide_hanging(g: CSR, h: CSR, lg: np.ndarray, lh: np.ndarray, as_: list[int],
                   count: Count) -> bool:
    """`iso_iff_exists_assemblable`: G ≅ H iff some tuple bs makes counting
    bisimilarity of G ⊎ H assemblable. A colour holding exactly one node of
    each side is a bi-unique pair."""
    n1, n2 = g.n, h.n
    if n1 != n2:
        return False
    s = P.sum_csr(g, h)
    lab = P.dense_ids(np.concatenate([lg, lh])).astype(np.uint64)
    offset = np.uint64(len(as_) + 1)
    ig, ih = indegree(g), indegree(h)

    def colours(bs: list[int]) -> np.ndarray:
        c = lab * offset
        for i, (a, b) in enumerate(zip(as_, bs)):
            c[a] += np.uint64(i + 1)
            c[n1 + b] += np.uint64(i + 1)
        return stable(s, c, count)[0]

    def search(bs: list[int]) -> bool:
        blk = colours(bs)
        m = int(blk.max()) + 1
        left = np.bincount(blk[:n1], minlength=m)
        right = np.bincount(blk[n1:], minlength=m)
        if (left != right).any():
            return False
        if len(bs) == len(as_):
            pair = (left == 1) & (right == 1)
            return assemblable_side(g, ig, pair[blk[:n1]]) and assemblable_side(h, ih, pair[blk[n1:]])
        a = as_[len(bs)]
        for b in np.flatnonzero(blk[n1:] == blk[a]):
            if search(bs + [int(b)]):
                return True
        return False

    return search([])
