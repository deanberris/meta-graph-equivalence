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

Both use the standard fact that counting bisimilarity inside equal labels is
"same colour in the stable counting refinement of the disjoint union". This
is the counting analogue of `bisimilar_iff_sum`; it is cited, not yet
formalised here.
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


def stable(g: CSR, init: np.ndarray, count: Count) -> tuple[np.ndarray, int]:
    """The stable counting refinement of g from the colouring init."""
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
    """Labels, with the i-th individualised node given the fresh colour
    offset + i."""
    c = labels.astype(np.uint64).copy()
    for i, x in enumerate(tuple_nodes):
        c[x] = offset + i
    return c


def witness(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """Greedy individualisation-refinement on G alone: individualise the first
    node of a largest non-singleton cell until the colouring is discrete."""
    offset = int(labels.max()) + 1 if labels.size else 0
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
    offset = int(lab.max()) + 1 if lab.size else 0

    def colours(bs: list[int]) -> np.ndarray:
        c = lab.copy()
        for i, (a, b) in enumerate(zip(as_, bs)):
            c[a] = offset + i
            c[n1 + b] = offset + i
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
