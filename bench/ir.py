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


# When set, every result of `stable` is checked by `check_equitable` (#8), so a
# hash collision that merged two non-bisimilar nodes would be caught.
CERTIFY = False


def stable(g: CSR, init: np.ndarray, count: Count) -> tuple[np.ndarray, int]:
    """The stable counting refinement of g from the colouring init, computed
    to the fixpoint in one call of the Pia kernel `stable_counting`."""
    blk, nblk, sgn, keys, ids, used, stats = _scratch("stable", g.n)
    init = np.ascontiguousarray(init, dtype=np.uint64)
    k = lib().stable_counting(U32(g.n), *sl(g.off), *sl(g.adj), *sl(init), *sl(blk), *sl(nblk),
                              *sl(sgn), *sl(keys), *sl(ids), *sl(used), *sl(stats))
    count.refinements += 1
    count.steps += int(stats[0])
    if CERTIFY and not certified(g, init, blk):
        raise RuntimeError("stable_counting returned a colouring that check_equitable rejects")
    return blk.copy(), int(k)


def _order(key: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """An untrusted sorting witness for `check_fn`/`check_round`: the nodes in
    non-decreasing key order and the inverse permutation."""
    ord_ = np.argsort(key, kind="stable").astype(np.uint32)
    inv = np.empty(key.size, dtype=np.uint32)
    inv[ord_] = np.arange(key.size, dtype=np.uint32)
    return ord_, inv


def check_fn(key: np.ndarray, blk: np.ndarray) -> bool:
    """Whether the Pia kernel `check_fn` accepts that blk is a function of
    key (equal keys, equal blocks), given a sort of the keys as witness."""
    key = np.ascontiguousarray(key, dtype=np.uint64)
    blk = np.ascontiguousarray(blk, dtype=np.uint32)
    ord_, inv = _order(key)
    return bool(lib().check_fn(*sl(key), *sl(blk), *sl(ord_), *sl(inv)))


def check_round(g: CSR, blk: np.ndarray, sgn: np.ndarray, nblk: np.ndarray) -> bool:
    """Whether the Pia kernel `check_round` accepts one refinement round: sgn
    is every node's counting signature under blk, and nblk is a function of
    sgn. By MetaGraph/RoundSpec.lean, a run of accepted rounds never separates
    counting-bisimilar nodes (`no_wrong_splits`)."""
    ord_, inv = _order(sgn)
    return bool(lib().check_round(*sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn), *sl(nblk),
                                  *sl(ord_), *sl(inv)))


def stable_certified(g: CSR, init: np.ndarray, count: Count,
                     stats: dict | None = None) -> tuple[np.ndarray, int]:
    """The stable counting refinement of g from init, run round by round with
    the same Pia kernels as `stable_counting` (`refine_counting`, `renumber`)
    and every step checked by a proved kernel:

    * round 0 and each later round by `check_fn`/`check_round`, so no two
      counting-bisimilar nodes are ever separated (`no_wrong_splits`);
    * the final blocks by `check_equitable`, so no two merged nodes differ,
      and by `check_fn` against the certificate's representatives.

    Together (`blocks_exact`) the blocks returned are exactly counting
    bisimilarity. Raises if any check rejects."""
    n = g.n
    init = np.ascontiguousarray(init, dtype=np.uint64)
    blk, k = renumber(init, count)
    if not check_fn(init, blk):
        raise RuntimeError("check_fn rejected the initial blocks")
    sgn = np.zeros(n, dtype=np.uint64)
    rounds = 0
    while True:
        count.steps += int(lib().refine_counting(U32(n), *sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn)))
        nblk, k2 = renumber(sgn, count)
        if not check_round(g, blk, sgn, nblk):
            raise RuntimeError(f"check_round rejected round {rounds}")
        rounds += 1
        blk = nblk
        if k2 == k:
            break
        k = k2
    count.refinements += 1
    csr, src, rep, pi, back = certificate(g, blk)
    if not lib().check_equitable(*sl(csr.off), *sl(csr.adj), *sl(src), *sl(rep),
                                 *sl(init), *sl(pi), *sl(back)):
        raise RuntimeError("check_equitable rejected the final blocks")
    if not check_fn(blk.astype(np.uint64), rep):
        raise RuntimeError("check_fn rejected the final blocks against the certificate")
    if stats is not None:
        stats["rounds"] = rounds
    return blk, int(k)


def certificate(g: CSR, blk: np.ndarray) -> tuple:
    """The untrusted certificate for `check_equitable`: the graph with each
    node's targets sorted, the edge owners, the colouring with each colour
    replaced by its least node, and the matching `pi` (with inverse `back`) of
    each node's edges onto its representative's, pairing them in order of the
    target's colour. If the colouring is not equitable the pairing is wrong
    somewhere and the check rejects it."""
    n = g.n
    off = g.off.astype(np.int64)
    deg = np.diff(off)
    src = np.repeat(np.arange(n, dtype=np.int64), deg)
    adj = g.adj[np.lexsort((g.adj, src))].astype(np.uint32)
    first = np.full(int(blk.max()) + 1 if n else 0, n, dtype=np.int64)
    np.minimum.at(first, blk.astype(np.int64), np.arange(n, dtype=np.int64))
    rep = first[blk.astype(np.int64)]
    # edges grouped by owner, then by the target's colour
    order = np.lexsort((rep[adj], src))
    m = adj.size
    pos = np.empty(m, dtype=np.int64)
    pos[order] = np.arange(m, dtype=np.int64)
    rank = pos - off[src]
    r = rep[src]
    j = off[r] + rank                       # the slot of r that edge e takes
    j = np.where(j < m, j, 0)
    pi = order[j] if m else j
    i = off[r] + (np.arange(m, dtype=np.int64) - off[src])   # slot of r for back[k]
    i = np.where(i < m, i, 0)
    e = off[src] + rank[i] if m else i
    e = np.where(e < m, e, 0)
    back = order[e] if m else e
    csr = CSR(n, g.off.copy(), adj)
    return (csr, src.astype(np.uint32), rep.astype(np.uint32),
            pi.astype(np.uint32), back.astype(np.uint32))


def certified(g: CSR, init: np.ndarray, blk: np.ndarray) -> bool:
    """Whether the Pia kernel `check_equitable`, whose acceptance is proved to
    imply its postconditions, accepts the colouring blk of g with labels init.
    By MetaGraph/KernelSpec.lean, acceptance means "same colour" is a counting
    bisimulation of g that respects init, so no two nodes it merges differ."""
    csr, src, rep, pi, back = certificate(g, blk)
    init = np.ascontiguousarray(init, dtype=np.uint64)
    return bool(lib().check_equitable(*sl(csr.off), *sl(csr.adj), *sl(src), *sl(rep),
                                      *sl(init), *sl(pi), *sl(back)))


def topo_order(g: CSR) -> np.ndarray | None:
    """Nodes sinks first (every successor before its node), or None if g has a
    cycle: the Pia kernels `transpose` and `topo_sinks_first` (Kahn's
    algorithm, proved within 3n + m iterations). The order is checked again
    by `rank_colours`, so it need not be trusted."""
    rev = P.transpose(g, P.Work(), "topo")
    order = np.zeros(g.n, dtype=np.uint32)
    deg = np.zeros(g.n, dtype=np.uint32)
    k = lib().topo_sinks_first(*sl(g.off), *sl(rev.off), *sl(rev.adj), *sl(order), *sl(deg))
    return order if k == g.n else None


def topo_order_py(g: CSR) -> np.ndarray | None:
    """The same order in numpy (kept as a cross-check for `topo_order`)."""
    n = g.n
    deg = np.diff(g.off.astype(np.int64))
    src = np.repeat(np.arange(n, dtype=np.int64), deg)
    pred_order = np.argsort(g.adj, kind="stable")
    poff = np.zeros(n + 1, dtype=np.int64)
    np.add.at(poff, g.adj.astype(np.int64) + 1, 1)
    poff = np.cumsum(poff)
    preds = src[pred_order]
    out = deg.copy()
    frontier = np.flatnonzero(out == 0)
    order = []
    while frontier.size:
        order.append(frontier)
        ps = np.concatenate([preds[poff[y]:poff[y + 1]] for y in frontier]) if frontier.size else frontier
        np.subtract.at(out, ps, 1)
        cand = np.unique(ps)
        frontier = cand[out[cand] == 0]
    order = np.concatenate(order) if order else np.zeros(0, np.int64)
    return order.astype(np.uint32) if order.size == n else None


def rank_colours(g: CSR, init: np.ndarray, order: np.ndarray) -> np.ndarray | None:
    """One pass of counting refinement on a DAG (#38), by the Pia kernel
    `rank_colours`; None if `order` is not a valid sinks-first order."""
    col = np.zeros(g.n, dtype=np.uint64)
    pos = np.zeros(g.n, dtype=np.uint32)
    init = np.ascontiguousarray(init, dtype=np.uint64)
    ok = lib().rank_colours(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(order)), *sl(init),
                            *sl(col), *sl(pos))
    return col if ok else None


def port_iso(g1: CSR, lab1: np.ndarray, r: int, g2: CSR, lab2: np.ndarray, s: int,
             certify: bool = True) -> np.ndarray | None:
    """Isomorphism of rooted graphs with ordered operands (#39): port p of a
    node is its p-th successor in CSR order. One parallel traversal from
    (r, s) by the Pia kernel `port_iso`; returns the map G -> H, or None. By
    `portIso_iff` (MetaGraph/Ports.lean) the traversal's map is the only
    candidate, so None is the right answer whenever it fails. With
    `certify`, a returned map is checked by `check_port_iso`, whose
    acceptance implies a port isomorphism (`portIso_of_cert`)."""
    n = g1.n
    if g2.n != n or g1.adj.size != g2.adj.size or n == 0:
        return None
    f = np.zeros(n, np.uint32)
    g = np.zeros(n, np.uint32)
    q = np.zeros(n, np.uint32)
    l1 = np.ascontiguousarray(lab1, dtype=np.uint64)
    l2 = np.ascontiguousarray(lab2, dtype=np.uint64)
    ok = lib().port_iso(*sl(g1.off), *sl(g1.adj), *sl(l1), *sl(g2.off), *sl(g2.adj), *sl(l2),
                        U32(r), U32(s), *sl(f), *sl(g), *sl(q))
    if not ok:
        return None
    if certify:
        src = np.repeat(np.arange(n, dtype=np.uint32), np.diff(g1.off.astype(np.int64)))
        if not lib().check_port_iso(*sl(g1.off), *sl(g1.adj), *sl(src), *sl(l1),
                                    *sl(g2.off), *sl(g2.adj), *sl(l2), *sl(f), *sl(g)):
            raise RuntimeError("port_iso returned a map that check_port_iso rejects")
    return f


def union(g1: CSR, g2: CSR) -> CSR:
    """The disjoint union, H's nodes shifted by g1.n."""
    off = np.concatenate([g1.off[:-1].astype(np.int64),
                          g2.off.astype(np.int64) + int(g1.off[-1])]).astype(np.uint32)
    adj = np.concatenate([g1.adj, g2.adj + np.uint32(g1.n)]).astype(np.uint32)
    return CSR(g1.n + g2.n, off, adj)


def invariant_keys(g1: CSR, lab1: np.ndarray, g2: CSR, lab2: np.ndarray) -> np.ndarray:
    """Keys that agree on counting bisimilar nodes of G and H, so every
    isomorphism preserves them (`key_invariant_of_countingBisimilar`): the
    one-pass colouring of the union (#38) when it is acyclic, else the stable
    colouring of the union."""
    u = union(g1, g2)
    lab = np.concatenate([lab1, lab2]).astype(np.uint64)
    order = topo_order(u)
    if order is not None:
        col = rank_colours(u, lab, order)
        if col is not None:
            return col
    blk, _ = stable(u, lab, Count())
    return blk.astype(np.uint64)


def canon(g: CSR, comm: np.ndarray, key: np.ndarray) -> tuple[CSR, int]:
    """Commutative operands sorted by key (Pia `canon_operands`), and its
    status: 0 done, 1 a tie, 2 malformed or too wide."""
    cadj = np.zeros(g.adj.size, dtype=np.uint32)
    st = lib().canon_operands(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(comm, np.uint8)),
                              *sl(np.ascontiguousarray(key, np.uint64)), *sl(cadj))
    return CSR(g.n, g.off, cadj), int(st)


def canon_py(g: CSR, comm: np.ndarray, key: np.ndarray) -> tuple[CSR, int]:
    """`canon` in numpy, for graphs with a commutative node wider than the
    64 operands the Pia kernel `canon_operands` sorts (#58). Not proved."""
    deg = np.diff(g.off.astype(np.int64))
    src = np.repeat(np.arange(g.n, dtype=np.int64), deg)
    sub = np.flatnonzero(np.asarray(comm)[src] != 0)
    k = key[g.adj[sub]]
    o = np.lexsort((k, src[sub]))
    cadj = g.adj.copy()
    cadj[sub] = g.adj[sub][o]
    ss, ks, ad = src[sub][o], k[o], cadj[sub]
    tie = bool(np.any((ss[1:] == ss[:-1]) & (ks[1:] == ks[:-1]) & (ad[1:] != ad[:-1])))
    return CSR(g.n, g.off, cadj), int(tie)


def _canon(g: CSR, comm: np.ndarray, key: np.ndarray) -> tuple[CSR, int]:
    c, st = canon(g, comm, key)
    if st == 2 and int(np.diff(g.off.astype(np.int64)).max(initial=0)) > 64 \
            and int(g.adj.max(initial=0)) < g.n:
        return canon_py(g, comm, key)
    return c, st


def gvn_normal_form(g: CSR, lab: np.ndarray, root: int) -> tuple[CSR, np.ndarray, int]:
    """Value numbering to a fixpoint on a DAG (#37): merge nodes with equal
    one-pass colours (#38), keep one representative per colour (its operand
    list, mapped to classes). Returns the quotient graph, its labels and the
    root's new index."""
    col = rank_colours(g, lab, topo_order(g))
    _, cls = np.unique(col, return_inverse=True)
    k = int(cls.max()) + 1
    rep = np.full(k, g.n, dtype=np.int64)
    np.minimum.at(rep, cls, np.arange(g.n))
    deg = np.diff(g.off.astype(np.int64))[rep]
    off = np.zeros(k + 1, dtype=np.int64)
    off[1:] = np.cumsum(deg)
    idx = np.repeat(g.off[rep].astype(np.int64) - off[:-1], deg) + np.arange(off[-1])
    adj = cls[g.adj[idx].astype(np.int64)]
    return CSR(k, off.astype(np.uint32), adj.astype(np.uint32)), lab[rep], int(cls[root])


def rank_colours_mixed(g: CSR, init: np.ndarray, comm: np.ndarray,
                       order: np.ndarray) -> np.ndarray | None:
    """Order-aware one-pass refinement (#45), by the Pia kernel
    `rank_colours_mixed`: operands in order at nodes with comm == 0, as a
    multiset elsewhere. None if `order` is not a sinks-first order."""
    col = np.zeros(g.n, dtype=np.uint64)
    pos = np.zeros(g.n, dtype=np.uint32)
    ok = lib().rank_colours_mixed(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(order)),
                                  *sl(np.ascontiguousarray(init, np.uint64)),
                                  *sl(np.ascontiguousarray(comm, np.uint8)), *sl(col), *sl(pos))
    return col if ok else None


def rank_users_ported(g: CSR, base: np.ndarray, comm: np.ndarray,
                      users_first: np.ndarray) -> np.ndarray | None:
    """Keys over users that see operand positions (#58), by the Pia kernel
    `rank_users_ported`: a node's key is a hash of its base key and the
    multiset of its uses, each the user's key, with the operand position
    when the user is ordered. Preserved by every mixed isomorphism
    (`key_invariant_of_portedDown`). None if some user comes after one of
    its operands in `users_first`."""
    col = np.zeros(g.n, dtype=np.uint64)
    acc = np.zeros(g.n, dtype=np.uint64)
    fin = np.zeros(g.n, dtype=np.uint8)
    ok = lib().rank_users_ported(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(users_first, np.uint32)),
                                 *sl(np.ascontiguousarray(base, np.uint64)),
                                 *sl(np.ascontiguousarray(comm, np.uint8)), *sl(col), *sl(acc), *sl(fin))
    return col if ok else None


def rank_users_ported_py(g: CSR, base, comm, users_first) -> np.ndarray:
    """Python reference for `rank_users_ported` (same hash, bit for bit)."""
    col = [0] * g.n
    acc = [0] * g.n
    for x in users_first.tolist():
        c = _mix((_mix((int(base[x]) + 1) & MASK) + _mix((acc[x] + 0x9E3779B97F4A7C15) & MASK)) & MASK)
        col[x] = c
        lo = int(g.off[x])
        for k in range(lo, int(g.off[x + 1])):
            y = int(g.adj[k])
            t = _mix((c + 1) & MASK)
            if not comm[x]:
                t = _mix((t + (k - lo) + 1) & MASK)
            acc[y] = (acc[y] + t) & MASK
    return np.array(col, dtype=np.uint64)


# Keys over users see operand positions (#58). False: the counting pass of #47.
PORTED_USERS = True


def mixed_keys(g1: CSR, lab1: np.ndarray, comm1: np.ndarray,
               g2: CSR, lab2: np.ndarray, comm2: np.ndarray, updown: int = 0) -> np.ndarray:
    """Keys every mixed isomorphism preserves: the order-aware colouring of
    the union (`key_invariant_of_mixedWellDefined`) when it is acyclic, else
    the stable counting colouring (`invariant_keys`).

    With `updown` rounds (#47), each round refines the keys by a pass over
    the users (the counting pass `rank_colours` on the transpose, invariant
    by `key_invariant_of_downWellDefined`), then by another order-aware pass
    with those keys as labels (`MixedIso.relabel`). With `PORTED_USERS` the
    pass over the users also sees which operand of an ordered user the node
    is (`rank_users_ported`, `key_invariant_of_portedDown`)."""
    u = union(g1, g2)
    lab = np.concatenate([lab1, lab2]).astype(np.uint64)
    order = topo_order(u)
    if order is not None:
        comm = np.concatenate([comm1, comm2]).astype(np.uint8)
        col = rank_colours_mixed(u, lab, comm, order)
        if col is not None:
            if updown:
                rev = P.transpose(u, P.Work(), "keys")
                back = np.ascontiguousarray(order[::-1])
                for _ in range(updown):
                    down = (rank_users_ported(u, col, comm, back) if PORTED_USERS
                            else rank_colours(rev, col, back))
                    col = rank_colours_mixed(u, down, comm, order)
            return col
    if ORDER_AWARE_CYCLES:
        return mixed_rounds(u, lab, np.concatenate([comm1, comm2]).astype(np.uint8))
    blk, _ = stable(u, lab, Count())
    return blk.astype(np.uint64)


ORDER_AWARE_CYCLES = True   # False: the counting colours of #42 on cyclic graphs (for comparison)
MASK = (1 << 64) - 1


def _mix(z: int) -> int:
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def refine_mixed_round(g: CSR, init: np.ndarray, comm: np.ndarray, cin: np.ndarray) -> np.ndarray:
    """One round of order-aware refinement (#49), by the Pia kernel
    `refine_mixed_round`: no topological order needed, so it works on
    cycles. Invariant by `key_invariant_round`."""
    cout = np.zeros(g.n, dtype=np.uint64)
    ok = lib().refine_mixed_round(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(comm, np.uint8)),
                                  *sl(np.ascontiguousarray(init, np.uint64)),
                                  *sl(np.ascontiguousarray(cin, np.uint64)), *sl(cout))
    if not ok:
        raise ValueError("malformed graph")
    return cout


def refine_mixed_round_py(g: CSR, init, comm, cin) -> np.ndarray:
    """Python reference for `refine_mixed_round` (same hash, bit for bit)."""
    out = np.zeros(g.n, dtype=np.uint64)
    for x in range(g.n):
        acc = 0
        for k in range(int(g.off[x]), int(g.off[x + 1])):
            h = _mix((int(cin[g.adj[k]]) + 1) & MASK)
            if comm[x]:
                acc = (acc + h) & MASK
            else:
                acc = _mix((_mix((acc + 0x2545F4914F6CDD1D) & MASK) + h) & MASK)
        out[x] = _mix((_mix((int(init[x]) + 1) & MASK) + _mix((acc + 0x9E3779B97F4A7C15) & MASK)) & MASK)
    return out


def mixed_rounds(g: CSR, lab: np.ndarray, comm: np.ndarray, rounds: list | None = None) -> np.ndarray:
    """Order-aware colours on any graph, cycles included (#49): rounds of
    `refine_mixed_round` from the constant colouring until the number of
    colours stops growing. Each round refines the last, so that is the
    stable partition."""
    col = np.zeros(g.n, dtype=np.uint64)
    count = 0
    for k in range(g.n + 1):
        col = refine_mixed_round(g, lab, comm, col)
        c = np.unique(col).size
        if c == count:
            break
        count = c
    if rounds is not None:
        rounds.append(k + 1)
    return col


def find_tie(c: CSR, comm: np.ndarray, key: np.ndarray) -> int | None:
    """A tied operand of the canonical form `c` (Pia `find_tie`), or None."""
    x = int(lib().find_tie(*sl(c.off), *sl(c.adj), *sl(np.ascontiguousarray(comm, np.uint8)),
                           *sl(np.ascontiguousarray(key, np.uint64))))
    return None if x == 0xFFFFFFFF else x


def twins(g: CSR, rev: CSR, comm: np.ndarray, lab: np.ndarray, x: int, y: int) -> bool:
    """x and y are twins (Pia `twins`): swapping them is an automorphism
    (`twinSwap`, MetaGraph/Twins.lean)."""
    return bool(lib().twins(*sl(g.off), *sl(g.adj), *sl(rev.off), *sl(rev.adj),
                            *sl(np.ascontiguousarray(comm, np.uint8)),
                            *sl(np.ascontiguousarray(lab, np.uint64)), U32(x), U32(y)))


def twins_py(g: CSR, comm, lab, x: int, y: int) -> bool:
    """Python reference for `twins`, straight from the Lean definition."""
    ops = lambda p: g.adj[g.off[p]:g.off[p + 1]].tolist()
    if x == y or lab[x] != lab[y] or ops(x) != ops(y):
        return False
    for p in range(g.n):
        o = ops(p)
        if comm[p]:
            if o.count(x) != o.count(y):
                return False
        elif x in o or y in o:
            return False
    return True


def tied_operand(g: CSR, comm: np.ndarray, key: np.ndarray) -> int | None:
    """Python reference for `find_tie`: a node that is one of two distinct
    operands with equal keys of some commutative node, or None."""
    deg = np.diff(g.off.astype(np.int64))
    src = np.repeat(np.arange(g.n, dtype=np.int64), deg)
    keep = comm[src].astype(bool)
    src, tgt = src[keep], g.adj[keep].astype(np.int64)
    if src.size < 2:
        return None
    k = key[tgt]
    o = np.lexsort((tgt, k, src))
    src, tgt, k = src[o], tgt[o], k[o]
    bad = (src[1:] == src[:-1]) & (k[1:] == k[:-1]) & (tgt[1:] != tgt[:-1])
    hit = np.flatnonzero(bad)
    return int(tgt[hit[0]]) if hit.size else None


MARK_SHIFT = 56   # labels must stay below 2**56: marks use the bits above


def _mixed(g1, lab1, comm1, r, g2, lab2, comm2, s, depth, max_marks, stats):
    if stats.get("passes", 0) >= stats["budget"]:
        return "tie", None
    stats["passes"] = stats.get("passes", 0) + 1
    stats["marks"] = max(stats.get("marks", 0), depth)
    key = mixed_keys(g1, lab1, comm1, g2, lab2, comm2)
    k1, k2 = key[: g1.n], key[g1.n:]
    if k1[r] != k2[s]:
        return "not", None
    c1, st1 = _canon(g1, comm1, k1)
    c2, st2 = _canon(g2, comm2, k2)
    if st1 == 2 or st2 == 2:
        raise ValueError("malformed graph or a commutative node with more than 64 operands")
    if st2 == 1 and depth == 0:
        stats["tied_up"] = True
    if st2 == 1 and stats["updown"]:             # sharper keys: look at the users too (#47)
        key = mixed_keys(g1, lab1, comm1, g2, lab2, comm2, updown=stats["updown"])
        k1, k2 = key[: g1.n], key[g1.n:]
        if k1[r] != k2[s]:
            return "not", None
        c1, st1 = _canon(g1, comm1, k1)
        c2, st2 = _canon(g2, comm2, k2)
    if st2 == 0:
        for g, c in ((g1, c1), (g2, c2)):        # the canonical form permutes operands only
            src = np.repeat(np.arange(g.n, dtype=np.uint64),
                            np.diff(g.off.astype(np.int64))) << np.uint64(32)
            if not np.array_equal(np.sort(src | g.adj), np.sort(src | c.adj)):
                raise RuntimeError("canon_operands changed an operand multiset")
        f = port_iso(c1, lab1, r, c2, lab2, s)
        return ("iso", f) if f is not None else ("not", None)
    if depth >= max_marks:
        return "tie", None
    # Individualise (`mixedIso_iff_mark`): mark a tied operand b of H, then
    # try each a of G with b's key, marked alike.
    b = find_tie(c2, comm2, k2)
    tag = np.uint64(depth + 1) << np.uint64(MARK_SHIFT)
    l2 = lab2.copy()
    l2[b] |= tag
    tie = False
    failed = []
    for a in np.flatnonzero(k1 == k2[b]):
        if stats["passes"] >= stats["budget"]:
            return "tie", None
        # a twin of a failed candidate fails too (`mark_of_automorphism`, `twinSwap`)
        if stats["twins"] and failed:
            if "rev1" not in stats:
                stats["rev1"] = P.transpose(g1, P.Work(), "twins")
            if any(twins(g1, stats["rev1"], comm1, lab1, x, int(a)) for x in failed[-4:]):
                stats["skipped"] = stats.get("skipped", 0) + 1
                continue
        stats["tries"] = stats.get("tries", 0) + 1
        l1 = lab1.copy()
        l1[a] |= tag
        v, f = _mixed(g1, l1, comm1, r, g2, l2, comm2, s, depth + 1, max_marks, stats)
        if v == "iso":
            return v, f
        tie |= v == "tie"
        if v == "not":
            failed.append(int(a))
    return ("tie", None) if tie else ("not", None)


def mixed_iso(g1: CSR, lab1: np.ndarray, r: int, g2: CSR, lab2: np.ndarray, s: int,
              comm_labels, max_marks: int = 8, max_passes: int = 64,
              updown: int = 1, twin_prune: bool = True,
              stats: dict | None = None) -> tuple[str, np.ndarray | None]:
    """Rooted isomorphism with mixed operands (#42, #45). Nodes whose label is
    in `comm_labels` take their operands as a multiset, the others in order.

    Keys are order-aware (`rank_colours_mixed`), so `sub x y` and `sub y x`
    differ. On a tie the keys are refined by `updown` rounds over the users
    (#47). When a commutative node of H still has two distinct operands
    with equal keys, one of them is individualised (`mixedIso_iff_mark`) and
    the search recurses, up to `max_marks` deep and `max_passes` passes in
    all. Returns ("iso", f), ("not", None), or ("tie", None) if a limit was
    reached. The search is exponential in the worst case; on a value-numbered
    graph (#37) there are no ties and it makes one pass. `stats`
    collects the passes, the candidates tried and the deepest mark used."""
    if g1.n != g2.n or g1.adj.size != g2.adj.size:
        return "not", None
    lab1 = np.ascontiguousarray(lab1, dtype=np.uint64)
    lab2 = np.ascontiguousarray(lab2, dtype=np.uint64)
    if max(int(lab1.max(initial=0)), int(lab2.max(initial=0))) >> MARK_SHIFT:
        raise ValueError("labels must be below 2**56")
    cs = np.array(sorted(comm_labels), dtype=np.uint64)
    comm1 = np.isin(lab1, cs).astype(np.uint8)
    comm2 = np.isin(lab2, cs).astype(np.uint8)
    stats = stats if stats is not None else {}
    stats["budget"] = max_passes
    stats["updown"] = updown
    stats["twins"] = twin_prune
    return _mixed(g1, lab1, comm1, r, g2, lab2, comm2, s, 0, max_marks, stats)


# ---- Local canonicalisation (MetaGraph/LocalCanon.lean) ----

def mirror_rule(g: CSR, lab: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """A local canonicaliser: an odd label is the mirror image of the even
    label below it (`gt x y` is `lt y x`), so its canonical form has the
    even label and the operands reversed (`mirrorCanon`). Returns the
    canonical position of every operand and the canonical labels."""
    deg = np.diff(g.off.astype(np.int64))
    src = np.repeat(np.arange(g.n), deg)
    j = np.arange(g.adj.size) - g.off[src].astype(np.int64)
    odd = (lab[src] & np.uint64(1)).astype(bool)
    slot = np.where(odd, deg[src] - 1 - j, j).astype(np.uint32)
    return slot, (lab & ~np.uint64(1)).astype(np.uint64)


def canon_rank(g: CSR, slot: np.ndarray, clab: np.ndarray,
               order: np.ndarray) -> tuple[CSR, np.ndarray] | None:
    """Canonicalise and key in one pass (Pia `canon_rank`, proved within
    3n + 3m iterations): the canonical graph and the ordered keys, or None
    if `slot` or `order` is invalid."""
    cadj = np.zeros(g.adj.size, dtype=np.uint32)
    col = np.zeros(g.n, dtype=np.uint64)
    pos = np.zeros(g.n, dtype=np.uint32)
    ok = lib().canon_rank(*sl(g.off), *sl(g.adj), *sl(np.ascontiguousarray(slot, np.uint32)),
                          *sl(np.ascontiguousarray(clab, np.uint64)),
                          *sl(np.ascontiguousarray(order)), *sl(cadj), *sl(col), *sl(pos))
    return (CSR(g.n, g.off, cadj), col) if ok else None


def canon_rank_py(g: CSR, slot, clab, order) -> tuple[CSR, np.ndarray]:
    """Python reference for `canon_rank` (same hash, bit for bit)."""
    cadj = np.zeros(g.adj.size, dtype=np.uint32)
    col = np.zeros(g.n, dtype=np.uint64)
    for x in order.tolist():
        lo, hi = int(g.off[x]), int(g.off[x + 1])
        for k in range(lo, hi):
            cadj[lo + int(slot[k])] = g.adj[k]
        acc = 0
        for k in range(lo, hi):
            h = _mix((int(col[cadj[k]]) + 1) & MASK)
            acc = _mix((_mix((acc + 0x2545F4914F6CDD1D) & MASK) + h) & MASK)
        col[x] = _mix((_mix((int(clab[x]) + 1) & MASK) + _mix((acc + 0x9E3779B97F4A7C15) & MASK)) & MASK)
    return CSR(g.n, g.off, cadj), col


def local_iso(g1: CSR, lab1: np.ndarray, r: int, g2: CSR, lab2: np.ndarray, s: int,
              rule=mirror_rule) -> np.ndarray | None:
    """Rooted isomorphism up to a local canonicaliser `rule`, on DAGs
    (`nfIso_iff_traversal`): one fused pass per graph (`canon_rank`), a
    comparison of the root keys, then the certified traversal `port_iso`
    of the canonical forms. No sorting, no ties, no search. Returns the map
    or None."""
    if g1.n != g2.n or g1.adj.size != g2.adj.size:
        return None
    out = []
    for g, lab in ((g1, lab1), (g2, lab2)):
        order = topo_order(g)
        if order is None:
            raise ValueError("local_iso needs acyclic graphs")
        slot, clab = rule(g, np.ascontiguousarray(lab, np.uint64))
        res = canon_rank(g, slot, clab, order)
        if res is None:
            raise ValueError("the rule did not give a permutation of each operand list")
        out.append((res[0], clab, res[1]))
    (c1, cl1, k1), (c2, cl2, k2) = out
    if k1[r] != k2[s]:                       # the roots are not even equivalent
        return None
    return port_iso(c1, cl1, r, c2, cl2, s)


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


# --- Layered assembly (`MetaGraph/Layered.lean`, issue #22) -----------------

def edges(g: CSR) -> tuple[np.ndarray, np.ndarray]:
    """The edge list (source, target) of g."""
    m = int(g.off[g.n])
    src = np.repeat(np.arange(g.n, dtype=np.int64), np.diff(g.off.astype(np.int64)))
    return src, g.adj[:m].astype(np.int64)


def bfs_layers(g: CSR, sources: np.ndarray) -> np.ndarray:
    """`dist G P`: each node's distance along edges from the mask `sources`,
    or -1 where none is reachable (Lean's `sInf ∅ = 0` there, which the
    class then rejects through `zero`)."""
    d = np.full(g.n, -1, dtype=np.int64)
    d[sources] = 0
    frontier = np.flatnonzero(sources)
    lvl = 0
    while frontier.size:
        lvl += 1
        nxt = []
        for a in frontier:
            for b in g.adj[g.off[a] : g.off[a + 1]]:
                if d[b] < 0:
                    d[b] = lvl
                    nxt.append(b)
        frontier = np.array(nxt, dtype=np.int64)
    return d


def layered_bad(g: CSR, d: np.ndarray) -> np.ndarray:
    """The nodes at which one side's conditions of `LayeredAfter` /
    `LayeredAssemblable` fail, for layering d (layer 0 = the matched or
    pinned nodes, -1 = unreachable):
    * `zero`/`reach`: unreachable nodes;
    * `parent`: a node outside layer 0 with two parents in the layer below;
    * `edge`: the source of an edge that goes neither down one layer, nor
      into layer 0, nor back up to a node one layer above.
    Empty iff the conditions hold."""
    bad = d < 0
    src, dst = edges(g)
    down = d[dst] == d[src] + 1
    parents = np.bincount(dst[down], minlength=g.n)
    bad |= (d > 0) & (parents > 1)
    ok = down | (d[dst] == 0)
    back = (~ok) & (d[src] == d[dst] + 1)
    if back.any():
        key = np.sort(src * g.n + dst)
        rev = dst[back] * g.n + src[back]
        pos = np.searchsorted(key, rev)
        hit = (pos < key.size) & (key[np.minimum(pos, key.size - 1)] == rev)
        ok[np.flatnonzero(back)[hit]] = True
    bad[src[~ok]] = True
    return bad


def layered_side(g: CSR, zero: np.ndarray) -> tuple[bool, np.ndarray]:
    """`layered_bad` and `bfs_layers` in one call of the Pia kernel
    `layered_side`: whether one side's conditions hold with layer 0 = the
    mask `zero`, and the layers (-1 where unreachable)."""
    key = ("layered", g.n)
    if key not in _ws:
        _ws[key] = (np.zeros(g.n, np.uint32), np.zeros(g.n, np.uint32), np.zeros(g.n, np.uint32),
                    np.zeros(1, np.uint64))
    dist, par, queue, stats = _ws[key]
    z = np.ascontiguousarray(zero, dtype=np.uint8)
    ok = bool(lib().layered_side(U32(g.n), *sl(g.off), *sl(g.adj), *sl(z), *sl(dist), *sl(par),
                                 *sl(queue), *sl(stats)))
    d = dist.astype(np.int64)
    d[dist == np.iinfo(np.uint32).max] = -1
    return ok, d


def pinned_layers(g: CSR, labels: np.ndarray, tuple_nodes: list[int], count: Count,
                  offset: int | None = None) -> tuple[bool, np.ndarray]:
    """`layer G κ as`: distance from the pinned nodes (singleton cells of the
    stable refinement of G with the tuple individualised), with whether
    G's side of the conditions holds."""
    off = offset if offset is not None else len(tuple_nodes) + 1
    blk, k = stable(g, colouring(labels, tuple_nodes, off), count)
    return layered_side(g, np.bincount(blk, minlength=k)[blk] == 1)


def layered_witness(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """A tuple after which G is `LayeredAfter`: the greedy search below, or
    else the `IR_k` witness, which `DiscreteAfter.layeredAfter` says is one."""
    w = layered_greedy(g, labels, kmax, count)
    if w is None:
        w = witness(g, labels, kmax, count)
    return w


def layered_greedy(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """Greedy search for a tuple after which G is `LayeredAfter`. While some
    condition fails, individualise a node of the *smallest* cell among the
    nodes where it fails: in an undirected tree with nothing pinned, that is
    the centre's cell, of size 1 or 2."""
    offset = kmax + 1
    chosen: list[int] = []
    while True:
        blk, k = stable(g, colouring(labels, chosen, offset), count)
        sizes = np.bincount(blk, minlength=k)
        ok, d = layered_side(g, sizes[blk] == 1)
        if ok:
            return chosen
        bad = layered_bad(g, d)
        if len(chosen) == kmax:
            return None
        cand = np.flatnonzero(bad & (sizes[blk] > 1))
        if cand.size == 0:  # every failing node is pinned: no tuple helps
            return None
        c = blk[cand]
        small = c[np.argmin(sizes[c])]
        chosen.append(int(cand[c == small][0]))


def decide_layered(g: CSR, h: CSR, lg: np.ndarray, lh: np.ndarray, as_: list[int],
                   count: Count) -> bool:
    """`iso_iff_exists_layered`: if G is layered after as, G ≅ H iff some
    tuple bs makes `LayeredAssemblable` hold for counting bisimilarity of
    `layeredRel`. H's layers come from H and bs alone. Candidates bs are
    pruned by plain individualisation (necessary for an isomorphism)."""
    n1, n2 = g.n, h.n
    if n1 != n2:
        return False
    s = P.sum_csr(g, h)
    ids = P.dense_ids(np.concatenate([lg, lh])).astype(np.uint64)
    lg2, lh2 = ids[:n1], ids[n1:]
    offset = np.uint64(len(as_) + 1)
    okg, dg = pinned_layers(g, lg2, as_, count)
    if not okg:
        raise ValueError("G is not layered after as")

    def colours(lab: np.ndarray, bs: list[int]) -> np.ndarray:
        c = lab * offset
        for i, (a, b) in enumerate(zip(as_, bs)):
            c[a] += np.uint64(i + 1)
            c[n1 + b] += np.uint64(i + 1)
        return stable(s, c, count)[0]

    def leaf(bs: list[int]) -> bool:
        okh, dh = pinned_layers(h, lh2, bs, count)
        if not okh:
            return False
        d = np.concatenate([dg, dh])
        if not (d[:n1] >= 0).all():
            return False
        lab = P.dense_ids(ids * np.uint64(n1 + n2 + 1) + d.astype(np.uint64)).astype(np.uint64)
        blk = colours(lab, bs)
        m = int(blk.max()) + 1
        left = np.bincount(blk[:n1], minlength=m)
        right = np.bincount(blk[n1:], minlength=m)
        pair = (left == 1) & (right == 1)
        return bool(pair[blk[:n1][d[:n1] == 0]].all() and pair[blk[n1:][d[n1:] == 0]].all())

    def search(bs: list[int]) -> bool:
        blk = colours(ids, bs)
        m = int(blk.max()) + 1
        left = np.bincount(blk[:n1], minlength=m)
        right = np.bincount(blk[n1:], minlength=m)
        if (left != right).any():
            return False
        if len(bs) == len(as_):
            return leaf(bs)
        a = as_[len(bs)]
        for b in np.flatnonzero(blk[n1:] == blk[a]):
            if search(bs + [int(b)]):
                return True
        return False

    return search([])


# --- Rooted layers (`MetaGraph/Rooted.lean`): layers from the tuple itself ---

def rooted_witness(g: CSR, labels: np.ndarray, kmax: int, count: Count) -> list[int] | None:
    """A tuple at which G is `RootedLayered` (layers = distance from the
    tuple). Start from a node of the smallest refinement cell (for a tree,
    the centre's cell; `SimpleGraph.IsTree.rootedLayered` says any node
    works), then add a node where the conditions fail, from the smallest
    cell, until they hold."""
    blk, k = stable(g, colouring(labels, [], kmax + 1), count)
    sizes = np.bincount(blk, minlength=k)
    chosen = [int(np.argmin(sizes[blk]))]
    while True:
        z = np.zeros(g.n, np.uint8)
        z[chosen] = 1
        ok, d = layered_side(g, z)
        if ok:
            return chosen
        if len(chosen) == kmax:
            return None
        bad = layered_bad(g, d)
        bad[chosen] = False
        cand = np.flatnonzero(bad)
        if cand.size == 0:
            return None
        chosen.append(int(cand[np.argmin(sizes[blk[cand]])]))


def decide_rooted(g: CSR, h: CSR, lg: np.ndarray, lh: np.ndarray, as_: list[int],
                  count: Count) -> bool:
    """`iso_iff_exists_rooted` (for trees, `tree_iso_iff`): G ≅ H iff some
    tuple bs makes `LayeredAssemblable` hold for counting bisimilarity of
    `rootedRel`, with each side's layers measured from its own tuple.
    Candidates bs are pruned by plain individualisation, which an
    isomorphism always passes (`iso_iff_exists_individualise`)."""
    n1, n2 = g.n, h.n
    if n1 != n2:
        return False
    s = P.sum_csr(g, h)
    ids = P.dense_ids(np.concatenate([lg, lh])).astype(np.uint64)
    offset = np.uint64(len(as_) + 1)
    zg = np.zeros(n1, np.uint8)
    zg[as_] = 1
    okg, dg = layered_side(g, zg)
    if not okg:
        raise ValueError("G is not rooted-layered at as")

    def colours(lab: np.ndarray, bs: list[int]) -> np.ndarray:
        c = lab * offset
        for i, (a, b) in enumerate(zip(as_, bs)):
            c[a] += np.uint64(i + 1)
            c[n1 + b] += np.uint64(i + 1)
        return stable(s, c, count)[0]

    def leaf(bs: list[int]) -> bool:
        zh = np.zeros(n2, np.uint8)
        zh[bs] = 1
        okh, dh = layered_side(h, zh)
        if not okh:
            return False
        d = np.concatenate([dg, dh]).astype(np.uint64)
        lab = P.dense_ids(ids * np.uint64(n1 + n2 + 1) + d).astype(np.uint64)
        blk = colours(lab, bs)
        m = int(blk.max()) + 1
        left = np.bincount(blk[:n1], minlength=m)
        right = np.bincount(blk[n1:], minlength=m)
        pair = (left == 1) & (right == 1)
        return bool(pair[blk[as_]].all() and pair[blk[n1 + np.array(bs)]].all())

    def search(bs: list[int]) -> bool:
        blk = colours(ids, bs)
        m = int(blk.max()) + 1
        if (np.bincount(blk[:n1], minlength=m) != np.bincount(blk[n1:], minlength=m)).any():
            return False
        if len(bs) == len(as_):
            return leaf(bs)
        a = as_[len(bs)]
        for b in np.flatnonzero(blk[n1:] == blk[a]):
            if search(bs + [int(b)]):
                return True
        return False

    return search([])
