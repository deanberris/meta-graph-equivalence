"""Check of the round checkers `check_fn` and `check_round` (#33,
MetaGraph/RoundSpec.lean) and of the certified driver `ir.stable_certified`.

1. On random graphs the certified run is accepted at every step and returns
   the same blocks as the one-call kernel `stable_counting`; the blocks are
   also compared with a brute-force counting refinement on exact multisets.
2. The signatures the checker accepts are those of a Python reference of the
   same hash, bit for bit.
3. Wrong inputs are rejected: a changed signature, new blocks that split two
   nodes with the same signature, and a witness that is not a sorted
   permutation. A merge of two new blocks is accepted, as it should be: the
   round check only rules out wrong splits; wrong merges are caught by
   `check_equitable` at the end.
4. Timing on a large 3-regular graph and on a large random DAG.
"""

import time

import networkx as nx
import numpy as np

import ir
from pia_bisim import CSR, U32, lib, sl


def brute(succ, lab):
    """Counting refinement on exact multisets, to the fixpoint."""
    n = len(succ)
    ids = {}
    c = [ids.setdefault(int(v), len(ids)) for v in lab]
    while True:
        ids = {}
        d = [ids.setdefault((c[x], tuple(sorted(c[y] for y in succ[x]))), len(ids)) for x in range(n)]
        if len(set(d)) == len(set(c)):
            return d
        c = d


def same_partition(a, b):
    m1, m2 = {}, {}
    return all(m1.setdefault(int(x), int(y)) == int(y) and m2.setdefault(int(y), int(x)) == int(x)
               for x, y in zip(a, b))


def sig_py(g, blk):
    """Python reference for the signature `check_round` checks."""
    out = np.zeros(g.n, np.uint64)
    for x in range(g.n):
        acc = 0
        for k in range(int(g.off[x]), int(g.off[x + 1])):
            acc = (acc + ir._mix((int(blk[g.adj[k]]) + 1) & ir.MASK)) & ir.MASK
        out[x] = ir._mix((ir._mix(int(blk[x]) + 1) + ir._mix((acc + 0x9E3779B97F4A7C15) & ir.MASK)) & ir.MASK)
    return out


def main():
    rng = np.random.default_rng(33)
    trials = 600
    rounds = sig_bad = split_bad = perm_bad = sort_bad = merges = 0
    for t in range(trials):
        n = int(rng.integers(1, 40))
        if t % 2:
            G = nx.gnp_random_graph(n, float(rng.uniform(0.05, 0.5)), seed=t)
        else:
            G = nx.gnp_random_graph(n, float(rng.uniform(0.05, 0.3)), seed=t, directed=True)
        succ = [sorted(G.successors(v)) if G.is_directed() else sorted(G[v]) for v in range(n)]
        g = CSR.of_lists(succ)
        lab = rng.integers(0, 3, n).astype(np.uint64)
        want, k = ir.stable(g, lab, ir.Count())
        st = {}
        got, k2 = ir.stable_certified(g, lab, ir.Count(), st)
        assert k == k2 and np.array_equal(got, want), t
        assert same_partition(got, brute(succ, lab)), t
        rounds += st["rounds"]

        # one round from the label blocks, then perturbations of it
        blk, _ = ir.renumber(lab, ir.Count())
        sgn = np.zeros(n, np.uint64)
        lib().refine_counting(U32(n), *sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn))
        assert np.array_equal(sgn, sig_py(g, blk)), t
        nblk, kk = ir.renumber(sgn, ir.Count())
        assert ir.check_round(g, blk, sgn, nblk), t
        x = int(rng.integers(0, n))
        s2 = sgn.copy()
        s2[x] ^= np.uint64(1)
        n2, _ = ir.renumber(s2, ir.Count())
        assert not ir.check_round(g, blk, s2, n2), t
        sig_bad += 1
        same = [y for y in range(n) if y != x and sgn[y] == sgn[x]]
        if same:
            n3 = nblk.copy()
            n3[x] = kk
            assert not ir.check_round(g, blk, sgn, n3), t
            split_bad += 1
        if kk >= 2:
            n4 = nblk.copy()
            n4[n4 == 1] = 0
            assert ir.check_round(g, blk, sgn, n4), t
            merges += 1
        ord_, inv = ir._order(sgn)
        if n >= 2:
            o2 = ord_.copy()
            o2[0] = o2[1]
            assert not lib().check_round(*sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn), *sl(nblk),
                                         *sl(o2), *sl(inv)), t
            perm_bad += 1
        if len(set(sgn.tolist())) >= 2:
            o3 = ord_[::-1].copy()
            i3 = np.empty(n, np.uint32)
            i3[o3] = np.arange(n, dtype=np.uint32)
            assert not lib().check_round(*sl(g.off), *sl(g.adj), *sl(blk), *sl(sgn), *sl(nblk),
                                         *sl(o3), *sl(i3)), t
            sort_bad += 1
    print(f"certified runs accepted: {trials}/{trials}, {rounds} rounds; blocks equal stable_counting's "
          "and the brute-force partition")
    print(f"rejected: {sig_bad} changed signatures, {split_bad} wrong splits, "
          f"{perm_bad} non-permutations, {sort_bad} unsorted witnesses; accepted {merges} merges")

    G = nx.random_regular_graph(3, 200_000, seed=1)
    n = G.number_of_nodes()
    g = CSR.of_lists([sorted(G[v]) for v in range(n)])
    lab = (np.arange(n) % 7 == 0).astype(np.uint64)
    timing("3-regular, one node in seven labelled", g, lab)

    n = 300_000
    succ = [[] for _ in range(n)]
    for x in range(1, n):
        succ[x] = sorted(set(int(y) for y in rng.integers(max(0, x - 50), x, 2)))
    lab = rng.integers(0, 4, n).astype(np.uint64)
    timing("random DAG", CSR.of_lists(succ), lab)
    print("OK")


def timing(name, g, lab):
    t0 = time.perf_counter()
    want, k = ir.stable(g, lab, ir.Count())
    t1 = time.perf_counter()
    st = {}
    got, _ = ir.stable_certified(g, lab, ir.Count(), st)
    t2 = time.perf_counter()
    assert np.array_equal(got, want)
    print(f"{name}: n={g.n}, m={g.adj.size}, {k} blocks, {st['rounds']} rounds: "
          f"stable_counting {t1 - t0:.3f}s, certified run {t2 - t1:.3f}s")


if __name__ == "__main__":
    main()
