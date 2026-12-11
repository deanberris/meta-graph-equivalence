"""Check of one-pass rank refinement on DAGs (#38, MetaGraph/RankRefinement.lean).

1. On random labelled DAGs, the colouring of the Pia kernel `rank_colours`
   induces the same partition as the stable counting refinement
   (`ir.stable`), i.e. counting bisimilarity, and `check_equitable` accepts it.
2. Invalid orders (not a permutation, or a successor after its node) are
   rejected.
3. The Pia topological order (`topo_sinks_first`) is a valid sinks-first
   order on every DAG, and None once a cycle is added.
4. Timing against the fixpoint iteration on large and on deep DAGs: one pass
   costs O(n + m) whatever the depth, the fixpoint O((n + m) * rounds).
"""

import time

import numpy as np

import ir
from pia_bisim import CSR


def random_dag(rng, n, p_edge, depth_bias=False):
    """Edges only from higher to lower index, so index order is sinks first."""
    succ = []
    for x in range(n):
        if x == 0:
            succ.append([])
            continue
        k = rng.binomial(min(x, 8), p_edge)
        lo = max(0, x - 3) if depth_bias else 0
        succ.append(sorted(set(int(y) for y in rng.integers(lo, x, size=k))))
    return succ


def same_partition(a, b):
    _, ia = np.unique(a, return_inverse=True)
    _, ib = np.unique(b, return_inverse=True)
    pairs = set(zip(ia.tolist(), ib.tolist()))
    return len(pairs) == ia.max() + 1 == ib.max() + 1 if a.size else True


def main():
    rng = np.random.default_rng(38)
    for t in range(800):
        n = int(rng.integers(1, 60))
        succ = random_dag(rng, n, float(rng.uniform(0.1, 0.6)), depth_bias=bool(t % 2))
        perm = rng.permutation(n)            # relabel so index order is not the topo order
        inv = np.argsort(perm)
        succ = [sorted(int(perm[y]) for y in succ[inv[x]]) for x in range(n)]
        g = CSR.of_lists(succ)
        lab = rng.integers(0, 3, n).astype(np.uint64)
        order = ir.topo_order(g)
        assert order is not None
        pos = np.empty(n, np.int64)
        pos[order] = np.arange(n)
        assert all(pos[y] < pos[x] for x in range(n) for y in succ[x]), t
        if n >= 2:                           # add a back edge: now cyclic
            x = int(order[-1])
            y = int(order[0])
            cyc = [list(s) for s in succ]
            cyc[y] = sorted(set(cyc[y]) | {x}) if x != y else cyc[y]
            if x != y and ir.topo_order_py(CSR.of_lists(cyc)) is None:
                assert ir.topo_order(CSR.of_lists(cyc)) is None, t
        col = ir.rank_colours(g, lab, order)
        assert col is not None, t
        blk, _ = ir.stable(g, lab, ir.Count())
        assert same_partition(col, blk), t
        _, ids = np.unique(col, return_inverse=True)
        assert ir.certified(g, lab, ids.astype(np.uint32)), t
        if n >= 2 and g.adj.size:
            assert ir.rank_colours(g, lab, order[::-1].copy()) is None, t   # sources first
            bad = order.copy()
            bad[0] = bad[1]
            assert ir.rank_colours(g, lab, bad) is None, t                  # not a permutation
    print("ok: 800 random DAGs: Pia topological order valid (and None on cycles), "
          "one pass == stable counting refinement, certified")

    for name, n, deep in [("random DAG", 1_000_000, False), ("deep DAG", 200_000, True)]:
        succ = random_dag(rng, n, 0.4, depth_bias=deep)
        g = CSR.of_lists(succ)
        lab = rng.integers(0, 4, n).astype(np.uint64)
        tp = time.perf_counter()
        ir.topo_order_py(g)
        t0 = time.perf_counter()
        order = ir.topo_order(g)
        t1 = time.perf_counter()
        col = ir.rank_colours(g, lab, order)
        t2 = time.perf_counter()
        c = ir.Count()
        blk, _ = ir.stable(g, lab, c)
        t3 = time.perf_counter()
        assert same_partition(col, blk)
        print(f"{name}: n={n} m={g.adj.size}: topo order {1000 * (t1 - t0):.1f} ms "
              f"(numpy {1000 * (t0 - tp):.0f} ms), "
              f"one pass {1000 * (t2 - t1):.1f} ms, fixpoint {1000 * (t3 - t2):.1f} ms "
              f"({c.steps} steps), same partition")
    print("OK")


if __name__ == "__main__":
    main()
