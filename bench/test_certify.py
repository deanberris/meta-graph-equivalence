"""Check of the result checker `check_equitable` (#8, MetaGraph/KernelSpec.lean).

1. Every stable colouring `ir.stable` returns is accepted (no false alarms).
2. On colourings made coarser by merging two colours, or by a random
   relabelling, the checker accepts exactly when a brute-force test finds the
   colouring equitable and label-respecting: it never accepts a wrong merge.
3. Timing of the check on a large 3-regular graph.
"""

import time

import networkx as nx
import numpy as np

import ir
from pia_bisim import CSR


def equitable(succ, lab, b):
    n = len(succ)
    first = {}
    for x in range(n):
        first.setdefault(int(b[x]), x)
    for x in range(n):
        r = first[int(b[x])]
        if lab[x] != lab[r] or sorted(b[succ[x]]) != sorted(b[succ[r]]):
            return False
    return True


def main():
    rng = np.random.default_rng(8)
    stable_ok = merged = merged_acc = random_acc = 0
    trials = 600
    for t in range(trials):
        n = int(rng.integers(1, 40))
        if t % 2:
            G = nx.gnp_random_graph(n, float(rng.uniform(0.05, 0.5)), seed=t)
        else:
            G = nx.gnp_random_graph(n, float(rng.uniform(0.05, 0.3)), seed=t, directed=True)
        succ = [sorted(G.successors(v)) if G.is_directed() else sorted(G[v]) for v in range(n)]
        g = CSR.of_lists(succ)
        lab = rng.integers(0, 3, n).astype(np.uint64)
        blk, k = ir.stable(g, lab, ir.Count())
        assert ir.certified(g, lab, blk), t
        stable_ok += 1
        cands = []
        if k >= 2:
            b2 = blk.copy()
            i, j = rng.choice(k, 2, replace=False)
            b2[b2 == i] = j
            cands.append(b2)
        cands.append(rng.integers(0, max(1, k), n).astype(np.uint32))
        for c in cands:
            want = equitable(succ, lab, c)
            got = ir.certified(g, lab, c)
            assert got == want, (t, got, want)
            merged += 1
            merged_acc += got
    print(f"stable colourings accepted: {stable_ok}/{trials}")
    print(f"perturbed colourings: {merged}, accepted {merged_acc}, all agree with brute force")
    G = nx.random_regular_graph(3, 200_000, seed=1)
    n = G.number_of_nodes()
    g = CSR.of_lists([sorted(G[v]) for v in range(n)])
    lab = np.zeros(n, np.uint64)
    t0 = time.perf_counter()
    blk, _ = ir.stable(g, lab, ir.Count())
    t1 = time.perf_counter()
    assert ir.certified(g, lab, blk)
    t2 = time.perf_counter()
    print(f"3-regular n={n}: refine {t1 - t0:.3f}s, certificate + check {t2 - t1:.3f}s")
    # The kernel check alone, without building the certificate in numpy.
    csr, src, rep, pi, back = ir.certificate(g, blk)
    init = np.ascontiguousarray(lab, dtype=np.uint64)
    sl = ir.sl
    t3 = time.perf_counter()
    ok = ir.lib().check_equitable(*sl(csr.off), *sl(csr.adj), *sl(src), *sl(rep),
                                  *sl(init), *sl(pi), *sl(back))
    t4 = time.perf_counter()
    assert ok
    print(f"check_equitable alone, {len(csr.adj)} edge slots: {(t4 - t3) * 1e3:.1f} ms")
    print("OK")


if __name__ == "__main__":
    main()
