"""Check of isomorphism up to a local canonicaliser (MetaGraph/LocalCanon.lean).

Labels come in mirror pairs (2k, 2k+1): the odd one is the even one with its
operands reversed, as `gt x y` is `lt y x`. `ir.local_iso` canonicalises and
keys each graph in one pass (the Pia kernel `canon_rank`), compares the root
keys, and runs the certified traversal. On small random rooted DAGs it must
agree with brute force, and the kernel must match its Python reference bit
for bit. Then timing on a large DAG.
"""

import itertools
import time

import numpy as np

import ir
from pia_bisim import CSR
from test_ports import random_rooted


def canonical(succ, lab):
    return ([list(reversed(s)) if int(l) & 1 else list(s) for s, l in zip(succ, lab)],
            [int(l) & ~1 for l in lab])


def brute(s1, l1, s2, l2):
    n = len(s1)
    if len(s2) != n:
        return False
    (c1, k1), (c2, k2) = canonical(s1, l1), canonical(s2, l2)
    for rest in itertools.permutations(range(1, n)):
        p = (0,) + rest
        if all(k1[x] == k2[p[x]] and [p[y] for y in c1[x]] == c2[p[x]] for x in range(n)):
            return True
    return False


def copy(rng, succ, lab):
    """An equivalent copy: renumber the nodes (root kept) and replace random
    instructions by their mirror image."""
    n = len(succ)
    perm = np.concatenate([[0], 1 + rng.permutation(n - 1)]).astype(np.int64)
    inv = np.argsort(perm)
    s2 = [[int(perm[y]) for y in succ[inv[x]]] for x in range(n)]
    l2 = lab[inv].copy()
    for x in range(n):
        if rng.integers(0, 2):
            s2[x].reverse()
            l2[x] ^= np.uint64(1)
    return s2, l2


def perturb(rng, succ, lab):
    succ = [list(s) for s in succ]
    lab = lab.copy()
    kind = int(rng.integers(0, 3))
    xs = [x for x in range(len(succ)) if len(succ[x]) >= 2]
    if kind == 0 and xs:                    # reverse operands without changing the label
        succ[xs[int(rng.integers(0, len(xs)))]].reverse()
    elif kind == 1:                         # a label from another mirror pair
        x = int(rng.integers(0, len(lab)))
        lab[x] = (lab[x] + np.uint64(2)) % np.uint64(6)
    else:                                   # redirect one operand to a later node
        ys = [x for x in range(len(succ) - 1) if succ[x]]
        if ys:
            x = ys[int(rng.integers(0, len(ys)))]
            succ[x][int(rng.integers(0, len(succ[x])))] = int(rng.integers(x + 1, len(succ)))
    return succ, lab


def main():
    rng = np.random.default_rng(11)
    stats = {"iso": 0, "not": 0}
    for t in range(2000):
        n = int(rng.integers(1, 8))
        s1 = random_rooted(rng, n, acyclic=True)
        l1 = rng.integers(0, 6, n).astype(np.uint64)
        s2, l2 = copy(rng, s1, l1)
        if t % 3:
            s3, l3 = perturb(rng, s2, l2)
            if ir.topo_order(CSR.of_lists(s3)) is not None:   # keep it acyclic
                s2, l2 = s3, l3
        g1, g2 = CSR.of_lists(s1), CSR.of_lists(s2)
        f = ir.local_iso(g1, l1, 0, g2, l2, 0)
        assert (f is not None) == brute(s1, l1, s2, l2), t
        stats["iso" if f is not None else "not"] += 1
        # the kernel against its Python reference, and against the ordered kernel of #45
        slot, clab = ir.mirror_rule(g1, l1)
        order = ir.topo_order(g1)
        c, col = ir.canon_rank(g1, slot, clab, order)
        cp, colp = ir.canon_rank_py(g1, slot, clab, order)
        assert np.array_equal(c.adj, cp.adj) and np.array_equal(col, colp)
        assert c.adj.tolist() == [y for s in canonical(s1, l1)[0] for y in s]
        assert np.array_equal(col, ir.rank_colours_mixed(c, clab, np.zeros(n, np.uint8), order))
        bad = slot.copy()                    # a slot list that is not a permutation is rejected
        if bad.size >= 2 and g1.off[1] >= 2:
            bad[0] = bad[1]
            assert ir.canon_rank(g1, bad, clab, order) is None
    print(f"ok: 2000 rooted pairs agree with brute force: {stats}; "
          f"canon_rank matches its Python reference bit for bit")

    n = 1_000_000
    succ = random_rooted(rng, n, acyclic=True)
    lab = rng.integers(0, 6, n).astype(np.uint64)
    s2, l2 = copy(rng, succ, lab)
    g1, g2 = CSR.of_lists(succ), CSR.of_lists(s2)
    t0 = time.perf_counter()
    order = ir.topo_order(g1)
    t1 = time.perf_counter()
    slot, clab = ir.mirror_rule(g1, lab)
    t2 = time.perf_counter()
    ir.canon_rank(g1, slot, clab, order)
    t3 = time.perf_counter()
    f = ir.local_iso(g1, lab, 0, g2, l2, 0)
    t4 = time.perf_counter()
    s3 = [list(x) for x in s2]
    x = next(x for x in range(n) if len(s3[x]) >= 2 and s3[x][0] != s3[x][-1])
    s3[x].reverse()                          # operands reversed, label kept
    f3 = ir.local_iso(g1, lab, 0, CSR.of_lists(s3), l2, 0)
    print(f"n={n} m={g1.adj.size}: topological order {1000 * (t1 - t0):.0f} ms, rule (numpy) "
          f"{1000 * (t2 - t1):.0f} ms, canon_rank {1000 * (t3 - t2):.0f} ms; whole check of an "
          f"equivalent copy {1000 * (t4 - t3):.0f} ms -> {'iso' if f is not None else 'not'}; "
          f"perturbed copy -> {'iso' if f3 is not None else 'not'}")
    print("OK")


if __name__ == "__main__":
    main()
