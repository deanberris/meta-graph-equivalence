"""Check of rooted isomorphism with ordered operands (#39,
MetaGraph/Ports.lean and PortSpec.lean).

Port p of a node is its p-th successor in CSR order. On small random rooted
port graphs (cyclic or not, every node reachable from the root),
`ir.port_iso` (the Pia traversal, certified by `check_port_iso`) must agree
with brute force over all permutations fixing the roots. Pairs that are port
bisimilar but not isomorphic (sharing differs) are counted: they show why the
bijection check in the traversal is needed. Then timing on large DAGs.
"""

import itertools
import time

import numpy as np

import ir
from pia_bisim import CSR


def random_rooted(rng, n, acyclic):
    """Every node reachable from 0: a random spanning tree plus extra ports."""
    succ = [[] for _ in range(n)]
    for x in range(1, n):
        succ[int(rng.integers(0, x))].append(x)
    for _ in range(int(rng.integers(0, 2 * n))):
        a = int(rng.integers(0, n))
        b = int(rng.integers(a + 1, n)) if acyclic and a < n - 1 else int(rng.integers(0, n))
        if acyclic and b <= a:
            continue
        succ[a].append(b)
    for s in succ:
        rng.shuffle(s)                      # port order is arbitrary but fixed
    return succ


def relabel(succ, lab, perm):
    n = len(succ)
    inv = np.argsort(perm)
    return [[int(perm[y]) for y in succ[inv[x]]] for x in range(n)], lab[inv]


def brute(s1, l1, s2, l2):
    n = len(s1)
    if len(s2) != n:
        return False
    for rest in itertools.permutations(range(1, n)):
        p = (0,) + rest
        if all(l1[x] == l2[p[x]] and s2[p[x]] == [p[y] for y in s1[x]] for x in range(n)):
            return True
    return False


def port_bisimilar(s1, l1, s2, l2):
    """The pair closure from the roots is consistent (Ports.portBisimilar_iff)."""
    seen, todo = {(0, 0)}, [(0, 0)]
    while todo:
        u, v = todo.pop()
        if l1[u] != l2[v] or len(s1[u]) != len(s2[v]):
            return False
        for a, b in zip(s1[u], s2[v]):
            if (a, b) not in seen:
                seen.add((a, b))
                todo.append((a, b))
    return True


def perturb(rng, succ, lab):
    succ = [list(s) for s in succ]
    lab = lab.copy()
    kind = int(rng.integers(0, 3))
    if kind == 0:                           # swap two operands of a node
        xs = [x for x in range(len(succ)) if len(succ[x]) >= 2]
        if xs:
            x = xs[int(rng.integers(0, len(xs)))]
            succ[x][0], succ[x][1] = succ[x][1], succ[x][0]
    elif kind == 1:                         # change a label
        lab[int(rng.integers(0, len(lab)))] ^= 1
    else:                                   # redirect one operand
        xs = [x for x in range(len(succ)) if succ[x]]
        if xs:
            x = xs[int(rng.integers(0, len(xs)))]
            succ[x][int(rng.integers(0, len(succ[x])))] = int(rng.integers(0, len(succ)))
    return succ, lab


def main():
    rng = np.random.default_rng(39)
    agree = iso_count = bisim_not_iso = 0
    for t in range(1500):
        n = int(rng.integers(1, 8))
        s1 = random_rooted(rng, n, acyclic=bool(t % 2))
        l1 = rng.integers(0, 2, n).astype(np.uint64)
        perm = np.concatenate([[0], 1 + rng.permutation(n - 1)]).astype(np.int64)
        s2, l2 = relabel(s1, l1, perm)
        if t % 3:
            s2, l2 = perturb(rng, s2, l2)
        g1, g2 = CSR.of_lists(s1), CSR.of_lists(s2)
        got = ir.port_iso(g1, l1, 0, g2, l2, 0) is not None
        want = brute(s1, l1, s2, l2)
        assert got == want, (t, got, want)
        agree += 1
        iso_count += want
        bisim_not_iso += (not want) and port_bisimilar(s1, l1, s2, l2)
    print(f"ok: {agree} rooted port-graph pairs, port_iso == brute force "
          f"({iso_count} isomorphic; {bisim_not_iso} port bisimilar but not isomorphic)")

    for n in (100_000, 1_000_000):
        succ = random_rooted(rng, n, acyclic=True)
        lab = rng.integers(0, 16, n).astype(np.uint64)
        perm = np.concatenate([[0], 1 + rng.permutation(n - 1)]).astype(np.int64)
        s2, l2 = relabel(succ, lab, perm)
        g1, g2 = CSR.of_lists(succ), CSR.of_lists(s2)
        t0 = time.perf_counter()
        f = ir.port_iso(g1, lab, 0, g2, l2, 0, certify=False)
        t1 = time.perf_counter()
        f2 = ir.port_iso(g1, lab, 0, g2, l2, 0, certify=True)
        t2 = time.perf_counter()
        assert f is not None and np.array_equal(f.astype(np.int64), perm)
        s3, l3 = perturb(rng, s2, l2)
        t3 = time.perf_counter()
        bad = ir.port_iso(g1, lab, 0, CSR.of_lists(s3), l3, 0)
        t4 = time.perf_counter()
        print(f"n={n} m={g1.adj.size}: traversal {1000 * (t1 - t0):.1f} ms, "
              f"with certificate {1000 * (t2 - t1):.1f} ms; perturbed copy "
              f"{'rejected' if bad is None else 'accepted'} ({1000 * (t4 - t3):.1f} ms)")
    print("OK")


if __name__ == "__main__":
    main()
