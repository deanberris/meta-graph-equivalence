"""Check of rooted isomorphism with mixed operands (#42, #45;
MetaGraph/Mixed.lean, MetaGraph/MixedTies.lean).

Labels 0 and 1 are commutative operations (operands as a multiset); 2 and 3
are ordered. On small random rooted graphs, `ir.mixed_iso` (order-aware keys,
the Pia kernel `canon_operands`, the certified traversal `port_iso`, and
individualisation on a tie) must agree with brute force. The number of marks
each pair needed is counted, and the old keys without marks are run alongside
to count the ties #45 resolves. Then timing on a large DAG.
"""

import itertools
import time

import numpy as np

import ir
from pia_bisim import CSR
from test_ports import random_rooted

COMM = {0, 1}


def brute(s1, l1, s2, l2):
    n = len(s1)
    if len(s2) != n:
        return False
    for rest in itertools.permutations(range(1, n)):
        p = (0,) + rest
        ok = True
        for x in range(n):
            mapped = [p[y] for y in s1[x]]
            if l1[x] != l2[p[x]]:
                ok = False
            elif int(l1[x]) in COMM:
                ok = sorted(mapped) == sorted(s2[p[x]])
            else:
                ok = mapped == s2[p[x]]
            if not ok:
                break
        if ok:
            return True
    return False


def copy(rng, succ, lab):
    """An isomorphic copy: relabel nodes (root kept) and shuffle commutative operands."""
    n = len(succ)
    perm = np.concatenate([[0], 1 + rng.permutation(n - 1)]).astype(np.int64)
    inv = np.argsort(perm)
    s2 = [[int(perm[y]) for y in succ[inv[x]]] for x in range(n)]
    l2 = lab[inv]
    for x in range(n):
        if int(l2[x]) in COMM:
            rng.shuffle(s2[x])
    return s2, l2


def perturb(rng, succ, lab):
    succ = [list(s) for s in succ]
    lab = lab.copy()
    xs = [x for x in range(len(succ)) if len(succ[x]) >= 2 and int(lab[x]) not in COMM]
    kind = int(rng.integers(0, 3))
    if kind == 0 and xs:                    # swap operands of an ordered node
        x = xs[int(rng.integers(0, len(xs)))]
        succ[x][0], succ[x][1] = succ[x][1], succ[x][0]
    elif kind == 1:                         # flip a node between commutative and ordered
        x = int(rng.integers(0, len(lab)))
        lab[x] = (lab[x] + 2) % 4
    else:                                   # redirect one operand
        ys = [x for x in range(len(succ)) if succ[x]]
        if ys:
            x = ys[int(rng.integers(0, len(ys)))]
            succ[x][int(rng.integers(0, len(succ[x])))] = int(rng.integers(0, len(succ)))
    return succ, lab


def unshare(rng, succ, lab, k):
    """Clone k random non-root nodes and move some of their uses to the
    clone: distinct nodes that compute the same value, as when common
    subexpressions are merged only within a block."""
    succ = [list(s) for s in succ]
    lab = list(lab)
    for _ in range(k):
        x = int(rng.integers(1, len(succ)))
        succ.append(list(succ[x]))
        lab.append(lab[x])
        uses = [(p, i) for p in range(len(succ) - 1) for i, y in enumerate(succ[p]) if y == x]
        for p, i in uses:
            if rng.integers(0, 2):
                succ[p][i] = len(succ) - 1
    return succ, np.array(lab, dtype=np.uint64)


def reachable(succ, lab):
    """Drop nodes the root does not reach (root stays node 0)."""
    seen, stack = {0: 0}, [0]
    while stack:
        for y in succ[stack.pop()]:
            if y not in seen:
                seen[y] = len(seen)
                stack.append(y)
    inv = sorted(seen, key=seen.get)
    return [[seen[y] for y in succ[x]] for x in inv], lab[inv]


def unshared(rng):
    """Medium DAGs with duplicated values: too big for brute force, but a
    shuffled copy must be found isomorphic (the map is certified), and a
    perturbed copy must agree whichever keys are used."""
    out = {}
    for updown in (0, 1):
        r2 = np.random.default_rng(7)
        res = {"iso": 0, "not": 0, "tie": 0}
        hist, tries, back, passes = {}, 0, 0, 0
        for t in range(300):
            n = int(r2.integers(20, 120))
            s1 = random_rooted(r2, n, acyclic=True)
            l1 = r2.integers(0, 4, n).astype(np.uint64)
            s1, l1 = reachable(*unshare(r2, s1, l1, n // 3))
            s2, l2 = copy(r2, s1, l1)
            if t % 4 == 0:
                s2, l2 = perturb(r2, s2, l2)
            st = {}
            v, _ = ir.mixed_iso(CSR.of_lists(s1), l1, 0, CSR.of_lists(s2), l2, 0, COMM,
                                max_marks=64, max_passes=4000, updown=updown, stats=st)
            if t % 4:
                assert v == "iso", (t, v, updown)
            res[v] += 1
            m = st.get("marks", 0)
            hist[m] = hist.get(m, 0) + 1
            tries += st.get("tries", 0)
            passes += st["passes"]
            back += v == "iso" and st.get("tries", 0) > m
        print(f"  unshared DAGs (20-160 nodes, a third of the values duplicated), keys over "
              f"users {'on' if updown else 'off'}: {res}; marks needed: "
              f"{dict(sorted(hist.items()))}; candidates tried: {tries}; passes: {passes}; "
              f"isomorphic pairs that backtracked: {back}")
        out[updown] = res
    assert out[0] == out[1]


def main():
    rng = np.random.default_rng(42)
    stats = {"iso": 0, "not": 0, "tie": 0}
    marks = {}
    marks0 = {}
    old_ties = 0
    tries = 0
    for t in range(2000):
        n = int(rng.integers(1, 8))
        s1 = random_rooted(rng, n, acyclic=bool(t % 2))
        l1 = rng.integers(0, 4, n).astype(np.uint64)
        s2, l2 = copy(rng, s1, l1)
        if t % 3:
            s2, l2 = perturb(rng, s2, l2)
        g1, g2 = CSR.of_lists(s1), CSR.of_lists(s2)
        st = {}
        verdict, f = ir.mixed_iso(g1, l1, 0, g2, l2, 0, COMM, stats=st)
        stats[verdict] += 1
        marks[st.get("marks", 0)] = marks.get(st.get("marks", 0), 0) + 1
        tries += st.get("tries", 0)
        old_ties += st.get("tied_up", False)
        if verdict != "tie":
            assert (verdict == "iso") == brute(s1, l1, s2, l2), (t, verdict)
        # the search without the keys over users must give the same answer
        st0 = {}
        v0, _ = ir.mixed_iso(g1, l1, 0, g2, l2, 0, COMM, updown=0, stats=st0)
        assert v0 == verdict, (t, v0, verdict)
        marks0[st0.get("marks", 0)] = marks0.get(st0.get("marks", 0), 0) + 1
    print(f"ok: 2000 rooted mixed pairs agree with brute force: {stats}")
    print(f"  ties with order-aware keys alone: {old_ties}; pairs by marks needed, "
          f"keys over users off: {dict(sorted(marks0.items()))}, on: {dict(sorted(marks.items()))}; "
          f"candidates tried: {tries}")
    unshared(rng)

    n = 1_000_000
    succ = random_rooted(rng, n, acyclic=True)
    lab = rng.integers(0, 4, n).astype(np.uint64)
    g0 = CSR.of_lists(succ)
    rs, rl = copy(rng, succ, lab)
    st = {}
    t0 = time.perf_counter()
    verdict, _ = ir.mixed_iso(g0, lab, 0, CSR.of_lists(rs), rl, 0, COMM, max_passes=4, stats=st)
    t1 = time.perf_counter()
    print(f"raw random DAG, n={n}: {verdict} after {st['passes']} passes in "
          f"{t1 - t0:.1f} s (many distinct but identical leaves: value-number first)")
    # value numbering first (#37): no two distinct nodes are counting bisimilar
    q, ql, qr = ir.gvn_normal_form(g0, lab, 0)
    qs = [q.adj[q.off[x]:q.off[x + 1]].tolist() for x in range(q.n)]
    # put the root first, as `copy` keeps node 0 in place
    sw = np.arange(q.n)
    sw[[0, qr]] = sw[[qr, 0]]
    qs = [[int(sw[y]) for y in qs[sw[x]]] for x in range(q.n)]
    ql = ql[sw]
    reach = ir.port_iso(CSR.of_lists(qs), ql, 0, CSR.of_lists(qs), ql, 0) is not None
    s2, l2 = copy(rng, qs, ql)
    g1, g2 = CSR.of_lists(qs), CSR.of_lists(s2)
    t0 = time.perf_counter()
    verdict, f = ir.mixed_iso(g1, ql, 0, g2, l2, 0, COMM)
    t1 = time.perf_counter()
    s3, l3 = perturb(rng, s2, l2)
    v3, _ = ir.mixed_iso(g1, ql, 0, CSR.of_lists(s3), l3, 0, COMM)
    print(f"GVN normal form, n={q.n} m={g1.adj.size} (all reachable: {reach}): "
          f"{verdict} in {1000 * (t1 - t0):.0f} ms (keys, canonical form, traversal "
          f"and certificate); perturbed copy: {v3}")
    print("OK")


if __name__ == "__main__":
    main()
