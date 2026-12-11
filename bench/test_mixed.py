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


def references(g1, l1, g2, l2, refs):
    """The Pia kernels of the search against their Python references."""
    c1 = np.isin(l1, list(COMM)).astype(np.uint8)
    c2 = np.isin(l2, list(COMM)).astype(np.uint8)
    u = ir.union(g1, g2)
    lab = np.concatenate([l1, l2]).astype(np.uint64)
    comm = np.concatenate([c1, c2])
    col = np.zeros(u.n, dtype=np.uint64)
    for _ in range(3):                       # refine_mixed_round: bit for bit
        nxt = ir.refine_mixed_round(u, lab, comm, col)
        assert np.array_equal(nxt, ir.refine_mixed_round_py(u, lab, comm, col))
        col = nxt
        refs["rounds"] += 1
    key = ir.mixed_keys(g1, l1, c1, g2, l2, c2)[g1.n:]
    c, st = ir.canon(g2, c2, key)            # find_tie: a tie exists iff the reference finds one
    b, b0 = ir.find_tie(c, c2, key), ir.tied_operand(g2, c2, key)
    assert (b is None) == (b0 is None) == (st != 1)
    if b is not None:
        ops = lambda p: g2.adj[g2.off[p]:g2.off[p + 1]].tolist()
        assert any(c2[p] and b in ops(p) and any(y != b and key[y] == key[b] for y in ops(p))
                   for p in range(g2.n))
        refs["ties"] += 1
    rev = ir.P.transpose(g1, ir.P.Work(), "t")
    for x in range(g1.n):                    # twins: every pair
        for y in range(g1.n):
            tw = ir.twins(g1, rev, c1, l1, x, y)
            assert tw == ir.twins_py(g1, c1, l1, x, y), (x, y)
            refs["twin pairs"] += 1
            refs["twins"] += tw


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
    out = []
    for updown, tw in ((0, False), (0, True), (1, False), (1, True)):
        r2 = np.random.default_rng(7)
        res = {"iso": 0, "not": 0, "tie": 0}
        hist, tries, back, passes, skipped = {}, 0, 0, 0, 0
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
                                max_marks=64, max_passes=4000, updown=updown, twin_prune=tw,
                                stats=st)
            if t % 4:
                assert v == "iso", (t, v, updown)
            res[v] += 1
            m = st.get("marks", 0)
            hist[m] = hist.get(m, 0) + 1
            tries += st.get("tries", 0)
            skipped += st.get("skipped", 0)
            passes += st["passes"]
            back += v == "iso" and st.get("tries", 0) > m
        print(f"  unshared DAGs, keys over users {'on' if updown else 'off'}, twin pruning "
              f"{'on' if tw else 'off'}: {res}; marks needed: {dict(sorted(hist.items()))}; "
              f"candidates tried: {tries}, skipped as twins: {skipped}; passes: {passes}; "
              f"isomorphic pairs that backtracked: {back}")
        out.append(res)
    assert all(o == out[0] for o in out)


def encode(nv, edges):
    """An undirected graph as a commutative DAG: root -> one node per edge
    -> its two endpoints. Isomorphic graphs give isomorphic DAGs and back
    (for graphs with no isolated vertex)."""
    succ = [[1 + nv + i for i in range(len(edges))]] + [[] for _ in range(nv)]
    succ += [[1 + u, 1 + v] for u, v in edges]
    return succ, np.zeros(len(succ), dtype=np.uint64)


def symmetric(rng):
    """Highly symmetric inputs, where keys cannot split anything: the ladder
    above 'one pass'. The rook's graph and the Shrikhande graph are both
    strongly regular with parameters (16, 6, 2, 2) and not isomorphic."""
    z4 = [(a, b) for a in range(4) for b in range(4)]
    idx = {v: i for i, v in enumerate(z4)}
    rook = [(idx[u], idx[v]) for u in z4 for v in z4 if u < v and (u[0] == v[0] or u[1] == v[1])]
    diff = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    shri = [(idx[u], idx[v]) for u in z4 for v in z4
            if u < v and ((u[0] - v[0]) % 4, (u[1] - v[1]) % 4) in diff]
    cyc = [(i, (i + 1) % 12) for i in range(12)]
    two6 = [(i, (i + 1) % 6) for i in range(6)] + [(6 + i, 6 + (i + 1) % 6) for i in range(6)]
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] \
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]

    def shuffled(nv, edges):
        p = rng.permutation(nv)
        e = [(int(p[u]), int(p[v])) for u, v in edges]
        return [e[i] for i in rng.permutation(len(e))]

    cases = [("12-cycle vs shuffled copy", 12, cyc, shuffled(12, cyc), "iso"),
             ("12-cycle vs two 6-cycles", 12, cyc, two6, "not"),
             ("Petersen vs shuffled copy", 10, pet, shuffled(10, pet), "iso"),
             ("rook 4x4 vs shuffled copy", 16, rook, shuffled(16, rook), "iso"),
             ("Shrikhande vs shuffled copy", 16, shri, shuffled(16, shri), "iso"),
             ("rook 4x4 vs Shrikhande", 16, rook, shri, "not")]
    for name, nv, e1, e2, want in cases:
        s1, l1 = encode(nv, e1)
        s2, l2 = encode(nv, e2)
        st = {}
        v, _ = ir.mixed_iso(CSR.of_lists(s1), l1, 0, CSR.of_lists(s2), l2, 0, COMM,
                            max_marks=64, max_passes=200_000, stats=st)
        assert v == want, (name, v)
        print(f"  {name}: {v}; marks {st.get('marks', 0)}, candidates tried "
              f"{st.get('tries', 0)}, skipped as twins {st.get('skipped', 0)}, passes {st['passes']}")


def main():
    rng = np.random.default_rng(42)
    stats = {"iso": 0, "not": 0, "tie": 0}
    marks = {}
    marks0 = {}
    refs = {"rounds": 0, "ties": 0, "twin pairs": 0, "twins": 0}
    cyc = {"counting": 0, "order-aware": 0}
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
        references(g1, l1, g2, l2, refs)
        if t % 2 == 0:                       # cyclic graphs allowed: compare the two kinds of key
            cyc["order-aware"] += st.get("tied_up", False)
            ir.ORDER_AWARE_CYCLES = False
            stc = {}
            vc, _ = ir.mixed_iso(g1, l1, 0, g2, l2, 0, COMM, stats=stc)
            ir.ORDER_AWARE_CYCLES = True
            assert vc == verdict, (t, vc, verdict)
            cyc["counting"] += stc.get("tied_up", False)
        # the search without the keys over users must give the same answer
        st0 = {}
        v0, _ = ir.mixed_iso(g1, l1, 0, g2, l2, 0, COMM, updown=0, stats=st0)
        assert v0 == verdict, (t, v0, verdict)
        marks0[st0.get("marks", 0)] = marks0.get(st0.get("marks", 0), 0) + 1
    print(f"ok: 2000 rooted mixed pairs agree with brute force: {stats}")
    print(f"  ties with order-aware keys alone: {old_ties}; pairs by marks needed, "
          f"keys over users off: {dict(sorted(marks0.items()))}, on: {dict(sorted(marks.items()))}; "
          f"candidates tried: {tries}")
    print(f"  Pia kernels against the Python references: {refs}")
    print(f"  ties on the 1000 pairs that may have cycles, by key: {cyc}")
    unshared(rng)
    symmetric(rng)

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
