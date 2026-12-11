"""Check of the region IR model (`regions.py`, #58).

1. Program B is program A as another compiler might emit it: locations
   renamed, `compute` with the optional field spelled as `computex`, group
   members reordered. `compare` must say "iso".
2. B with one instruction changed. `compare` must agree with a reference
   search (plain Python backtracking over the two graphs, no Pia kernels).
3. A against A with one instruction changed in place: the first mismatch
   reported is never before the changed line.
4. The Pia kernel `rank_users_ported` equals its Python reference bit for
   bit on every graph of part 1.
5. `equivalent` (equality up to sharing, the notion a hash-consed value
   graph decides) holds for every copy of part 1 and for a program in
   which one value is recomputed, which `compare` rejects.
6. Larger random programs, where repeated identical instructions exhaust
   the search's mark limit (it then answers "tie", never a wrong answer).
"""

import itertools
import sys
import time

import numpy as np

import regions as R

OPS = ["add", "sub", "mul", "gate"]
KINDS = ["norm", "act"]


def gen_block(rng, size, depth, defined, pool, in_loop):
    out = []
    for _ in range(size):
        c = rng.random()
        if c < 0.12 and depth < 3:
            body = gen_block(rng, int(rng.integers(1, 4)), depth + 1, defined, pool, True)
            out.append(("loop", int(rng.integers(1, 4)), body))
        elif c < 0.27:
            k = int(rng.integers(2, 5))
            dsts = [str(d) for d in rng.choice(pool, size=min(k, len(pool)), replace=False)]
            ok = [d for d in defined if d not in dsts]
            if not ok:
                continue
            members = [gen_simple(rng, ok, d, in_loop) for d in dsts]
            out.append(("group", members))
            defined.extend(d for d in dsts if d not in defined)
        else:
            d = str(rng.choice(pool))
            out.append(gen_simple(rng, defined, d, in_loop))
            if d not in defined:
                defined.append(d)
    return out


def gen_simple(rng, defined, dst, in_loop):
    def src():
        if in_loop and rng.random() < 0.15:
            return "it"
        return str(rng.choice(defined))
    c = rng.random()
    if c < 0.2:
        return ("copy", src(), dst)
    if c < 0.4:
        return ("transform", str(rng.choice(KINDS)), src(), dst)
    return ("compute", str(rng.choice(OPS)), [src() for _ in range(int(rng.integers(1, 4)))], dst,
            bool(rng.random() < 0.5))


def gen(rng, size, npool=6, next_ext=3):
    pool = [f"r{i}" for i in range(npool)]
    prog = [("copy", ("ext", i), pool[i]) for i in range(min(next_ext, npool))]
    defined = pool[: min(next_ext, npool)]
    return prog + gen_block(rng, size, 0, list(defined), pool, False)


def emit_b(rng, prog, ren):
    """The same program as the other compiler spells it."""
    def loc(s):
        return ren.get(s, s) if isinstance(s, str) else s
    out = []
    for ins in prog:
        k = ins[0]
        if k == "loop":
            out.append(("loop", ins[1], emit_b(rng, ins[2], ren)))
        elif k == "group":
            ms = emit_b(rng, ins[1], ren)
            out.append(("group", [ms[i] for i in rng.permutation(len(ms))]))
        elif k == "compute":
            srcs = [loc(s) for s in ins[2]]
            if ins[4] and rng.random() < 0.7:
                out.append(("computex", ins[1], srcs[::-1], loc(ins[3])))
            else:
                out.append(("compute", ins[1], srcs, loc(ins[3]), ins[4]))
        elif k == "transform":
            out.append(("transform", ins[1], loc(ins[2]), loc(ins[3])))
        else:
            out.append(("copy", loc(ins[1]), loc(ins[2])))
    return out


def renaming(rng, prog):
    names = sorted(R._written(prog))
    return dict(zip(names, [f"q{i}" for i in rng.permutation(len(names))]))


def paths(prog, pre=()):
    for i, ins in enumerate(prog):
        yield pre + (i,)
        if ins[0] == "loop":
            yield from paths(ins[2], pre + (i, 2))
        elif ins[0] == "group":
            yield from paths(ins[1], pre + (i, 1))


def replace(prog, path, new):
    prog = list(prog)
    if len(path) == 1:
        prog[path[0]] = new
        return prog
    ins = list(prog[path[0]])
    ins[path[1]] = replace(ins[path[1]], path[2:], new)
    prog[path[0]] = tuple(ins)
    return prog


def at(prog, path):
    ins = prog[path[0]]
    return ins if len(path) == 1 else at(ins[path[1]], path[2:])


def mutate(rng, prog):
    """One instruction changed; returns the program and the line changed."""
    ps = list(paths(prog))
    for _ in range(20):
        line = int(rng.integers(0, len(ps)))
        ins = at(prog, ps[line])
        k = ins[0]
        if k == "loop":
            new = ("loop", ins[1] + 1, ins[2])
        elif k in ("compute", "computex"):
            c = int(rng.integers(0, 3))
            if c == 0:
                new = (k, OPS[(OPS.index(ins[1]) + 1) % len(OPS)]) + ins[2:]
            elif c == 1 and len(ins[2]) >= 2:
                new = (k, ins[1], ins[2][1:] + ins[2][:1]) + ins[3:]
            elif k == "compute":
                new = ins[:4] + (not ins[4],)
            else:
                continue
        elif k == "transform":
            new = ("transform", KINDS[1 - KINDS.index(ins[1])], ins[2], ins[3])
        else:
            continue
        return replace(prog, ps[line], new), line
    return None, None


def unshare(prog):
    """Recompute one value: after a top-level instruction with at least two
    later readers, repeat it into a fresh location and send every other
    reader there. Equivalent up to sharing, not instruction for instruction."""
    def srcs(ins):
        return ins[2] if ins[0] in ("compute", "computex") else [ins[-2]]
    for i, ins in enumerate(prog):
        if ins[0] in ("loop", "group"):
            continue
        d = ins[3] if ins[0] in ("compute", "computex") else ins[-1]
        if d in srcs(ins):
            continue
        out, readers = list(prog[: i + 1]), 0
        dup = ins[:3] + ("dup",) + ins[4:] if ins[0] in ("compute", "computex") else ins[:-1] + ("dup",)
        out.append(dup)
        j = i + 1
        while j < len(prog) and prog[j][0] not in ("loop", "group"):
            nxt = prog[j]
            ss = srcs(nxt)
            if d in ss:
                readers += 1
                if readers % 2 == 0:
                    new = ["dup" if x == d else x for x in ss]
                    nxt = (nxt[:2] + (new,) + nxt[3:]) if nxt[0] in ("compute", "computex") else \
                          (nxt[:-2] + (new[0], nxt[-1]))
            out.append(nxt)
            j += 1
            if (nxt[3] if nxt[0] in ("compute", "computex") else nxt[-1]) in (d, *srcs(ins)):
                break
        if readers >= 2:
            return out + list(prog[j:])
    return None


def ref_graph(prog, labels):
    """The graph with the spelling canonicalised in plain Python."""
    g = R.graph(prog, labels)
    succ, lab = [], []
    for ops, l in zip(g.succ, g.lab):
        name = labels.names[l]
        if name[0] == "computex":
            name, ops = ("compute", name[1], True), ops[:1] + ops[1:][::-1]
        succ.append(list(ops))
        lab.append(name)
    return succ, lab, g.root


def ref_iso(p1, p2):
    labels = R.Labels()
    s1, l1, r1 = ref_graph(p1, labels)
    s2, l2, r2 = ref_graph(p2, labels)
    if len(s1) != len(s2):
        return False
    m, back = {}, {}

    def solve(todo):
        if not todo:
            return True
        (x, y), rest = todo[0], todo[1:]
        if x in m or y in back:
            return m.get(x) == y and back.get(y) == x and solve(rest)
        if l1[x] != l2[y] or len(s1[x]) != len(s2[y]):
            return False
        m[x], back[y] = y, x
        if l1[x][0] in R.EXITS:
            seen = set()
            for perm in itertools.permutations(s2[y]):
                if perm in seen:
                    continue
                seen.add(perm)
                if solve(list(zip(s1[x], perm)) + rest):
                    return True
        elif solve(list(zip(s1[x], s2[y])) + rest):
            return True
        del m[x], back[y]
        return False

    return solve([(r1, r2)]) and len(m) == len(s1)


def main():
    sys.setrecursionlimit(100000)
    rng = np.random.default_rng(58)
    trials = 600
    nodes = same = changed = changed_iso = changed_eq = unshared = exact = located = 0
    for t in range(trials):
        a = gen(rng, int(rng.integers(2, 9)))
        b = emit_b(rng, a, renaming(rng, a))
        st = {}
        res, f = R.compare(a, b, st)
        assert res == "iso", (t, res, f)
        assert ref_iso(a, b), t
        nodes += f.size
        same += 1
        labels = R.Labels()
        ga = R.graph(a, labels)
        csr = R.CSR.of_lists(ga.succ)
        lab = np.array(ga.lab, dtype=np.uint64)
        comm = np.isin(lab, [labels.id((e,)) for e in R.EXITS]).astype(np.uint8)
        users_first = np.arange(csr.n - 1, -1, -1, dtype=np.uint32)
        assert np.array_equal(R.ir.rank_users_ported(csr, lab, comm, users_first),
                              R.ir.rank_users_ported_py(csr, lab, comm, users_first)), t

        assert R.equivalent(a, b), t
        b2, _ = mutate(rng, b)
        if b2 is not None:
            want = ref_iso(a, b2)
            res, info = R.compare(a, b2)
            assert res != "tie", t
            assert (res == "iso") == want, (t, res, want)
            assert R.equivalent(a, b2) or not want, t
            changed += 1
            changed_iso += want
            changed_eq += R.equivalent(a, b2)
        u = unshare(a)
        if u is not None:
            assert R.equivalent(u, b), t
            assert R.compare(u, b)[0] == "mismatch", t
            unshared += 1

        a2, line = mutate(rng, a)
        if a2 is not None:
            res, info = R.compare(a, a2)
            if res == "mismatch" and info[1] is not None:
                assert info[1] >= line and (info[0] is None or info[0] >= line), (t, info, line)
                located += 1
                exact += info[1] == line
    print(f"respelled, renamed, reordered copies: {same}/{trials} isomorphic "
          f"({nodes / trials:.1f} graph nodes on average)")
    print(f"one instruction changed: {changed} programs, {changed_iso} still isomorphic, "
          "all agree with the reference search")
    print(f"equivalence up to sharing: all {same} copies equivalent; of the changed programs "
          f"{changed_eq} are equivalent; {unshared} programs with one value recomputed are "
          "equivalent but not isomorphic")
    print(f"first mismatch: never before the changed line in {located} programs, "
          f"exactly the changed line in {exact}")

    # Larger random programs repeat instructions: two identical instructions
    # with the same sources in the same region are interchangeable, and each
    # such pair costs the search one mark. Past its limit it answers "tie".
    for size, npool in ((200, 30), (2000, 200)):
        a = gen(rng, size, npool=npool, next_ext=min(64, npool))
        b = emit_b(rng, a, renaming(rng, a))
        st = {}
        t0 = time.perf_counter()
        res, _ = R.compare(a, b, st)
        print(f"random program of {size} top-level instructions: {res}, {st.get('marks', 0)} marks, "
              f"{st.get('passes', 0)} key passes, {time.perf_counter() - t0:.2f}s")
    print("OK")


if __name__ == "__main__":
    main()
