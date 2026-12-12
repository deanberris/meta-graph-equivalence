"""Register allocation with reuse, across loops (#59, MetaGraph/AllocLoops.lean).

A program with loops is written over names. An allocation sends names to
locations and may send several names to one location. `translateL_alloc`
proves that an allocation that is `ValidL` leaves the graph unchanged.

1. `valid_py` is `ValidL` written directly from the Lean definition. The Pia
   kernel `check_alloc_loops` decides the same conditions another way (it
   looks at exposed reads at each loop end); the two agree on every
   allocation tried here.
2. Allocators that respect loops (a location per name; reuse the most or the
   least recently freed location, where a name that is live into a loop
   keeps its location to the end of the loop): accepted, and
   `regions.graph` of the allocated program equals that of the program over
   names, node for node.
3. The same allocators without the loop rule: whenever one is accepted the
   graph is still equal; rejected ones are counted, with how many graphs
   differ.
4. Random merges of names: whenever `ValidL` holds the graph is equal.
5. Timing of the check on a large program.

The Lean model and `regions.graph` are separate programs; this test compares
what the theorem says with what the Python translator does.
"""

import time

import numpy as np

import regions as R
from pia_bisim import lib, sl

OPS = ["add", "sub", "mul", "matmul"]


def gen(rng, n, inputs=4, window=10, maxdepth=3):
    """A program with loops over the names 0, 1, ...  Inside a loop an
    instruction may write a name defined outside it (a loop-carried value
    when the body read it first)."""
    fresh = [inputs]
    left = [n]

    def block(avail, depth, outer):
        out = []
        size = int(rng.integers(1, 12))
        while size > 0 and left[0] > 0:
            size -= 1
            if depth < maxdepth and rng.random() < 0.15:
                body = block(avail, depth + 1, len(avail))
                if body:
                    out.append(("loop", int(rng.integers(2, 6)), body))
                continue
            left[0] -= 1
            k = int(rng.integers(1, 4))
            pool = avail[-window:]
            srcs = [int(pool[int(i)]) for i in rng.integers(0, len(pool), k)]
            if outer and rng.random() < 0.3:
                d = int(avail[int(rng.integers(max(0, outer - window), outer))])
            else:
                d = fresh[0]
                fresh[0] += 1
                avail.append(d)
            c = rng.random()
            if c < 0.15:
                out.append(("copy", srcs[0], d))
            elif c < 0.3:
                out.append(("transform", "norm", srcs[0], d))
            else:
                out.append(("compute", str(rng.choice(OPS)), srcs, d, bool(rng.random() < 0.3)))
        return out

    prog = [("copy", ("ext", i), i) for i in range(inputs)]
    avail = list(range(inputs))
    while left[0] > 0:
        prog += block(avail, 0, 0)
    return prog, fresh[0]


def tokens(prog):
    """Flat tokens: ("i", reads, dst), ("b",), ("e",)."""
    out = []
    for ins in prog:
        if ins[0] == "loop":
            out.append(("b",))
            out += tokens(ins[2])
            out.append(("e",))
        else:
            s = ins[2] if ins[0] == "compute" else [ins[-2]]
            d = ins[3] if ins[0] == "compute" else ins[-1]
            out.append(("i", [x for x in s if isinstance(x, int)], d))
    return out


def allocated(prog, alloc):
    def loc(x):
        return f"r{alloc[x]}" if isinstance(x, int) else x
    out = []
    for ins in prog:
        if ins[0] == "loop":
            out.append(("loop", ins[1], allocated(ins[2], alloc)))
        elif ins[0] == "compute":
            out.append(("compute", ins[1], [loc(s) for s in ins[2]], loc(ins[3]), ins[4]))
        else:
            out.append(ins[:-2] + (loc(ins[-2]), loc(ins[-1])))
    return out


def loops(toks):
    """(begin, end) token positions of each loop."""
    out, stack = [], []
    for k, t in enumerate(toks):
        if t[0] == "b":
            stack.append(k)
        elif t[0] == "e":
            out.append((stack.pop(), k))
    return out


def valid_py(toks, alloc):
    """`ValidL` (MetaGraph/AllocLoops.lean), directly."""
    body = {b: {toks[j][2] for j in range(b, e) if toks[j][0] == "i"} for b, e in loops(toks)}
    holder = {}
    # a frame: [is a loop, W, w, names defined in it, carried names]
    st = [[False, set(), set(), set(), []]]
    for k, t in enumerate(toks):
        if t[0] == "i":
            for v in t[1]:
                if holder.get(alloc[v]) != v:
                    return False
                walked = []
                for f in reversed(st):            # Exposed, then lookup
                    if v in f[3]:
                        break
                    if f[0] and alloc[v] in f[2] and v not in f[1]:
                        return False
                    walked.append(f)
                for f in walked:
                    if f[0] and v in f[1]:
                        f[3].add(v)
                        f[4].append(v)
            holder[alloc[t[2]]] = t[2]
            st[-1][3].add(t[2])
        elif t[0] == "b":
            st.append([True, body[k], {alloc[v] for v in body[k]}, set(), []])
        else:
            f = st.pop()
            if any(holder.get(alloc[v]) != v for v in f[4]):
                return False
            st[-1][3] |= f[3]
    return True


def arrays(toks):
    kind = np.array([{"i": 0, "b": 1, "e": 2}[t[0]] for t in toks], dtype=np.uint32)
    rs = [t[1] if t[0] == "i" else [] for t in toks]
    soff = np.zeros(len(toks) + 1, dtype=np.uint32)
    soff[1:] = np.cumsum([len(r) for r in rs])
    srcs = np.array([v for r in rs for v in r], dtype=np.uint32)
    dst = np.array([t[2] if t[0] == "i" else 0 for t in toks], dtype=np.uint32)
    return kind, soff, srcs, dst


def depth_of(toks):
    d = m = 0
    for t in toks:
        d += (t[0] == "b") - (t[0] == "e")
        m = max(m, d)
    return m


def scratch(toks, srcs, nloc, nval):
    z = lambda n: np.zeros(n, dtype=np.uint32)
    d = depth_of(toks)
    return [z(nloc), z(nloc), z(nval), z(d), z(d), z(srcs.size), z(srcs.size)], srcs.size * d


def valid_pia(toks, alloc, nloc):
    kind, soff, srcs, dst = arrays(toks)
    al = np.array(alloc, dtype=np.uint32)
    bufs, budget = scratch(toks, srcs, nloc, al.size)
    args = [kind, soff, srcs, dst, al] + bufs
    return bool(lib().check_alloc_loops(*[x for a in args for x in sl(a)], budget))


def allocate(toks, nval, policy, extend=True):
    """Name -> location. A name's location is free after its last use and
    reused (`lifo`/`fifo`). With `extend`, a name used in a loop and also
    before it keeps its location to the end of the loop."""
    if policy == "fresh":
        return list(range(nval)), nval
    first, last = {}, {}
    for k, t in enumerate(toks):
        if t[0] == "i":
            for v in t[1] + [t[2]]:
                first.setdefault(v, k)
                last[v] = k
    if extend:
        for b, e in loops(toks):
            for j in range(b, e):
                if toks[j][0] == "i":
                    for v in toks[j][1] + [toks[j][2]]:
                        if first[v] < b:
                            last[v] = max(last[v], e)
    ends = {}
    for v, k in last.items():
        ends.setdefault(k, []).append(v)
    alloc = [0] * nval
    free: list[int] = []
    nxt = 0
    for k, t in enumerate(toks):
        if t[0] == "i" and first[t[2]] == k:
            if free:
                alloc[t[2]] = free.pop() if policy == "lifo" else free.pop(0)
            else:
                alloc[t[2]] = nxt
                nxt += 1
        for v in ends.get(k, []):
            free.append(alloc[v])
    return alloc, nxt


def shape(prog):
    g = R.graph(prog, R.Labels())
    return g.succ, g.lab


def main():
    rng = np.random.default_rng(591)
    trials = 1000
    locs = {"fresh": 0, "lifo": 0, "fifo": 0}
    nloops = 0
    bad = bad_rej = bad_diff = 0
    merges = merge_ok = merge_bad = merge_bad_same = 0
    for t in range(trials):
        prog, nval = gen(rng, int(rng.integers(1, 80)))
        toks = tokens(prog)
        nloops += len(loops(toks))
        want = shape(prog)
        for policy in locs:
            alloc, nloc = allocate(toks, nval, policy)
            assert valid_py(toks, alloc) and valid_pia(toks, alloc, nloc), (t, policy)
            assert shape(allocated(prog, alloc)) == want, (t, policy)
            locs[policy] += nloc
        for policy in ("lifo", "fifo"):
            alloc, nloc = allocate(toks, nval, policy, extend=False)
            ok = valid_py(toks, alloc)
            assert valid_pia(toks, alloc, nloc) == ok, (t, policy)
            same = shape(allocated(prog, alloc)) == want
            bad += 1
            if ok:
                assert same, (t, policy)
            else:
                bad_rej += 1
                bad_diff += not same
        for _ in range(8):
            alloc = list(range(nval))
            for _ in range(int(rng.integers(1, 4))):
                u, v = (int(x) for x in rng.integers(0, nval, 2))
                alloc = [alloc[u] if a == alloc[v] else a for a in alloc]
            ok = valid_py(toks, alloc)
            assert valid_pia(toks, alloc, nval) == ok, t
            same = shape(allocated(prog, alloc)) == want
            merges += 1
            if ok:
                assert same, t
                merge_ok += 1
            else:
                merge_bad += 1
                merge_bad_same += same
    print(f"{trials} programs with {nloops} loops, three allocators that respect loops: all "
          f"accepted by check_alloc_loops and by ValidL; graphs equal node for node; "
          f"locations used: {locs}")
    print(f"allocators without the loop rule: {bad_rej} of {bad} rejected "
          f"({bad_diff} of those have a different graph); every accepted one has an equal graph")
    print(f"random merges of names: {merges}; {merge_ok} valid, all with an equal graph; "
          f"{merge_bad} not valid, of which {merge_bad_same} still have an equal graph")
    prog, nval = gen(rng, 1_000_000)
    toks = tokens(prog)
    alloc, nloc = allocate(toks, nval, "lifo")
    kind, soff, srcs, dst = arrays(toks)
    al = np.array(alloc, dtype=np.uint32)
    bufs, budget = scratch(toks, srcs, nloc, nval)
    args = [x for a in [kind, soff, srcs, dst, al] + bufs for x in sl(a)]
    t0 = time.perf_counter()
    ok = lib().check_alloc_loops(*args, budget)
    t1 = time.perf_counter()
    assert ok
    print(f"check_alloc_loops on {len(toks)} tokens ({len(loops(toks))} loops, depth "
          f"{depth_of(toks)}), {srcs.size} reads, {nval} names, {nloc} locations: "
          f"{(t1 - t0) * 1e3:.1f} ms")
    print("OK")


if __name__ == "__main__":
    main()
