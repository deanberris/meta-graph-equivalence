"""Register allocation with reuse (#59, MetaGraph/Alloc.lean).

A straight-line program is written over values (each defined once). An
allocator sends values to locations. `translate_alloc` proves that a valid
allocation, one that never reads a value after its location was given to
another, leaves the graph unchanged, so any two valid allocations of one
program have equal graphs.

1. Three allocators (a location per value; reuse the most recently freed
   location; reuse the least recently freed): the Pia kernel `check_alloc`
   accepts each, agrees with its Python reference, and the three allocated
   programs have equal graphs, node for node.
2. A broken allocator that frees a location one read too early:
   `check_alloc` rejects it whenever the reference does, and whenever it
   is accepted anyway (the early free happened to be harmless) the graph is
   still equal. Rejected allocations whose graph differs are counted.
3. Timing of the check on a large program.
"""

import time

import numpy as np

import regions as R
from pia_bisim import lib, sl

OPS = ["add", "sub", "mul", "matmul"]


def gen(rng, n, inputs=4, window=12):
    """A straight-line program over values 0 .. inputs + n - 1."""
    prog = [("copy", ("ext", i), i) for i in range(inputs)]
    for v in range(inputs, inputs + n):
        lo = max(0, v - window)
        k = int(rng.integers(1, 4))
        srcs = [int(x) for x in rng.integers(lo, v, k)]
        c = rng.random()
        if c < 0.15:
            prog.append(("copy", srcs[0], v))
        elif c < 0.3:
            prog.append(("transform", "norm", srcs[0], v))
        else:
            prog.append(("compute", str(rng.choice(OPS)), srcs, v, bool(rng.random() < 0.3)))
    return prog


def reads(ins):
    s = ins[2] if ins[0] == "compute" else [ins[-2]]
    return [x for x in s if isinstance(x, int)]


def dst(ins):
    return ins[3] if ins[0] == "compute" else ins[-1]


def allocate(prog, policy, early=0):
    """Value -> location. `fresh`: a location per value. `lifo`/`fifo`: a
    value's location is freed after its last read and reused. With `early`
    a location is freed that many reads before the last one (a bug)."""
    nv = len(prog)
    left = [0] * nv
    for ins in prog:
        for v in reads(ins):
            left[v] += 1
    alloc = [0] * nv
    free: list[int] = []
    nxt = 0
    for ins in prog:
        d = dst(ins)
        if policy != "fresh" and free:
            alloc[d] = free.pop() if policy == "lifo" else free.pop(0)
        else:
            alloc[d] = nxt
            nxt += 1
        if policy != "fresh":
            for v in reads(ins):
                left[v] -= 1
                if left[v] == early:
                    free.append(alloc[v])
    return alloc, nxt


def allocated(prog, alloc):
    def loc(x):
        return f"r{alloc[x]}" if isinstance(x, int) else x
    out = []
    for ins in prog:
        if ins[0] == "compute":
            out.append(("compute", ins[1], [loc(s) for s in ins[2]], loc(ins[3]), ins[4]))
        else:
            out.append(ins[:-2] + (loc(ins[-2]), loc(ins[-1])))
    return out


def arrays(prog):
    rs = [reads(i) for i in prog]
    soff = np.zeros(len(prog) + 1, dtype=np.uint32)
    soff[1:] = np.cumsum([len(r) for r in rs])
    srcs = np.array([v for r in rs for v in r], dtype=np.uint32)
    return soff, srcs, np.array([dst(i) for i in prog], dtype=np.uint32)


def check_alloc(prog, alloc, nloc):
    soff, srcs, d = arrays(prog)
    holder = np.zeros(nloc, dtype=np.uint32)
    return bool(lib().check_alloc(*sl(soff), *sl(srcs), *sl(d),
                                  *sl(np.array(alloc, dtype=np.uint32)), *sl(holder)))


def check_alloc_py(prog, alloc):
    """`Alloc.Valid`, directly."""
    holder = {}
    for ins in prog:
        if any(holder.get(alloc[v]) != v for v in reads(ins)):
            return False
        holder[alloc[dst(ins)]] = dst(ins)
    return True


def shape(prog):
    g = R.graph(prog, R.Labels())
    return g.succ, g.lab


def main():
    rng = np.random.default_rng(59)
    trials = 1000
    locs = {"fresh": 0, "lifo": 0, "fifo": 0}
    bad = bad_rej = bad_diff = bad_harmless = 0
    for t in range(trials):
        prog = gen(rng, int(rng.integers(1, 60)))
        want = None
        for policy in locs:
            alloc, nloc = allocate(prog, policy)
            assert check_alloc_py(prog, alloc) and check_alloc(prog, alloc, nloc), (t, policy)
            got = shape(allocated(prog, alloc))
            assert want is None or got == want, (t, policy)
            want = got
            locs[policy] += nloc
        alloc, nloc = allocate(prog, "lifo", early=1)
        ok = check_alloc_py(prog, alloc)
        assert check_alloc(prog, alloc, nloc) == ok, t
        bad += 1
        try:
            same = shape(allocated(prog, alloc)) == want
        except ValueError:
            same = False
        if ok:
            assert same, t
            bad_harmless += 1
        else:
            bad_rej += 1
            bad_diff += not same
    print(f"{trials} programs, three allocators: all accepted by check_alloc and its reference; "
          f"graphs equal node for node; locations used: {locs}")
    print(f"allocator that frees one read early: {bad_rej} of {bad} rejected "
          f"({bad_diff} of those have a different graph), {bad_harmless} accepted and harmless")
    prog = gen(rng, 1_000_000)
    alloc, nloc = allocate(prog, "lifo")
    soff, srcs, d = arrays(prog)
    holder = np.zeros(nloc, dtype=np.uint32)
    al = np.array(alloc, dtype=np.uint32)
    t0 = time.perf_counter()
    ok = lib().check_alloc(*sl(soff), *sl(srcs), *sl(d), *sl(al), *sl(holder))
    t1 = time.perf_counter()
    assert ok
    print(f"check_alloc on {len(prog)} instructions, {srcs.size} reads, {nloc} locations: "
          f"{(t1 - t0) * 1e3:.1f} ms")
    print("OK")


if __name__ == "__main__":
    main()
