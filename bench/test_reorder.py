"""Reordering independent instructions (#59, MetaGraph/Reorder.lean).

`reorder_giso` proves that swapping adjacent independent instructions of a
straight-line program gives an isomorphic graph. Here, on programs whose
locations are reused by an allocator:

1. a run of random adjacent swaps of independent instructions: `compare`
   answers "iso";
2. a random topological order of the dependency graph (an instruction
   depends on the earlier ones that write what it reads or writes, or read
   what it writes): "iso" as well. That every such order is a run of
   adjacent swaps is the standard fact about traces, not proved in Lean;
3. swapping one adjacent dependent pair: counted, with how many are told
   apart.

With loops and groups (`reorder_graphN`, MetaGraph/ReorderRegions.lean):

4. random swaps of adjacent independent instructions at any nesting depth:
   "iso". This is what the theorem covers.
5. random swaps of adjacent independent siblings where one is a whole
   loop and the other an instruction: "iso". The theorem covers this too
   (`Reorder.move`). Where both are loops: "iso", tested only.
6. runs of mutually independent adjacent siblings wrapped in a group, and
   the same group with its members shuffled: "iso".
"""

import numpy as np

import regions as R
import test_alloc as A


def rw(ins):
    s = ins[2] if ins[0] == "compute" else [ins[-2]]
    d = ins[3] if ins[0] == "compute" else ins[-1]
    return {x for x in s if isinstance(x, str)}, d


def indep(a, b):
    ra, da = rw(a)
    rb, db = rw(b)
    return da != db and da not in rb and db not in ra


def topo(rng, prog):
    n = len(prog)
    preds = [{i for i in range(j) if not indep(prog[i], prog[j])} for j in range(n)]
    done, order = set(), []
    while len(order) < n:
        ready = [j for j in range(n) if j not in done and preds[j] <= done]
        j = ready[int(rng.integers(0, len(ready)))]
        done.add(j)
        order.append(prog[j])
    return order


def verdict(p, q):
    try:
        return R.compare(p, q, {})[0]
    except ValueError:
        return "error"


def foot(x):
    return R._reads([x]), R._written([x])


def indep_any(a, b):
    ra, wa = foot(a)
    rb, wb = foot(b)
    return not (wa & (rb | wb)) and not (wb & ra)


def swap_nested(rng, prog, tries, stats):
    """Swap adjacent independent siblings in place, at any depth."""
    blocks = [prog]
    stack = [prog]
    while stack:
        b = stack.pop()
        for x in b:
            if x[0] == "loop":
                blocks.append(x[2])
                stack.append(x[2])
    for _ in range(tries):
        b = blocks[int(rng.integers(0, len(blocks)))]
        if len(b) < 2:
            continue
        k = int(rng.integers(0, len(b) - 1))
        if indep_any(b[k], b[k + 1]):
            n = (b[k][0] == "loop") + (b[k + 1][0] == "loop")
            kind = ("instr", "loop", "loops")[n]
            if kind in stats["allow"]:
                b[k], b[k + 1] = b[k + 1], b[k]
                stats[kind] += 1


def copy_prog(prog):
    return [("loop", x[1], copy_prog(x[2])) if x[0] == "loop" else x for x in prog]


def grouped(rng, prog, shuffle):
    """Wrap maximal runs of mutually independent adjacent siblings in groups."""
    out, run = [], []

    def flush():
        if len(run) > 1:
            m = list(run)
            if shuffle:
                m = [m[int(i)] for i in rng.permutation(len(m))]
            out.append(("group", m))
        else:
            out.extend(run)
        run.clear()

    for x in prog:
        y = ("loop", x[1], grouped(rng, x[2], shuffle)) if x[0] == "loop" else x
        if all(indep_any(x, z) for z in run):
            run.append(y if x[0] != "loop" else y)
        else:
            flush()
            run.append(y)
        # independence is judged on the original siblings
        run[-1] = y
    flush()
    return out


def nested():
    import test_alloc_loops as AL
    rng = np.random.default_rng(593)
    trials = 300
    stats_i = {"allow": {"instr"}, "instr": 0, "loop": 0, "loops": 0}
    stats_l = {"allow": {"instr", "loop", "loops"}, "instr": 0, "loop": 0, "loops": 0}
    groups = 0
    for t in range(trials):
        vals, nval = AL.gen(rng, int(rng.integers(5, 80)))
        toks = AL.tokens(vals)
        alloc, _ = AL.allocate(toks, nval, "lifo")
        prog = AL.allocated(vals, alloc)
        q = copy_prog(prog)
        swap_nested(rng, q, 300, stats_i)
        assert verdict(prog, q) == "iso", ("instr", t)
        q = copy_prog(prog)
        swap_nested(rng, q, 300, stats_l)
        assert verdict(prog, q) == "iso", ("loop", t)
        seed = int(rng.integers(0, 2**31))
        g1 = grouped(np.random.default_rng(seed), prog, False)
        g2 = grouped(np.random.default_rng(seed), prog, True)
        groups += sum(1 for x in g1 if x[0] == "group")
        assert verdict(g1, g2) == "iso", ("group", t)
    print(f"{trials} programs with loops: {stats_i['instr']} swaps of adjacent independent "
          f"instructions at any depth, all iso")
    print(f"the same with whole loops allowed: {stats_l['instr']} instruction swaps, "
          f"{stats_l['loop']} moves of an instruction across a loop and {stats_l['loops']} "
          f"swaps of two loops (tested, not proved), all iso")
    print(f"{groups} top-level groups, and more inside loops, with members shuffled: all iso")


def main():
    rng = np.random.default_rng(592)
    trials = 400
    swaps = moved = dep = dep_apart = 0
    for t in range(trials):
        vals = A.gen(rng, int(rng.integers(2, 60)))
        alloc, _ = A.allocate(vals, "lifo")
        prog = A.allocated(vals, alloc)
        q = list(prog)
        for _ in range(200):
            k = int(rng.integers(0, len(q) - 1))
            if indep(q[k], q[k + 1]):
                q[k], q[k + 1] = q[k + 1], q[k]
                swaps += 1
        moved += q != prog
        assert verdict(prog, q) == "iso", t
        assert verdict(prog, topo(rng, prog)) == "iso", t
        ks = [k for k in range(len(prog) - 1) if not indep(prog[k], prog[k + 1])]
        if ks:
            k = ks[int(rng.integers(0, len(ks)))]
            bad = list(prog)
            bad[k], bad[k + 1] = bad[k + 1], bad[k]
            dep += 1
            dep_apart += verdict(prog, bad) != "iso"
    print(f"{trials} programs with reused locations: {swaps} adjacent swaps of independent "
          f"instructions ({moved} programs changed), all iso; a random topological order of "
          f"each, all iso")
    print(f"one adjacent dependent pair swapped: {dep_apart} of {dep} told apart")
    nested()
    print("OK")


if __name__ == "__main__":
    main()
