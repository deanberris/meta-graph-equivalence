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
    print("OK")


if __name__ == "__main__":
    main()
