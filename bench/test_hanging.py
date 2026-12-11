"""Check of the hanging-class decision procedure (`MetaGraph/Hanging.lean`)
against brute-force isomorphism on small labelled digraphs.

Three families: random digraphs, random out-forests (many twin leaves), and
random digraphs with hanging out-trees. Half of the pairs are isomorphic
copies. `ir.hanging_witness` with `kmax = n` always succeeds (individualising
every node pins it), and `ir.decide_hanging` must agree with brute force.
"""

import random

import numpy as np

import ir
import pia_bisim as P
from test_ir import brute_iso


def random_digraph(rng, n):
    return [sorted({rng.randrange(n) for _ in range(rng.randint(0, 3))}) for _ in range(n)]


def random_forest(rng, n):
    succ = [[] for _ in range(n)]
    for v in range(1, n):
        if rng.random() < 0.85:
            succ[rng.randrange(v)].append(v)
    return [sorted(s) for s in succ]


def core_with_trees(rng, n):
    k = rng.randint(1, max(1, n // 2))
    succ = random_digraph(rng, k) + [[] for _ in range(n - k)]
    for v in range(k, n):
        succ[rng.randrange(v)].append(v)
    return [sorted(set(s)) for s in succ]


def permuted(rng, sg, lg):
    n = len(sg)
    perm = list(range(n))
    rng.shuffle(perm)
    sh = [[] for _ in range(n)]
    lh = [0] * n
    for a in range(n):
        sh[perm[a]] = sorted(perm[b] for b in sg[a])
        lh[perm[a]] = lg[a]
    return sh, lh


def main() -> None:
    rng = random.Random(2020)
    fams = [random_digraph, random_forest, core_with_trees]
    ks = {f.__name__: [] for f in fams}
    total = 0
    for trial in range(900):
        fam = fams[trial % 3]
        n = rng.randint(1, 7)
        sg = fam(rng, n)
        lg = [rng.randrange(2) for _ in range(n)]
        if rng.random() < 0.5:
            sh, lh = permuted(rng, sg, lg)
        else:
            sh = fam(rng, n)
            lh = [rng.randrange(2) for _ in range(n)]
        G, H = P.CSR.of_lists(sg), P.CSR.of_lists(sh)
        LG, LH = np.array(lg), np.array(lh)
        c = ir.Count()
        w = ir.hanging_witness(G, LG, n, c)
        assert w is not None
        ks[fam.__name__].append(len(w))
        got = ir.decide_hanging(G, H, LG, LH, w, c)
        assert got == brute_iso(sg, sh, lg, lh), (sg, sh, lg, lh, w)
        total += 1
    print(f"ok: {total} small instances, hanging decision == brute-force isomorphism")
    for name, v in ks.items():
        print(f"  {name:16s} max k = {max(v)}, mean k = {sum(v) / len(v):.2f}")


if __name__ == "__main__":
    main()
