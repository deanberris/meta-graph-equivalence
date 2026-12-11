"""Check of the IR_k decision procedure on small graphs against brute force.

The pairs are random small digraphs with up to 2 labels, half of them
isomorphic copies. Individualising every node always ends discrete, so a
witness always exists here. `ir.decide` must agree with brute-force
isomorphism over all permutations.
"""

import random
from itertools import permutations

import numpy as np

import ir
import pia_bisim as P


def brute_iso(sg, sh, lg, lh) -> bool:
    n = len(sg)
    if n != len(sh):
        return False
    eg = {(a, b) for a in range(n) for b in sg[a]}
    eh = {(a, b) for a in range(n) for b in sh[a]}
    for p in permutations(range(n)):
        if all(lg[a] == lh[p[a]] for a in range(n)) and {(p[a], p[b]) for a, b in eg} == eh:
            return True
    return False


def main() -> None:
    rng = random.Random(4242)
    decided = 0
    for trial in range(600):
        n = rng.randint(1, 6)
        sg = [sorted({rng.randrange(n) for _ in range(rng.randint(0, 3))}) for _ in range(n)]
        if rng.random() < 0.5:
            perm = list(range(n))
            rng.shuffle(perm)
            sh = [[] for _ in range(n)]
            for a in range(n):
                sh[perm[a]] = sorted(perm[b] for b in sg[a])
            lg = [rng.randrange(2) for _ in range(n)]
            lh = [0] * n
            for a in range(n):
                lh[perm[a]] = lg[a]
        else:
            sh = [sorted({rng.randrange(n) for _ in range(rng.randint(0, 3))}) for _ in range(n)]
            lg = [rng.randrange(2) for _ in range(n)]
            lh = [rng.randrange(2) for _ in range(n)]
        G, H = P.CSR.of_lists(sg), P.CSR.of_lists(sh)
        LG, LH = np.array(lg), np.array(lh)
        c = ir.Count()
        w = ir.witness(G, LG, n, c)
        assert w is not None  # individualising every node always ends discrete
        assert ir.decide(G, H, LG, LH, w, c) == brute_iso(sg, sh, lg, lh), (sg, sh, lg, lh, w)
        decided += 1
    print(f"ok: {decided} small instances, IR decision == brute-force isomorphism")


if __name__ == "__main__":
    main()
