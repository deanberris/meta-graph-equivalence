"""Check of the layered decision procedure (`MetaGraph/Layered.lean`, #22)
against brute-force isomorphism on small labelled graphs.

Four families: random undirected graphs, random undirected trees, undirected
cores with pendant trees, and random digraphs. Half of the pairs are
isomorphic copies. `ir.layered_witness` with `kmax = n` always succeeds on
these (individualising every node pins it), and `ir.decide_layered` must
agree with brute force. The Pia kernel `layered_side` is checked against
the Python reference `bfs_layers` + `layered_bad` on random layer-0 masks.
"""

import random

import numpy as np

import ir
import pia_bisim as P
from test_hanging import permuted, random_digraph
from test_ir import brute_iso


def undirected(n, es):
    succ = [set() for _ in range(n)]
    for a, b in es:
        if a != b:
            succ[a].add(b)
            succ[b].add(a)
    return [sorted(s) for s in succ]


def random_graph(rng, n):
    return undirected(n, [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randint(0, n + 2))])


def random_tree(rng, n):
    return undirected(n, [(rng.randrange(v), v) for v in range(1, n)])


def core_with_pendants(rng, n):
    k = rng.randint(1, max(1, n // 2))
    es = [(rng.randrange(k), rng.randrange(k)) for _ in range(rng.randint(0, k + 2))]
    es += [(rng.randrange(v), v) for v in range(k, n)]
    return undirected(n, es)


def main() -> None:
    rng = random.Random(2022)
    fams = [random_graph, random_tree, core_with_pendants, random_digraph]
    ks = {f.__name__: [] for f in fams}
    rooted = {f.__name__: [] for f in fams}
    total = 0
    for trial in range(1200):
        fam = fams[trial % len(fams)]
        n = rng.randint(1, 8)
        sg = fam(rng, n)
        lg = [rng.randrange(2) for _ in range(n)]
        if rng.random() < 0.5:
            sh, lh = permuted(rng, sg, lg)
        else:
            sh = fam(rng, n)
            lh = [rng.randrange(2) for _ in range(n)]
        G, H = P.CSR.of_lists(sg), P.CSR.of_lists(sh)
        LG, LH = np.array(lg), np.array(lh)
        for gg, ll in ((G, LG), (H, LH)):  # kernel == Python reference
            for _ in range(2):
                z = np.array([rng.random() < 0.3 for _ in range(n)])
                ok, d = ir.layered_side(gg, z)
                dp = ir.bfs_layers(gg, z)
                assert (d == dp).all() and ok == (not ir.layered_bad(gg, dp).any()), (sg, z)
        c = ir.Count()
        w = ir.layered_witness(G, LG, n, c)
        assert w is not None, (sg, lg)
        ks[fam.__name__].append(len(w))
        truth = brute_iso(sg, sh, lg, lh)
        got = ir.decide_layered(G, H, LG, LH, w, c)
        assert got == truth, (sg, sh, lg, lh, w)
        wr = ir.rooted_witness(G, LG, n, c)  # `MetaGraph/Rooted.lean`
        if wr is not None:
            rooted[fam.__name__].append(len(wr))
            assert ir.decide_rooted(G, H, LG, LH, wr, c) == truth, (sg, sh, lg, lh, wr)
        elif fam is random_tree:
            raise AssertionError(("a tree is rooted-layered at one node", sg))
        total += 1
    print(f"ok: {total} small instances, layered decision == brute-force isomorphism")
    for name, v in ks.items():
        r = rooted[name]
        print(f"  {name:20s} max k = {max(v)}, mean k = {sum(v) / len(v):.2f}; rooted: "
              f"{len(r)} with a witness, max k = {max(r)}")


if __name__ == "__main__":
    main()
