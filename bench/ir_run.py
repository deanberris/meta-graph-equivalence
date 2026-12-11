"""Experiments for the IR_k class (`MetaGraph/IRDepth.lean`, docs/iso-in-p.md).

For each workload this records:
- the individualisation depth k that greedy individualisation-refinement finds
  for G (an upper bound on G's true depth);
- the decision for an isomorphic copy and for a non-isomorphic perturbation of G;
- the time and step counts.

Isomorphic pairs are permuted copies, so their answer is known. Every other
decision is checked against an independent reference: a closed-walk
invariant and a BFS-distance invariant, either of which certifies
non-isomorphism, falling back to networkx VF2++.
CFI pairs are checked against their known answers instead. The decision is
used only when a witness was found. Otherwise the graph is reported as
outside the IR_kmax class this run can certify, and no reference is
computed.

Usage: python3 bench/ir_run.py [--sizes 50,100,200,400,800] [--kmax 4]
"""

from __future__ import annotations

import argparse
import csv
import random
import zlib
import sys
import time
from itertools import combinations
from pathlib import Path

import networkx as nx
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ir  # noqa: E402
import pia_bisim as P  # noqa: E402

OUT = Path(__file__).resolve().parent / "results"


def to_csr(gr: nx.Graph, order: list) -> P.CSR:
    idx = {v: i for i, v in enumerate(order)}
    succ = [sorted(idx[u] for u in gr.neighbors(v)) for v in order]
    return P.CSR.of_lists(succ)


def labels_of(gr: nx.Graph, order: list, table: dict) -> np.ndarray:
    return np.array([table.setdefault(gr.nodes[v].get("label", 0), len(table)) for v in order], dtype=np.int64)


def permuted(gr: nx.Graph, rng: random.Random) -> nx.Graph:
    nodes = list(gr.nodes)
    perm = nodes[:]
    rng.shuffle(perm)
    return nx.relabel_nodes(gr, dict(zip(nodes, perm)))


def swapped(gr: nx.Graph, rng: random.Random) -> nx.Graph:
    """A degree-preserving double edge swap: usually non-isomorphic."""
    h = gr.copy()
    nx.double_edge_swap(h, nswap=1, max_tries=10_000, seed=rng.randrange(1 << 30))
    return h


def cfi(base: nx.Graph, twist: bool) -> nx.Graph:
    """Coloured Cai–Fürer–Immerman graph over a 3-regular base, optionally
    twisted on one edge."""
    g = nx.Graph()
    for v in base.nodes:
        nb = sorted(base.neighbors(v))
        for u in nb:
            for i in (0, 1):
                g.add_node(("a", v, u, i), label=("a", v, u))
        for r in range(0, len(nb) + 1, 2):
            for s in combinations(nb, r):
                m = ("m", v, s)
                g.add_node(m, label=("m", v))
                for u in nb:
                    g.add_edge(m, ("a", v, u, 1 if u in s else 0))
    first = min(tuple(sorted(e)) for e in base.edges)
    for u, v in base.edges:
        t = twist and tuple(sorted((u, v))) == first
        for i in (0, 1):
            g.add_edge(("a", u, v, i), ("a", v, u, (1 - i) if t else i))
    return g


def rehang(gr: nx.Graph, rng: random.Random) -> nx.Graph:
    """Move one leaf (a node with a single neighbour, or a sink with one
    parent) to another parent: usually non-isomorphic."""
    h = gr.copy()
    if h.is_directed():
        leaves = [v for v in h if h.out_degree(v) == 0 and h.in_degree(v) == 1]
    else:
        leaves = [v for v in h if h.degree(v) == 1]
    v = rng.choice(leaves)
    h.remove_node(v)
    p = rng.choice(list(h.nodes))
    h.add_node(v, **gr.nodes[v])
    h.add_edge(p, v)
    return h


def hang(core: nx.Graph, extra: int, rng: random.Random, directed: bool) -> nx.Graph:
    """`core` with `extra` new nodes hung below it: each new node gets a
    random earlier node as its parent. Undirected: pendant trees (and twin
    leaves). Directed: out-trees hanging from a symmetric core."""
    g = nx.DiGraph(core) if directed else nx.Graph(core)
    nodes = list(g.nodes)
    for i in range(extra):
        v = ("t", i)
        g.add_edge(rng.choice(nodes), v)
        nodes.append(v)
    return g


def workload(name: str, n: int, rng: random.Random) -> tuple[nx.Graph, nx.Graph, nx.Graph]:
    """G, an isomorphic copy, and a perturbed (usually non-isomorphic) copy."""
    seed = rng.randrange(1 << 30)
    if name == "gnp_half":
        g = nx.gnp_random_graph(n, 0.5, seed=seed)
    elif name == "gnp_sparse":
        g = nx.gnp_random_graph(n, 2 * np.log(n) / n, seed=seed)
    elif name == "regular3":
        g = nx.random_regular_graph(3, n, seed=seed)
    elif name == "tree":
        g = nx.random_labeled_tree(n, seed=seed) if hasattr(nx, "random_labeled_tree") else nx.random_tree(n, seed=seed)
    elif name == "outtree":
        g = hang(nx.DiGraph([(0, 0)]), n - 1, rng, True)
        g.remove_edge(0, 0)
        return g, permuted(g, rng), permuted(rehang(g, rng), rng)
    elif name == "regular3_twins":
        # a 3-regular core where every node gets 0-3 pendant leaves
        k = (n // 3) // 2 * 2
        g = nx.Graph(nx.random_regular_graph(3, k, seed=seed))
        for v in range(k):
            for j in range(rng.randrange(4)):
                g.add_edge(v, ("leaf", v, j))
        return g, permuted(g, rng), permuted(rehang(g, rng), rng)
    elif name == "regular3_trees":
        # a symmetric 3-regular core with directed out-trees hanging from it
        k = (n // 2) // 2 * 2
        g = hang(nx.random_regular_graph(3, k, seed=seed), n - k, rng, True)
        return g, permuted(g, rng), permuted(rehang(g, rng), rng)
    elif name == "regular3_pendant":
        # an undirected 3-regular core with undirected pendant trees (#22)
        k = (n // 2) // 2 * 2
        g = hang(nx.random_regular_graph(3, k, seed=seed), n - k, rng, False)
        return g, permuted(g, rng), permuted(rehang(g, rng), rng)
    elif name == "gnp_pendant":
        # a sparse random core with undirected pendant trees
        k = n // 2
        g = hang(nx.gnp_random_graph(k, 3 / k, seed=seed), n - k, rng, False)
        return g, permuted(g, rng), permuted(rehang(g, rng), rng)
    elif name == "cfi":
        nb = max(4, (n // 10) // 2 * 2)  # a 3-regular base with nb nodes gives 10*nb CFI nodes
        base = nx.random_regular_graph(3, nb, seed=seed)
        while not nx.is_connected(base):
            base = nx.random_regular_graph(3, nb, seed=rng.randrange(1 << 30))
        g = cfi(base, False)
        return g, permuted(g, rng), permuted(cfi(base, True), rng)
    else:
        raise ValueError(name)
    return g, permuted(g, rng), permuted(swapped(g, rng), rng)


def walk_invariant(gr: nx.Graph) -> list:
    """An isomorphism invariant: the multiset, over nodes, of (label, number of
    closed walks of length 2..7 through the node)."""
    order = list(gr.nodes)
    a = nx.to_numpy_array(gr, nodelist=order, dtype=np.float64)
    cols = []
    p = a.copy()
    for _ in range(2, 8):
        p = p @ a
        cols.append(np.rint(np.diag(p)).astype(np.int64))
    labs = [str(gr.nodes[v].get("label", 0)) for v in order]
    return sorted(zip(labs, *[c.tolist() for c in cols]))


def distance_invariant(gr: nx.Graph) -> list:
    """An isomorphism invariant: the multiset, over nodes, of (label, number
    of nodes at each BFS distance). Unlike short closed walks, it sees a
    local change anywhere in the graph."""
    out = []
    for v in gr:
        d = nx.single_source_shortest_path_length(gr, v)
        hist = np.bincount(np.fromiter(d.values(), dtype=np.int64))
        out.append((str(gr.nodes[v].get("label", 0)), tuple(hist.tolist())))
    return sorted(out)


def reference(g: nx.Graph, h: nx.Graph) -> bool:
    """Independent reference: different walk invariants certify
    non-isomorphism; otherwise networkx VF2++ (Jüttner–Madarasi 2018) on the
    node labels decides."""
    if len(g) != len(h) or g.number_of_edges() != h.number_of_edges():
        return False
    if walk_invariant(g) != walk_invariant(h):
        return False
    if distance_invariant(g) != distance_invariant(h):
        return False
    def lab(gr):
        gr = gr.copy()
        nx.set_node_attributes(gr, {v: str(gr.nodes[v].get("label", 0)) for v in gr}, "lab")
        return gr
    return nx.vf2pp_is_isomorphic(lab(g), lab(h), node_label="lab")


METHODS = {
    "ir": (ir.witness, ir.decide),
    "hanging": (ir.hanging_witness, ir.decide_hanging),
    "layered": (ir.layered_witness, ir.decide_layered),
    "rooted": (ir.rooted_witness, ir.decide_rooted),
}


def run_case(g: nx.Graph, h: nx.Graph, kmax: int, check: bool, truth: bool | None = None,
             method: str = "ir") -> dict:
    table: dict = {}
    og, oh = list(g.nodes), list(h.nodes)
    G, H = to_csr(g, og), to_csr(h, oh)
    lg, lh = labels_of(g, og, table), labels_of(h, oh, table)
    c = ir.Count()
    t0 = time.perf_counter()
    wit, dec = METHODS[method]
    w = wit(G, lg, kmax, c)
    t1 = time.perf_counter()
    ans = dec(G, H, lg, lh, w, c) if w is not None else None
    t2 = time.perf_counter()
    if truth is not None:
        ref = truth
    else:
        ref = reference(g, h) if (check and ans is not None) else None
    if ans is not None and ref is not None:
        assert ans == ref, "decision disagrees with networkx"
    return {"k": len(w) if w is not None else "", "answer": ans, "reference": ref,
            "refinements": c.refinements, "steps": c.steps,
            "t_witness_s": round(t1 - t0, 4), "t_decide_s": round(t2 - t1, 4)}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", default="50,100,200,400,800")
    ap.add_argument("--workloads", default="gnp_half,gnp_sparse,regular3,tree,cfi")
    ap.add_argument("--kmax", type=int, default=4)
    ap.add_argument("--trials", type=int, default=5)
    ap.add_argument("--methods", default="ir", help="ir, hanging, layered and/or rooted, comma separated")
    ap.add_argument("--out", default="ir_results.csv")
    ap.add_argument("--check-max", type=int, default=800, help="largest n checked against networkx")
    args = ap.parse_args()
    P.build()
    rows = []
    for name in args.workloads.split(","):
        for n in [int(x) for x in args.sizes.split(",")]:
            for t in range(args.trials):
                rng = random.Random(zlib.crc32(repr((name, n, t)).encode()))  # stable across runs
                g, hi, hn = workload(name, n, rng)
                for kind, h in (("iso", hi), ("perturbed", hn)):
                    # CFI pairs have known answers: a permuted copy is isomorphic,
                    # and the twisted graph is not (Cai–Fürer–Immerman 1992).
                    # A permuted copy is isomorphic by construction.
                    truth = True if kind == "iso" else (False if name == "cfi" else None)
                    ref = None
                    for method in args.methods.split(","):
                        r = run_case(g, h, args.kmax, len(g) <= args.check_max,
                                     truth if truth is not None else ref, method)
                        ref = r["reference"] if r["reference"] is not None else ref
                        rows.append({"workload": name, "method": method, "size": n, "n": len(g),
                                     "m": g.number_of_edges(), "trial": t, "pair": kind, **r})
            for method in args.methods.split(","):
                sub = [r for r in rows if r["workload"] == name and r["size"] == n and r["method"] == method]
                ks = [r["k"] for r in sub if r["pair"] == "iso"]
                tt = np.median([r["t_witness_s"] + r["t_decide_s"] for r in sub])
                print(f"{name:14s} {method:7s} n~{n:5d}  k found={ks}  median time {tt:.4f}s  "
                      f"decided {sum(r['answer'] is not None for r in sub)}/{len(sub)}", flush=True)
    OUT.mkdir(exist_ok=True)
    with open(OUT / args.out, "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)
    print(f"wrote {OUT / args.out}")


if __name__ == "__main__":
    main()
