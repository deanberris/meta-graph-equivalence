"""Benchmark: refinement-history pruning vs the plain counter algorithm.

All solving runs in the proved Pia kernels (bench/pia/Bisim.pia). For each
workload and size this records:

* |E|, the naive meta-graph size |M| = sum over (a, b) in E of outdeg(a)*outdeg(b),
  and the size of the greatest bisimulation inside E;
* the candidates left after each pruning level (refinement-history pruning,
  docs/recursive-meta-graphs.md, `bisimilar_iff_prune`);
* elementary steps and wall time, unpruned vs pruned, with the pruned
  steps split by phase.

Correctness: the pruned result must equal the unpruned one on every run. For
n <= REF_MAX, both are also checked against the independent Python reference.

Usage: python3 bench/run.py [--sizes 250,500,1000,2000] [--mode geometric] [--repeat 3]
"""

from __future__ import annotations

import argparse
import csv
import random
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

import bisim as ref  # noqa: E402
import pia_bisim as P  # noqa: E402

REF_MAX = 250
OUT = Path(__file__).resolve().parent / "results"


# ---------------------------------------------------------------- workloads

def rand_succ(rng: random.Random, n: int, lo: int, hi: int) -> list[list[int]]:
    return [sorted(set(rng.randrange(n) for _ in range(rng.randint(lo, hi)))) for _ in range(n)]


def permute(succ: list[list[int]], perm: list[int]) -> list[list[int]]:
    """Relabel node x as perm[x]."""
    n = len(succ)
    out: list[list[int]] = [[] for _ in range(n)]
    for x in range(n):
        out[perm[x]] = sorted(perm[y] for y in succ[x])
    return out


def rewire(rng: random.Random, succ: list[list[int]], frac: float) -> list[list[int]]:
    n = len(succ)
    out = []
    for s in succ:
        out.append(sorted({(rng.randrange(n) if rng.random() < frac else y) for y in s}))
    return out


def top(n1: int, n2: int) -> np.ndarray:
    return np.ones(n1 * n2, dtype=np.bool_)


def w_random_top(rng, n):
    return rand_succ(rng, n, 0, 4), rand_succ(rng, n, 0, 4), top(n, n)


def w_random_e30(rng, n):
    e = np.frombuffer(np.random.default_rng(rng.randrange(1 << 30)).random(n * n).astype(np.float32).tobytes(), dtype=np.float32) < 0.3
    return rand_succ(rng, n, 0, 4), rand_succ(rng, n, 0, 4), e.copy()


def w_tolerance(rng, n):
    g = rand_succ(rng, n, 1, 4)
    perm = list(range(n))
    rng.shuffle(perm)
    h = permute(rewire(rng, g, 0.05), perm)
    wg = np.array([rng.random() for _ in range(n)])
    wh = np.empty(n)
    wh[perm] = wg
    e = (np.abs(wg[:, None] - wh[None, :]) <= 0.05).reshape(-1)
    return g, h, e


def w_tolerance_copy(rng, n):
    """As `tolerance`, but H is an exact permuted copy, so the answer is non-empty."""
    g = rand_succ(rng, n, 1, 4)
    perm = list(range(n))
    rng.shuffle(perm)
    h = permute(g, perm)
    wg = np.array([rng.random() for _ in range(n)])
    wh = np.empty(n)
    wh[perm] = wg
    e = (np.abs(wg[:, None] - wh[None, :]) <= 0.05).reshape(-1)
    return g, h, e


def regular_copy(rng, n):
    g = [sorted(rng.sample(range(n), 3)) for _ in range(n)]
    perm = list(range(n))
    rng.shuffle(perm)
    return g, permute(g, perm), perm


def w_regular_labels(rng, n):
    """3-out-regular G, H a permuted copy, E = equal labels from 8 (difunctional).
    Structure alone cannot split a regular graph; the labels can."""
    g, h, perm = regular_copy(rng, n)
    lg = np.array([rng.randrange(8) for _ in range(n)])
    lh = np.empty(n, dtype=lg.dtype)
    lh[perm] = lg
    return g, h, (lg[:, None] == lh[None, :]).reshape(-1)


def w_regular_tolerance(rng, n):
    """3-out-regular copy with a weight tolerance E (not difunctional)."""
    g, h, perm = regular_copy(rng, n)
    wg = np.array([rng.random() for _ in range(n)])
    wh = np.empty(n)
    wh[perm] = wg
    return g, h, (np.abs(wg[:, None] - wh[None, :]) <= 0.05).reshape(-1)


def w_iso_copy_top(rng, n):
    g = rand_succ(rng, n, 0, 4)
    perm = list(range(n))
    rng.shuffle(perm)
    return g, permute(g, perm), top(n, n)


def layered(rng, n, layers=10):
    per = max(1, n // layers)
    succ = []
    for x in range(n):
        layer = x // per
        nxt = range((layer + 1) * per, min((layer + 2) * per, n))
        if len(nxt) == 0:
            succ.append([])
        else:
            succ.append(sorted(set(rng.choice(nxt) for _ in range(rng.randint(1, 3)))))
    return succ


def w_layered(rng, n):
    g = layered(rng, n)
    perm = list(range(n))
    rng.shuffle(perm)
    return g, permute(rewire(rng, g, 0.02), perm), top(n, n)


def tree(rng, n):
    succ: list[list[int]] = [[] for _ in range(n)]
    for x in range(1, n):
        succ[rng.randrange(max(1, x // 2), x) if x > 1 else 0].append(x)
    return [sorted(s) for s in succ]


def w_tree(rng, n):
    g = tree(rng, n)
    h = [list(s) for s in g]
    # move a few leaves to other parents
    leaves = [x for x in range(1, n) if not h[x]]
    for leaf in rng.sample(leaves, max(1, len(leaves) // 50)):
        for s in h:
            if leaf in s:
                s.remove(leaf)
        h[rng.randrange(0, leaf)].append(leaf)
    perm = list(range(n))
    rng.shuffle(perm)
    return g, permute([sorted(s) for s in h], perm), top(n, n)


def w_regular_top(rng, n):
    def reg():
        return [sorted(rng.sample(range(n), 3)) for _ in range(n)]
    return reg(), reg(), top(n, n)


WORKLOADS = {
    "random_top": w_random_top,
    "random_e30": w_random_e30,
    "tolerance": w_tolerance,
    "tolerance_copy": w_tolerance_copy,
    "iso_copy_top": w_iso_copy_top,
    "layered_top": w_layered,
    "tree_top": w_tree,
    "regular_top": w_regular_top,
    "regular_labels": w_regular_labels,
    "regular_tolerance": w_regular_tolerance,
}


# ---------------------------------------------------------------- measurement

def meta_size(g: list[list[int]], h: list[list[int]], e: np.ndarray) -> int:
    dg = np.array([len(s) for s in g], dtype=np.float64)
    dh = np.array([len(s) for s in h], dtype=np.float64)
    return int(dg @ e.reshape(len(g), len(h)).astype(np.float64) @ dh)


def check_reference(g, h, e, result):
    n1, n2 = len(g), len(h)
    rel = [set(np.nonzero(e[a * n2:(a + 1) * n2])[0].tolist()) for a in range(n1)]
    want = ref.solve_naive(ref.Graph(n1, g), ref.Graph(n2, h), rel)
    dense = np.zeros(n1 * n2, dtype=np.bool_)
    for a in range(n1):
        for b in want[a]:
            dense[a * n2 + b] = True
    assert (dense == result).all(), "Pia result disagrees with the Python reference"


def run_one(name, n, seed, mode, repeat):
    rng = random.Random(seed)
    g, h, e = WORKLOADS[name](rng, n)
    G, H = P.CSR.of_lists(g), P.CSR.of_lists(h)

    t_base, base = float("inf"), None
    for _ in range(repeat):
        w = P.Work()
        t0 = time.perf_counter()
        r = P.solve_concrete(G, H, e, w)
        t_base = min(t_base, time.perf_counter() - t0)
        base = (r, w)
    # E is given in both forms; building the list is input conversion, untimed.
    ep = P.Pairs.of_dense(e, n, n)
    t_pr, pr = float("inf"), None
    for _ in range(repeat):
        t0 = time.perf_counter()
        p = P.solve_mode(G, H, e, mode, ep)
        t_pr = min(t_pr, time.perf_counter() - t0)
        pr = p
    assert (pr.result == base[0]).all(), f"pruned != unpruned on {name} n={n}"
    if n <= REF_MAX:
        check_reference(g, h, e, base[0])

    e_size = int(e.sum())
    final_cand = pr.cand_after_level[-1] if pr.cand_after_level else e_size
    phases = pr.work.counts
    return {
        "workload": name,
        "n": n,
        "m1": G.adj.size,
        "m2": H.adj.size,
        "E": e_size,
        "M": meta_size(g, h, e),
        "bisim": int(base[0].sum()),
        "levels": len(pr.levels),
        "cand_trace": "/".join(str(c) for c in pr.cand_after_level),
        "cand_final": final_cand,
        "survive_frac": round(final_cand / e_size, 4) if e_size else 0.0,
        "work_base": base[1].total,
        "work_pruned": pr.work.total,
        "work_ratio": round(pr.work.total / base[1].total, 3) if base[1].total else 0.0,
        "pruned_ecolour": phases.get("ecolour", 0),
        "pruned_refine": phases.get("refine", 0),
        "pruned_blockgraph": phases.get("blockgraph", 0),
        "pruned_project": phases.get("project", 0),
        "pruned_abstract": phases.get("abstract", 0),
        "pruned_concrete": phases.get("concrete", 0),
        "time_base_s": round(t_base, 4),
        "time_pruned_s": round(t_pr, 4),
        "time_ratio": round(t_pr / t_base, 3) if t_base else 0.0,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", default="250,500,1000,2000")
    ap.add_argument("--mode", default="geometric", choices=P.MODES)
    ap.add_argument("--repeat", type=int, default=3)
    ap.add_argument("--workloads", default=",".join(WORKLOADS))
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    P.build()
    sizes = [int(s) for s in args.sizes.split(",")]
    rows = []
    for name in args.workloads.split(","):
        for n in sizes:
            row = run_one(name, n, seed=1000 + n, mode=args.mode, repeat=args.repeat)
            rows.append(row)
            print(f"{name:14s} n={n:5d} |E|={row['E']:9d} bisim={row['bisim']:8d} "
                  f"survive={row['survive_frac']:.4f} work x{row['work_ratio']:.3f} "
                  f"time x{row['time_ratio']:.3f} ({row['time_base_s']}s -> {row['time_pruned_s']}s)",
                  flush=True)
    OUT.mkdir(exist_ok=True)
    out = Path(args.out) if args.out else OUT / f"results_{args.mode}.csv"
    with open(out, "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)
    print(f"wrote {out}  ({P.piac_version()})")


if __name__ == "__main__":
    main()
