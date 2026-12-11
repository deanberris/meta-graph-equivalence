"""Cross-checks: counter algorithm == naive fixpoint; pruning never changes the answer."""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from bisim import Graph, Work, solve_concrete, solve_naive, solve_pruned  # noqa: E402


def rand_graph(rng: random.Random, n: int, maxdeg: int) -> Graph:
    return Graph(n, [sorted(set(rng.randrange(n) for _ in range(rng.randint(0, maxdeg)))) for _ in range(n)])


def rand_rel(rng: random.Random, n1: int, n2: int, p: float):
    return [{b for b in range(n2) if rng.random() < p} for _ in range(n1)]


def main() -> None:
    rng = random.Random(12345)
    trials = 0
    for _ in range(400):
        n1, n2 = rng.randint(1, 9), rng.randint(1, 9)
        g, h = rand_graph(rng, n1, 3), rand_graph(rng, n2, 3)
        e = rand_rel(rng, n1, n2, rng.choice([0.3, 0.7, 1.0]))
        ref = solve_naive(g, h, e)
        got = solve_concrete(g, h, e, Work())
        assert got == ref, (g, h, e, got, ref)
        for mode in ("all", "geometric", "last"):
            pr = solve_pruned(g, h, e, mode)
            # The final solve runs on the pruned candidates only, so equality
            # with the baseline also shows that no truly bisimilar pair was pruned.
            assert pr.result == ref, (mode, g, h, e)
        trials += 1
    print(f"ok: {trials} random instances, counter == naive, pruned == baseline (3 modes)")




def test_pia() -> None:
    """The Pia kernels agree with the Python reference."""
    import numpy as np

    import pia_bisim as P

    rng = random.Random(777)
    trials = 0
    for _ in range(300):
        n1, n2 = rng.randint(1, 9), rng.randint(1, 9)
        g, h = rand_graph(rng, n1, 3), rand_graph(rng, n2, 3)
        e = rand_rel(rng, n1, n2, rng.choice([0.3, 0.7, 1.0]))
        ref = solve_naive(g, h, e)
        dense = np.zeros(n1 * n2, dtype=np.bool_)
        for a in range(n1):
            for b in e[a]:
                dense[a * n2 + b] = True
        want = np.zeros(n1 * n2, dtype=np.bool_)
        for a in range(n1):
            for b in ref[a]:
                want[a * n2 + b] = True
        G, H = P.CSR.of_lists(g.succ), P.CSR.of_lists(h.succ)
        got = P.solve_concrete(G, H, dense, P.Work())
        assert (got == want).all(), (g, h, e)
        trace = {}
        for mode in P.MODES:
            pr = P.solve_mode(G, H, dense, mode)
            assert (pr.result == want).all(), (mode, g, h, e)
            trace[mode] = pr.cand_after_level
        for mode in P.SPARSE_MODES:
            assert trace[mode] == trace[mode + "_dense"], (mode, g, h, e)
        trials += 1
    print(f"ok: {trials} random instances, Pia kernels == Python reference (concrete + 5 pruning modes, sparse and dense)")

    # For a difunctional E (equal labels), one E-aware round is already exact.
    for _ in range(300):
        n1, n2 = rng.randint(1, 9), rng.randint(1, 9)
        g, h = rand_graph(rng, n1, 3), rand_graph(rng, n2, 3)
        k = rng.randint(1, 3)
        lg = [rng.randrange(k) for _ in range(n1)]
        lh = [rng.randrange(k) for _ in range(n2)]
        e = [{b for b in range(n2) if lg[a] == lh[b]} for a in range(n1)]
        ref = solve_naive(g, h, e)
        dense = np.zeros(n1 * n2, dtype=np.bool_)
        want = np.zeros(n1 * n2, dtype=np.bool_)
        for a in range(n1):
            for b in e[a]:
                dense[a * n2 + b] = True
            for b in ref[a]:
                want[a * n2 + b] = True
        G, H = P.CSR.of_lists(g.succ), P.CSR.of_lists(h.succ)
        for pr in (P.solve_eaware(G, H, dense), P.solve_mode(G, H, dense, "eaware")):
            assert pr.cand_after_level[0] == int(want.sum()), (g, h, e)
            assert (pr.result == want).all()
    print("ok: 300 difunctional instances, the first E-aware cut is already the answer")


if __name__ == "__main__":
    main()
    test_pia()
