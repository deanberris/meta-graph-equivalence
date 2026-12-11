"""Greatest bisimulation inside an arbitrary relation E, with and without
refinement-history pruning.

This mirrors the Lean development:

* ``solve_modal`` computes the greatest *modal* bisimulation (must steps
  matched by may steps) inside a candidate set, with the counter algorithm
  from docs/cost-comparison.md. On concrete graphs ``must == may == succ``, and
  it is ordinary bisimulation (``isModalBisim_ofDigraph``).
* ``refinement_history`` runs naive partition refinement on one graph and
  records the partition after every round.
* ``solve_pruned`` walks the levels coarsest first. At each level it solves
  the modal problem on the block graphs inside the image of the current
  candidate set, keeps only the pairs whose blocks survived
  (``bisimilar_iff_prune``), and finally solves the concrete problem.

Each function counts its elementary steps in a ``Work`` object, so the
comparison does not depend on Python's constant factors.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field


@dataclass
class Graph:
    n: int
    succ: list[list[int]]

    @property
    def m(self) -> int:
        return sum(len(s) for s in self.succ)

    def pred(self) -> list[list[int]]:
        p: list[list[int]] = [[] for _ in range(self.n)]
        for x, ys in enumerate(self.succ):
            for y in ys:
                p[y].append(x)
        return p


@dataclass
class Work:
    """Elementary-step counters, by phase."""

    counts: dict[str, int] = field(default_factory=dict)

    def add(self, phase: str, k: int) -> None:
        self.counts[phase] = self.counts.get(phase, 0) + k

    @property
    def total(self) -> int:
        return sum(self.counts.values())


Rel = list[set[int]]  # Rel[a] = set of b related to a


def rel_size(r: Rel) -> int:
    return sum(len(s) for s in r)


def solve_modal(
    n1: int,
    must1: list[list[int]],
    may1: list[list[int]],
    n2: int,
    must2: list[list[int]],
    may2: list[list[int]],
    cand: Rel,
    work: Work,
    phase: str,
) -> Rel:
    """Greatest modal bisimulation contained in ``cand``.

    forth: (a,b) alive, a' in must1[a]  =>  some b' in may2[b] with (a',b') alive
    back:  (a,b) alive, b' in must2[b]  =>  some a' in may1[a] with (a',b') alive
    """
    alive: Rel = [set(s) for s in cand]
    mustpred1: list[list[int]] = [[] for _ in range(n1)]
    maypred1: list[list[int]] = [[] for _ in range(n1)]
    mustpred2: list[list[int]] = [[] for _ in range(n2)]
    maypred2: list[list[int]] = [[] for _ in range(n2)]
    for x in range(n1):
        for y in must1[x]:
            mustpred1[y].append(x)
        for y in may1[x]:
            maypred1[y].append(x)
    for x in range(n2):
        for y in must2[x]:
            mustpred2[y].append(x)
        for y in may2[x]:
            maypred2[y].append(x)

    # c_fwd[a'][b] = #{b' in may2[b] : (a',b') alive}
    # c_bwd[a][b'] = #{a' in may1[a] : (a',b') alive}
    c_fwd = [dict() for _ in range(n1)]
    c_bwd = [dict() for _ in range(n1)]
    steps = 0
    for a2 in range(n1):
        for b2 in alive[a2]:
            for b in maypred2[b2]:
                c_fwd[a2][b] = c_fwd[a2].get(b, 0) + 1
            for a in maypred1[a2]:
                c_bwd[a][b2] = c_bwd[a].get(b2, 0) + 1
            steps += 1 + len(maypred2[b2]) + len(maypred1[a2])

    queue: deque[tuple[int, int]] = deque()
    for a in range(n1):
        dead = []
        for b in alive[a]:
            steps += 1 + len(must1[a]) + len(must2[b])
            if any(c_fwd[a2].get(b, 0) == 0 for a2 in must1[a]) or any(
                c_bwd[a].get(b2, 0) == 0 for b2 in must2[b]
            ):
                dead.append(b)
        for b in dead:
            alive[a].discard(b)
            queue.append((a, b))

    while queue:
        a2, b2 = queue.popleft()
        steps += 1
        for b in maypred2[b2]:
            steps += 1
            c = c_fwd[a2][b] - 1
            c_fwd[a2][b] = c
            if c == 0:
                for a in mustpred1[a2]:
                    steps += 1
                    if b in alive[a]:
                        alive[a].discard(b)
                        queue.append((a, b))
        for a in maypred1[a2]:
            steps += 1
            c = c_bwd[a][b2] - 1
            c_bwd[a][b2] = c
            if c == 0:
                for b in mustpred2[b2]:
                    steps += 1
                    if b in alive[a]:
                        alive[a].discard(b)
                        queue.append((a, b))
    work.add(phase, steps)
    return alive


def solve_concrete(g: Graph, h: Graph, e: Rel, work: Work, phase: str = "concrete") -> Rel:
    return solve_modal(g.n, g.succ, g.succ, h.n, h.succ, h.succ, e, work, phase)


def solve_naive(g: Graph, h: Graph, e: Rel) -> Rel:
    """Reference implementation: iterate the forth/back conditions to a fixpoint."""
    alive: Rel = [set(s) for s in e]
    changed = True
    while changed:
        changed = False
        for a in range(g.n):
            for b in list(alive[a]):
                ok = all(any(b2 in alive[a2] for b2 in h.succ[b]) for a2 in g.succ[a]) and all(
                    any(b2 in alive[a2] for a2 in g.succ[a]) for b2 in h.succ[b]
                )
                if not ok:
                    alive[a].discard(b)
                    changed = True
    return alive


def refinement_history(g: Graph, work: Work, max_rounds: int | None = None) -> list[list[int]]:
    """Partitions after rounds 0, 1, ... of naive refinement (one graph alone).

    Round 0 puts every node in one block. Each round splits blocks by the set
    of blocks their successors lie in. Stops when stable.
    """
    blk = [0] * g.n
    hist = [blk]
    nblocks = 1
    rounds = 0
    while max_rounds is None or rounds < max_rounds:
        sig: dict[tuple, int] = {}
        new = [0] * g.n
        for x in range(g.n):
            key = (blk[x], frozenset(blk[y] for y in g.succ[x]))
            new[x] = sig.setdefault(key, len(sig))
        work.add("refine", g.n + g.m)
        rounds += 1
        if len(sig) == nblocks:
            break
        nblocks = len(sig)
        blk = new
        hist.append(blk)
    return hist


def block_graph(g: Graph, blk: list[int]) -> tuple[int, list[list[int]], list[list[int]], Work]:
    """Modal block graph: must = every member has a successor in the block, may = some member does."""
    k = max(blk) + 1 if blk else 0
    size = [0] * k
    for x in range(g.n):
        size[blk[x]] += 1
    cnt: list[dict[int, int]] = [dict() for _ in range(k)]
    for x in range(g.n):
        for t in {blk[y] for y in g.succ[x]}:
            cnt[blk[x]][t] = cnt[blk[x]].get(t, 0) + 1
    may = [sorted(c) for c in cnt]
    must = [sorted(t for t, c in cnt[p].items() if c == size[p]) for p in range(k)]
    w = Work()
    w.add("blockgraph", g.n + g.m)
    return k, must, may, w


def choose_levels(n_rounds: int, mode: str) -> list[int]:
    if mode == "all":
        return list(range(n_rounds))
    if mode == "geometric":
        levels, r = [], 1
        while r < n_rounds:
            levels.append(r)
            r *= 2
        if n_rounds - 1 not in levels and n_rounds > 1:
            levels.append(n_rounds - 1)
        return levels
    if mode == "last":
        return [n_rounds - 1] if n_rounds > 1 else []
    raise ValueError(mode)


@dataclass
class PrunedStats:
    levels: list[int]
    cand_after_level: list[int]
    result: Rel
    work: Work


def solve_pruned(g: Graph, h: Graph, e: Rel, mode: str = "geometric") -> PrunedStats:
    work = Work()
    hg = refinement_history(g, work)
    hh = refinement_history(h, work)
    n_rounds = max(len(hg), len(hh))
    levels = choose_levels(n_rounds, mode)
    cur: Rel = [set(s) for s in e]
    sizes = []
    for j in levels:
        bg = hg[min(j, len(hg) - 1)]
        bh = hh[min(j, len(hh) - 1)]
        k1, must1, may1, w1 = block_graph(g, bg)
        k2, must2, may2, w2 = block_graph(h, bh)
        for w in (w1, w2):
            for ph, c in w.counts.items():
                work.add(ph, c)
        abs_e: Rel = [set() for _ in range(k1)]
        for a in range(g.n):
            row = abs_e[bg[a]]
            for b in cur[a]:
                row.add(bh[b])
        work.add("project", rel_size(cur))
        alive = solve_modal(k1, must1, may1, k2, must2, may2, abs_e, work, "abstract")
        cur = [{b for b in cur[a] if bh[b] in alive[bg[a]]} for a in range(g.n)]
        work.add("project", sum(len(s) for s in cur))
        sizes.append(rel_size(cur))
    result = solve_concrete(g, h, cur, work)
    return PrunedStats(levels, sizes, result, work)
