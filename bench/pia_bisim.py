"""Python driver for the Pia kernels in bench/pia/Bisim.pia.

Every algorithmic step runs in Pia: the counter algorithm (``solve_modal``),
predecessor lists (``transpose``), refinement rounds (``refine_signatures`` +
``renumber``), modal block graphs (``block_counts``, ``modal_masks``,
``csr_from_mask``), and the pruning steps (``project``, ``prune``). Python only
allocates buffers, sequences the levels and times them.

The shared library is built on first use with whatever ``piac`` is on PATH
(this project uses the pia-lang ``latest`` prerelease). It is proved before it
is compiled.
"""

from __future__ import annotations

import ctypes
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SRC = HERE / "pia" / "Bisim.pia"
BUILD = HERE / "build"
LIB = BUILD / "libbisim.so"

S = (ctypes.c_void_p, ctypes.c_uint64)  # a Pia slice: pointer and length
U32 = ctypes.c_uint32


def build(force: bool = False) -> Path:
    if LIB.exists() and not force and LIB.stat().st_mtime >= SRC.stat().st_mtime:
        return LIB
    BUILD.mkdir(exist_ok=True)
    obj = BUILD / "Bisim.o"
    piac = shutil.which("piac")
    if piac is None:
        raise RuntimeError("piac not found on PATH")
    subprocess.run([piac, "--emit=obj", "-o", str(obj), str(SRC)], check=True)
    subprocess.run(["cc", "-shared", "-o", str(LIB), str(obj)], check=True)
    return LIB


def piac_version() -> str:
    return subprocess.run(["piac", "--version"], capture_output=True, text=True).stdout.splitlines()[0]


_lib = None


def lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(str(build()))

        def sig(name, args, res):
            f = getattr(L, name)
            flat = []
            for a in args:
                flat.extend(S if a == "s" else (U32,))
            f.argtypes = flat
            f.restype = res
            return f

        sig("transpose", ["u", "s", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("solve_modal", ["u", "u"] + ["s"] * 21, ctypes.c_uint64)
        sig("block_counts", ["u", "u", "s", "s", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("modal_masks", ["u", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("count_true", ["s"], ctypes.c_uint64)
        sig("csr_from_mask", ["u", "s", "s", "s"], ctypes.c_uint64)
        sig("refine_signatures", ["u", "s", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("renumber", ["s", "s", "s", "s", "s", "s"], ctypes.c_uint32)
        sig("project", ["u", "u", "u", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("prune", ["u", "u", "u", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("components", ["u", "u", "s", "s", "s", "s", "s"], ctypes.c_uint32)
        sig("cut", ["u", "u", "s", "s"], ctypes.c_uint64)
        sig("components_sparse", ["u", "u"] + ["s"] * 8, ctypes.c_uint32)
        sig("cut_sparse", ["u", "s", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("project_sparse", ["u", "u", "s", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("prune_sparse", ["u", "u"] + ["s"] * 7, ctypes.c_uint64)
        sig("scatter", ["u", "u", "s", "s", "s"], ctypes.c_uint64)
        sig("refine_counting", ["u", "s", "s", "s", "s"], ctypes.c_uint64)
        sig("stable_counting", ["u"] + ["s"] * 10, ctypes.c_uint32)
        sig("assemblable_side", ["u"] + ["s"] * 7, ctypes.c_bool)
        sig("layered_side", ["u"] + ["s"] * 7, ctypes.c_bool)
        sig("check_equitable", ["s"] * 7, ctypes.c_bool)
        sig("rank_colours", ["s"] * 6, ctypes.c_bool)
        sig("rank_colours_mixed", ["s"] * 7, ctypes.c_bool)
        sig("port_iso", ["s"] * 6 + ["u", "u"] + ["s"] * 3, ctypes.c_bool)
        sig("check_port_iso", ["s"] * 9, ctypes.c_bool)
        sig("topo_sinks_first", ["s"] * 5, ctypes.c_uint32)
        sig("canon_operands", ["s"] * 5, ctypes.c_uint8)
        sig("find_tie", ["s"] * 4, ctypes.c_uint32)
        sig("twins", ["s"] * 6 + ["u", "u"], ctypes.c_bool)
        sig("refine_mixed_round", ["s"] * 6, ctypes.c_bool)
        sig("canon_rank", ["s"] * 8, ctypes.c_bool)
        sig("rank_users_ported", ["s"] * 8, ctypes.c_bool)
        sig("check_alloc", ["s"] * 5, ctypes.c_bool)
        sig("check_alloc_loops", ["s"] * 12 + ["u"], ctypes.c_bool)
        sig("check_fn", ["s"] * 4, ctypes.c_bool)
        sig("check_round", ["s"] * 7, ctypes.c_bool)
        _lib = L
    return _lib


def sl(a: np.ndarray) -> tuple:
    assert a.flags["C_CONTIGUOUS"]
    return (a.ctypes.data_as(ctypes.c_void_p), ctypes.c_uint64(a.size))


@dataclass
class CSR:
    n: int
    off: np.ndarray  # uint32, n + 1
    adj: np.ndarray  # uint32

    @staticmethod
    def of_lists(succ: list[list[int]]) -> "CSR":
        n = len(succ)
        off = np.zeros(n + 1, dtype=np.uint32)
        off[1:] = np.cumsum([len(s) for s in succ], dtype=np.uint64).astype(np.uint32)
        adj = np.array([y for s in succ for y in s], dtype=np.uint32)
        return CSR(n, off, adj)


@dataclass
class Work:
    counts: dict[str, int] = field(default_factory=dict)

    def add(self, phase: str, k: int) -> None:
        self.counts[phase] = self.counts.get(phase, 0) + int(k)

    @property
    def total(self) -> int:
        return sum(self.counts.values())


def transpose(g: CSR, work: Work, phase: str) -> CSR:
    poff = np.zeros(g.n + 1, dtype=np.uint32)
    padj = np.zeros(max(g.adj.size, 1), dtype=np.uint32)[: g.adj.size].copy()
    cur = np.zeros(g.n, dtype=np.uint32)
    w = lib().transpose(U32(g.n), *sl(g.off), *sl(g.adj), *sl(poff), *sl(padj), *sl(cur))
    work.add(phase, w)
    return CSR(g.n, poff, padj)


@dataclass
class Modal:
    """A modal graph in CSR form, with its predecessor lists."""

    n: int
    must: CSR
    may: CSR
    mustp: CSR
    mayp: CSR

    @staticmethod
    def concrete(g: CSR, work: Work, phase: str) -> "Modal":
        p = transpose(g, work, phase)
        return Modal(g.n, g, g, p, p)


def solve_modal(m1: Modal, m2: Modal, alive: np.ndarray, work: Work, phase: str) -> np.ndarray:
    """Greatest modal bisimulation inside ``alive`` (dense bool, n1*n2), in place."""
    n1, n2 = m1.n, m2.n
    cells = n1 * n2
    cf = np.zeros(cells, dtype=np.uint32)
    cb = np.zeros(cells, dtype=np.uint32)
    qa = np.zeros(cells, dtype=np.uint32)
    qb = np.zeros(cells, dtype=np.uint32)
    args = []
    for m in (m1, m2):
        for c in (m.must, m.may, m.mustp, m.mayp):
            args += [*sl(c.off), *sl(c.adj)]
    w = lib().solve_modal(U32(n1), U32(n2), *args, *sl(alive), *sl(cf), *sl(cb), *sl(qa), *sl(qb))
    work.add(phase, w)
    return alive


def refinement_history(g: CSR, work: Work, init: np.ndarray | None = None,
                       nblocks: int | None = None) -> list[np.ndarray]:
    """Rounds of plain (set-based) colour refinement from ``init`` (default: one
    block), up to the stable partition, which is the last entry."""
    blk = np.zeros(g.n, dtype=np.uint32) if init is None else init
    hist = [blk]
    if nblocks is None:
        nblocks = (1 if g.n else 0) if init is None else int(init.max()) + 1
    cap = 2 * g.n + 1
    while True:
        stamp = np.zeros(max(nblocks, 1), dtype=np.uint32)
        sgn = np.zeros(g.n, dtype=np.uint64)
        work.add("refine", lib().refine_signatures(U32(g.n), *sl(g.off), *sl(g.adj), *sl(blk), *sl(stamp), *sl(sgn)))
        keys = np.zeros(cap, dtype=np.uint64)
        ids = np.zeros(cap, dtype=np.uint32)
        used = np.zeros(cap, dtype=np.bool_)
        new = np.zeros(g.n, dtype=np.uint32)
        stats = np.zeros(1, dtype=np.uint64)
        nb = lib().renumber(*sl(sgn), *sl(keys), *sl(ids), *sl(used), *sl(new), *sl(stats))
        work.add("refine", int(stats[0]))
        if nb == nblocks:
            return hist
        nblocks = nb
        blk = new
        hist.append(blk)


def block_modal(g: CSR, blk: np.ndarray, work: Work) -> Modal:
    nb = int(blk.max()) + 1 if blk.size else 0
    stamp = np.zeros(max(nb, 1), dtype=np.uint32)
    cnt = np.zeros(nb * nb, dtype=np.uint32)
    size = np.zeros(nb, dtype=np.uint32)
    work.add("blockgraph", lib().block_counts(U32(g.n), U32(nb), *sl(g.off), *sl(g.adj), *sl(blk), *sl(stamp), *sl(cnt), *sl(size)))
    must = np.zeros(nb * nb, dtype=np.bool_)
    may = np.zeros(nb * nb, dtype=np.bool_)
    work.add("blockgraph", lib().modal_masks(U32(nb), *sl(cnt), *sl(size), *sl(must), *sl(may)))
    csrs = []
    for mask in (must, may):
        k = lib().count_true(*sl(mask))
        off = np.zeros(nb + 1, dtype=np.uint32)
        adj = np.zeros(k, dtype=np.uint32)
        work.add("blockgraph", lib().csr_from_mask(U32(nb), *sl(mask), *sl(off), *sl(adj)))
        csrs.append(CSR(nb, off, adj))
    mu, ma = csrs
    return Modal(nb, mu, ma, transpose(mu, work, "blockgraph"), transpose(ma, work, "blockgraph"))


def choose_levels(n_rounds: int, mode: str) -> list[int]:
    if mode == "all":
        return list(range(n_rounds))
    if mode == "geometric":
        levels, r = [], 1
        while r < n_rounds:
            levels.append(r)
            r *= 2
        if n_rounds > 1 and n_rounds - 1 not in levels:
            levels.append(n_rounds - 1)
        return levels
    if mode == "last":
        return [n_rounds - 1] if n_rounds > 1 else []
    raise ValueError(mode)


def solve_concrete(g: CSR, h: CSR, e: np.ndarray, work: Work) -> np.ndarray:
    alive = e.copy()
    return solve_modal(Modal.concrete(g, work, "concrete"), Modal.concrete(h, work, "concrete"), alive, work, "concrete")


@dataclass
class Pruned:
    levels: list[int]
    cand_after_level: list[int]
    result: np.ndarray
    work: Work


def solve_pruned(g: CSR, h: CSR, e: np.ndarray, mode: str = "geometric") -> Pruned:
    work = Work()
    hg, hh = refinement_history(g, work), refinement_history(h, work)
    levels = choose_levels(max(len(hg), len(hh)), mode)
    cur = e.copy()
    sizes = []
    for j in levels:
        bg, bh = hg[min(j, len(hg) - 1)], hh[min(j, len(hh) - 1)]
        m1, m2 = block_modal(g, bg, work), block_modal(h, bh, work)
        absrel = np.zeros(m1.n * m2.n, dtype=np.bool_)
        work.add("project", lib().project(U32(g.n), U32(h.n), U32(m2.n), *sl(cur), *sl(bg), *sl(bh), *sl(absrel)))
        solve_modal(m1, m2, absrel, work, "abstract")
        work.add("project", lib().prune(U32(g.n), U32(h.n), U32(m2.n), *sl(cur), *sl(bg), *sl(bh), *sl(absrel)))
        sizes.append(int(lib().count_true(*sl(cur))))
    result = solve_concrete(g, h, cur, work)
    return Pruned(levels, sizes, result, work)


def sum_csr(g: CSR, h: CSR) -> CSR:
    """The disjoint union G ⊎ H: H's node b becomes g.n + b."""
    off = np.concatenate([g.off, (g.off[-1] + h.off[1:]).astype(np.uint32)])
    adj = np.concatenate([g.adj, (h.adj + g.n).astype(np.uint32)])
    return CSR(g.n + h.n, off, adj)


def e_components(g: CSR, h: CSR, cur: np.ndarray, work: Work) -> tuple[np.ndarray, int]:
    total = g.n + h.n
    col = np.zeros(total, dtype=np.uint32)
    queue = np.zeros(total, dtype=np.uint64)
    seen = np.zeros(total, dtype=np.bool_)
    stats = np.zeros(1, dtype=np.uint64)
    k = lib().components(U32(g.n), U32(h.n), *sl(cur), *sl(col), *sl(queue), *sl(seen), *sl(stats))
    work.add("ecolour", int(stats[0]))
    return col, int(k)


def dense_ids(x: np.ndarray) -> np.ndarray:
    return np.unique(x, return_inverse=True)[1].astype(np.uint32).reshape(-1)


def solve_eaware(g: CSR, h: CSR, e: np.ndarray, modal: bool = False) -> Pruned:
    """E-aware pruning (``bisimilar_iff_prune_labels``), iterated to a fixpoint:
    colour G ⊎ H by the components of the candidates, refine to the stable
    partition, and keep the candidates whose ends share a block. With ``modal``,
    one modal level on the final blocks follows (``bisimilar_iff_prune``)."""
    work = Work()
    sg = sum_csr(g, h)
    cur = e.copy()
    prev = int(lib().count_true(*sl(cur)))
    sizes: list[int] = []
    blk = None
    while True:
        col, k = e_components(g, h, cur, work)
        hist = refinement_history(sg, work, col, k)
        blk = hist[-1]
        if len(hist) == 1:
            # Refinement split no component, so every candidate keeps its
            # colour and the cut would remove nothing.
            sizes.append(prev)
            break
        work.add("project", lib().cut(U32(g.n), U32(h.n), *sl(cur), *sl(blk)))
        c = int(lib().count_true(*sl(cur)))
        sizes.append(c)
        if c == prev:
            break
        prev = c
    rounds = len(sizes)
    if modal and blk is not None:
        bg, bh = dense_ids(blk[: g.n]), dense_ids(blk[g.n:])
        work.add("project", g.n + h.n)
        m1, m2 = block_modal(g, bg, work), block_modal(h, bh, work)
        absrel = np.zeros(m1.n * m2.n, dtype=np.bool_)
        work.add("project", lib().project(U32(g.n), U32(h.n), U32(m2.n), *sl(cur), *sl(bg), *sl(bh), *sl(absrel)))
        solve_modal(m1, m2, absrel, work, "abstract")
        work.add("project", lib().prune(U32(g.n), U32(h.n), U32(m2.n), *sl(cur), *sl(bg), *sl(bh), *sl(absrel)))
        sizes.append(int(lib().count_true(*sl(cur))))
    result = solve_concrete(g, h, cur, work)
    return Pruned(list(range(rounds)), sizes, result, work)


# ---------------------------------------------------------------- sparse candidates (#3)

def buf(k: int, dtype=np.uint32) -> np.ndarray:
    """A zeroed buffer of k cells whose pointer is valid even when k = 0."""
    return np.zeros(max(k, 1), dtype=dtype)[:k].copy() if k else np.zeros(1, dtype=dtype)[:0]


@dataclass
class Pairs:
    """Candidates as a CSR list by G node: (a, b) for b in adj[off[a]:off[a+1]]."""

    n1: int
    n2: int
    off: np.ndarray  # uint32, n1 + 1
    adj: np.ndarray  # uint32, sorted within each row

    @property
    def count(self) -> int:
        return int(self.off[-1])

    @staticmethod
    def of_dense(e: np.ndarray, n1: int, n2: int) -> "Pairs":
        idx = np.flatnonzero(e)
        assert idx.size < 2**32
        off = np.zeros(n1 + 1, dtype=np.uint32)
        off[1:] = np.cumsum(np.bincount(idx // n2, minlength=n1), dtype=np.uint64).astype(np.uint32)
        return Pairs(n1, n2, off, (idx % n2).astype(np.uint32))

    def dense(self) -> np.ndarray:
        out = np.zeros(self.n1 * self.n2, dtype=np.bool_)
        rows = np.repeat(np.arange(self.n1, dtype=np.int64), np.diff(self.off.astype(np.int64)))
        out[rows * self.n2 + self.adj.astype(np.int64)] = True
        return out


def transpose_pairs(p: Pairs, work: Work, phase: str) -> tuple[np.ndarray, np.ndarray]:
    """Column lists (H node to G nodes), by the graph transpose kernel on
    max(n1, n2) nodes."""
    big = max(p.n1, p.n2)
    off = np.concatenate([p.off, np.full(big - p.n1, p.off[-1], dtype=np.uint32)])
    t = transpose(CSR(big, off, p.adj), work, phase)
    return t.off[: p.n2 + 1].copy(), t.adj


def filter_into(p: Pairs, run) -> tuple[Pairs, int]:
    noff = np.zeros(p.n1 + 1, dtype=np.uint32)
    nadj = buf(p.count)
    w = run(noff, nadj)
    return Pairs(p.n1, p.n2, noff, nadj[: int(noff[-1])].copy()), int(w)


def components_sparse(p: Pairs, work: Work) -> tuple[np.ndarray, int]:
    coff, cadj = transpose_pairs(p, work, "ecolour")
    total = p.n1 + p.n2
    col = np.zeros(total, dtype=np.uint32)
    queue = np.zeros(total, dtype=np.uint64)
    seen = np.zeros(total, dtype=np.bool_)
    stats = np.zeros(1, dtype=np.uint64)
    k = lib().components_sparse(U32(p.n1), U32(p.n2), *sl(p.off), *sl(p.adj), *sl(coff), *sl(cadj),
                                *sl(col), *sl(queue), *sl(seen), *sl(stats))
    work.add("ecolour", int(stats[0]))
    return col, int(k)


def modal_level_sparse(g: CSR, h: CSR, cur: Pairs, bg: np.ndarray, bh: np.ndarray, work: Work) -> Pairs:
    m1, m2 = block_modal(g, bg, work), block_modal(h, bh, work)
    absrel = np.zeros(m1.n * m2.n, dtype=np.bool_)
    work.add("project", lib().project_sparse(U32(g.n), U32(m2.n), *sl(cur.off), *sl(cur.adj), *sl(bg), *sl(bh), *sl(absrel)))
    solve_modal(m1, m2, absrel, work, "abstract")
    nxt, w = filter_into(cur, lambda noff, nadj: lib().prune_sparse(
        U32(g.n), U32(m2.n), *sl(cur.off), *sl(cur.adj), *sl(bg), *sl(bh), *sl(absrel), *sl(noff), *sl(nadj)))
    work.add("project", w)
    return nxt


def concrete_from_pairs(g: CSR, h: CSR, p: Pairs, work: Work) -> np.ndarray:
    alive = np.zeros(g.n * h.n, dtype=np.bool_)
    work.add("concrete", lib().scatter(U32(g.n), U32(h.n), *sl(p.off), *sl(p.adj), *sl(alive)))
    return solve_modal(Modal.concrete(g, work, "concrete"), Modal.concrete(h, work, "concrete"), alive, work, "concrete")


def solve_pruned_sparse(g: CSR, h: CSR, ep: Pairs, mode: str = "geometric") -> Pruned:
    work = Work()
    hg, hh = refinement_history(g, work), refinement_history(h, work)
    levels = choose_levels(max(len(hg), len(hh)), mode)
    cur = ep
    sizes = []
    for j in levels:
        bg, bh = hg[min(j, len(hg) - 1)], hh[min(j, len(hh) - 1)]
        cur = modal_level_sparse(g, h, cur, bg, bh, work)
        sizes.append(cur.count)
    return Pruned(levels, sizes, concrete_from_pairs(g, h, cur, work), work)


def solve_eaware_sparse(g: CSR, h: CSR, ep: Pairs, modal: bool = False) -> Pruned:
    """`solve_eaware` on a sparse candidate list."""
    work = Work()
    sg = sum_csr(g, h)
    cur = ep
    prev = cur.count
    sizes: list[int] = []
    blk = None
    while True:
        col, k = components_sparse(cur, work)
        hist = refinement_history(sg, work, col, k)
        blk = hist[-1]
        if len(hist) == 1:
            sizes.append(prev)
            break
        cur, w = filter_into(cur, lambda noff, nadj: lib().cut_sparse(
            U32(g.n), *sl(cur.off), *sl(cur.adj), *sl(blk), *sl(noff), *sl(nadj)))
        work.add("project", w)
        sizes.append(cur.count)
        if cur.count == prev:
            break
        prev = cur.count
    rounds = len(sizes)
    if modal and blk is not None:
        bg, bh = dense_ids(blk[: g.n]), dense_ids(blk[g.n:])
        work.add("project", g.n + h.n)
        cur = modal_level_sparse(g, h, cur, bg, bh, work)
        sizes.append(cur.count)
    return Pruned(list(range(rounds)), sizes, concrete_from_pairs(g, h, cur, work), work)


SPARSE_MODES = ["all", "geometric", "last", "eaware", "eaware_modal"]
MODES = SPARSE_MODES + [m + "_dense" for m in SPARSE_MODES]


def solve_mode(g: CSR, h: CSR, e: np.ndarray, mode: str, ep: Pairs | None = None) -> Pruned:
    """Modes ending in ``_dense`` sweep the dense n1*n2 relation (the version
    before issue #3); the others work on the sparse candidate list ``ep``."""
    if mode.endswith("_dense"):
        base = mode[: -len("_dense")]
        if base == "eaware":
            return solve_eaware(g, h, e)
        if base == "eaware_modal":
            return solve_eaware(g, h, e, modal=True)
        return solve_pruned(g, h, e, base)
    if ep is None:
        ep = Pairs.of_dense(e, g.n, h.n)
    if mode == "eaware":
        return solve_eaware_sparse(g, h, ep)
    if mode == "eaware_modal":
        return solve_eaware_sparse(g, h, ep, modal=True)
    return solve_pruned_sparse(g, h, ep, mode)
