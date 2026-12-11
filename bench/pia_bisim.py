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


def refinement_history(g: CSR, work: Work) -> list[np.ndarray]:
    blk = np.zeros(g.n, dtype=np.uint32)
    hist = [blk]
    nblocks = 1 if g.n else 0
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
