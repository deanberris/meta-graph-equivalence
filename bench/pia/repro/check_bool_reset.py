"""Reproducer for a piac code-generation bug (piac 0.1.0+1143.2a71facb34a3).

`BoolReset.pia` proves (1 goal) and sets every element of a `[bool]` slice to
`false`. The optimised build vectorises the loop into `store <128 x i1>
zeroinitializer` (and `<32 x i1>`). LLVM packs an `<N x i1>` vector store as
N bits, so each store clears N/8 bytes while the loop advances N one-byte
elements. Slices of 32 or more elements are left partly set.

Reported upstream as pia-language/pia-lang#1263.

Run from this directory: python3 check_bool_reset.py
"""

import ctypes
import subprocess
import tempfile
from pathlib import Path

import numpy as np

here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
    obj, lib = Path(d) / "r.o", Path(d) / "r.so"
    subprocess.run(["piac", "--emit=obj", "-o", str(obj), str(here / "BoolReset.pia")], check=True)
    subprocess.run(["cc", "-shared", "-o", str(lib), str(obj)], check=True)
    L = ctypes.CDLL(str(lib))
    for n in (16, 32, 40, 200):
        xs = np.ones(n, np.bool_)
        L.reset(xs.ctypes.data_as(ctypes.c_void_p), ctypes.c_uint64(n))
        print(f"n = {n:3d}: {int(xs.sum())} elements still true after reset (expected 0)")
