"""BERT laid over the region IR of `regions.py` (#58), as two compilers
might emit it, and compared through the meta-graph.

Liberties taken (the instruction set is generic, for exploration):

* `compute matmul` is a built-in matrix product; its optional field means
  "transpose the second operand", so `Q Kᵀ` is one instruction. Compiler B
  spells that as a different instruction with the sources reversed
  (`computex`), one instruction for one.
* SIMD is whole-tensor elementwise `compute` (`add`, `scale`, `concat`),
  and `transform` covers the unary tensor functions (`softmax`,
  `layernorm`, `gelu`).
* Weights are external inputs loaded by `copy`.
* The heads of a layer run in parallel, so each dependency level of the
  attention block (all Q, K, V products; all scores; ...) is one group.

Two forms of the model:

* `unrolled`: the layers written out one after another;
* `looped`: one loop over the layers, the hidden state carried round it
  and each weight selected from its table by the iteration register.

and two treatments of weights: `named` (every weight its own external
input) and `anonymous` (weights of the same kind indistinguishable, so
the heads of a layer are told apart only by where their results go).

The machine has as many registers and as much memory as a program asks
for. The programs are built over values and then given locations:
compiler A puts every value in a register of its own; compiler B keeps
weights in memory, reuses the most recently freed register for the rest,
respells, and emits group members in another order.
"""

import sys
import time

import numpy as np

import regions as R


class Build:
    def __init__(self):
        self.n = 0

    def v(self):
        self.n += 1
        return self.n


def attention_levels(b, x, w, heads):
    """The attention block as a list of groups, one per dependency level,
    and the value of its output. `w(kind, h)` gives a weight source."""
    out = []
    q, k, v, wq, wk, wv = ([b.v() for _ in range(heads)] for _ in range(6))
    out.append(("group", [("copy", w(n, h), d[h]) for n, d in (("Wq", wq), ("Wk", wk), ("Wv", wv))
                          for h in range(heads)]))
    out.append(("group", [("compute", "matmul", [x, s[h]], d[h], False)
                          for s, d in ((wq, q), (wk, k), (wv, v)) for h in range(heads)]))
    s, sc, p, o = ([b.v() for _ in range(heads)] for _ in range(4))
    out.append(("group", [("compute", "matmul", [q[h], k[h]], s[h], True) for h in range(heads)]))
    out.append(("group", [("compute", "scale", [s[h]], sc[h], False) for h in range(heads)]))
    out.append(("group", [("transform", "softmax", sc[h], p[h]) for h in range(heads)]))
    out.append(("group", [("compute", "matmul", [p[h], v[h]], o[h], False) for h in range(heads)]))
    cat = b.v()
    out.append(("compute", "concat", o, cat, False))
    return out, cat


def dense(b, x, w, name):
    wv, bv, y, z = b.v(), b.v(), b.v(), b.v()
    return [("group", [("copy", w(name + ".W", 0), wv), ("copy", w(name + ".b", 0), bv)]),
            ("compute", "matmul", [x, wv], y, False),
            ("compute", "add", [y, bv], z, False)], z


def layer(b, x, w, heads, out=None):
    """One encoder layer reading the value x; its result goes to `out`."""
    prog, a = attention_levels(b, x, w, heads)
    d, a = dense(b, a, w, "attn.out")
    r1, n1, g, r2 = b.v(), b.v(), b.v(), b.v()
    prog += d + [("compute", "add", [a, x], r1, False), ("transform", "layernorm", r1, n1)]
    d1, f = dense(b, n1, w, "ffn.in")
    d2, f2 = dense(b, g, w, "ffn.out")
    y = out if out is not None else b.v()
    prog += d1 + [("transform", "gelu", f, g)] + d2
    prog += [("compute", "add", [f2, n1], r2, False), ("transform", "layernorm", r2, y)]
    return prog, y


def bert(layers=12, heads=12, form="unrolled", weights="named"):
    b = Build()
    tok, pos, seg, e1, e2, x = (b.v() for _ in range(6))
    prog = [("group", [("copy", ("ext", "tok"), tok), ("copy", ("ext", "pos"), pos),
                       ("copy", ("ext", "seg"), seg)]),
            ("compute", "add", [tok, pos], e1, False),
            ("compute", "add", [e1, seg], e2, False)]
    if form == "unrolled":
        prog.append(("transform", "layernorm", e2, x))
        for i in range(layers):
            def w(kind, h, i=i):
                return ("ext", kind) if weights == "anonymous" else ("ext", kind, i, h)
            lp, x = layer(b, x, w, heads)
            prog += lp
    else:
        # the hidden state lives in the fixed location "x"; a weight is its
        # table indexed by the iteration register
        prog.append(("transform", "layernorm", e2, "x"))
        pre, body = [], []

        def w(kind, h):
            t = b.v()
            pre.append(("copy", ("ext", kind) if weights == "anonymous" else ("ext", kind, h), t))
            return ("table", t)
        lp, _ = layer(b, "x", w, heads, out="x")
        for ins in lp:
            body.append(index(b, ins))
        prog += [("group", pre), ("loop", layers, [i for part in body for i in part])]
        x = "x"
    out = b.v()
    prog += [("copy", ("ext", "pool.W") , pw := b.v()),
             ("compute", "matmul", [x, pw], out, False)]
    return prog


def index(b, ins):
    """Rewrite the weight loads of a loop body: `copy (table t) d` becomes
    `compute index [t, it] d`. A group stays a group."""
    if ins[0] == "group":
        return [("group", [index(b, m)[0] for m in ins[1]])]
    if ins[0] == "copy" and isinstance(ins[1], tuple) and ins[1][0] == "table":
        return [("compute", "index", [ins[1][1], "it"], ins[2], False)]
    return [ins]


# ---- two compilers ----

def _defs_uses(ins):
    if ins[0] in ("compute", "computex"):
        return ins[3], [s for s in ins[2] if isinstance(s, int)]
    return ins[-1], [ins[-2]] if isinstance(ins[-2], int) else []


def emit(prog, reuse: bool, respell: bool, rng=None, prefix="r", memory=False):
    """Give every value a location. A value's location is freed after its
    last use, but not before the group or loop containing that use ends."""
    last: dict[int, int] = {}
    clock = [0]

    def scan(block, hold=None):
        for ins in block:
            if ins[0] in ("loop", "group"):
                start = clock[0]
                body = ins[2] if ins[0] == "loop" else ins[1]
                marks: list = []
                scan(body, marks)
                clock[0] += 1
                for v in marks:
                    last[v] = clock[0]
                if hold is not None:
                    hold.extend(marks)
                del start
            else:
                clock[0] += 1
                d, uses = _defs_uses(ins)
                for v in uses + ([d] if isinstance(d, int) else []):
                    last[v] = clock[0]
                    if hold is not None:
                        hold.append(v)
    scan(prog)

    loc: dict[int, str] = {}
    free: list[str] = []
    fresh = [0]
    clock[0] = 0
    pending: list[tuple[int, int]] = []

    def name(v):
        return loc[v] if isinstance(v, int) else v

    def define(v, mem=False):
        if not isinstance(v, int):
            return v
        if mem:
            loc[v] = f"m{fresh[0]}"
            fresh[0] += 1
            last[v] = 1 << 60                 # memory is not reused
        elif reuse and free:
            loc[v] = free.pop()
        else:
            loc[v] = f"{prefix}{fresh[0]}"
            fresh[0] += 1
        return loc[v]

    def release(vals):
        for v in vals:
            if isinstance(v, int) and last[v] <= clock[0] and v in loc and loc[v] is not None:
                free.append(loc[v])
                live.discard(v)

    live: set = set()

    def walk(block, top=True):
        out = []
        for ins in block:
            k = ins[0]
            if k in ("loop", "group"):
                body = walk(ins[2] if k == "loop" else ins[1], False)
                clock[0] += 1
                if k == "group" and rng is not None:
                    body = [body[i] for i in rng.permutation(len(body))]
                out.append(("loop", ins[1], body) if k == "loop" else ("group", body))
            else:
                clock[0] += 1
                d, _ = _defs_uses(ins)
                if k in ("compute", "computex"):
                    srcs = [name(s) for s in ins[2]]
                    dst = define(d)
                    if respell and ins[4]:
                        out.append(("computex", ins[1], srcs[::-1], dst))
                    else:
                        out.append(("compute", ins[1], srcs, dst, ins[4]))
                elif k == "transform":
                    src = name(ins[2])
                    out.append(("transform", ins[1], src, define(d)))
                else:
                    src = name(ins[1])
                    out.append(("copy", src, define(d, memory and isinstance(src, tuple))))
                if isinstance(d, int):
                    live.add(d)
            if top:
                release(list(live))
        return out
    return walk(prog)


def compiler_a(prog):
    return emit(prog, reuse=False, respell=False)


def compiler_b(prog, rng):
    return emit(prog, reuse=True, respell=True, rng=rng, prefix="q", memory=True)


def count(prog):
    return sum(1 + (count(i[2]) if i[0] == "loop" else count(i[1]) if i[0] == "group" else 0)
               for i in prog)


def check_map(a, b, f):
    """Check the returned map directly against the two graphs, with the
    spelling canonicalised in plain Python."""
    from test_regions import ref_graph
    labels = R.Labels()
    s1, l1, r1 = ref_graph(a, labels)
    s2, l2, r2 = ref_graph(b, labels)
    assert len(set(f.tolist())) == len(s1) == len(s2) and f[r1] == r2
    for x in range(len(s1)):
        y = int(f[x])
        assert l1[x] == l2[y], (x, l1[x], l2[y])
        m = [int(f[z]) for z in s1[x]]
        assert (sorted(m) == sorted(s2[y])) if l1[x][0] in R.EXITS else (m == s2[y]), x


def rewire(prog, layer_no, heads):
    """In the given layer of an unrolled program, make the score of head 1
    read head 0's K. Returns the program and the line changed."""
    seen = line = 0
    prog = list(prog)
    for i, ins in enumerate(prog):
        if ins[0] == "group" and all(m[0] in ("compute", "computex") and m[1] == "matmul"
                                     and (m[0] == "computex" or m[4]) for m in ins[1]):
            if seen == layer_no:
                ms = list(ins[1])
                k0 = ms[0][2][0] if ms[0][0] == "computex" else ms[0][2][1]
                m = ms[1]
                ms[1] = (m[0], m[1], [k0, m[2][1]], m[3]) if m[0] == "computex" else \
                        (m[0], m[1], [m[2][0], k0], m[3], m[4])
                prog[i] = ("group", ms)
                return prog, line + 2
            seen += 1
        line += count([ins])
    raise ValueError("no such layer")


def main():
    sys.setrecursionlimit(100000)
    rng = np.random.default_rng(58)
    warm = bert(1, 2)
    R.compare(compiler_a(warm), compiler_b(warm, rng))      # builds the kernels
    for layers, heads, tag in ((12, 12, "BERT-base"), (24, 16, "BERT-large")):
        for form in ("unrolled", "looped"):
            for weights in ("named", "anonymous"):
                src = bert(layers, heads, form, weights)
                a, b = compiler_a(src), compiler_b(src, rng)
                la = len(R._written(a))
                wb = R._written(b)
                lb = f"{sum(x[0] == 'q' for x in wb)} registers + {sum(x[0] == 'm' for x in wb)} memory"
                st = {}
                t0 = time.perf_counter()
                res, f = R.compare(a, b, st)
                t1 = time.perf_counter()
                assert res == "iso", (tag, form, weights, res, f)
                check_map(a, b, f)
                print(f"{tag} {form}, {weights} weights: {count(a)} instructions, "
                      f"{f.size} graph nodes; locations: A {la} registers, B {lb}; iso in "
                      f"{(t1 - t0) * 1e3:.0f} ms, {st.get('passes', 0)} key passes, "
                      f"{st.get('marks', 0)} marks, {st.get('tries', 0)} candidates")
    for weights in ("named", "anonymous"):
        src = bert(96, 64, "unrolled", weights)
        a, b = compiler_a(src), compiler_b(src, rng)
        t0 = time.perf_counter()
        g = R.graph(a, R.Labels())
        t1 = time.perf_counter()
        st = {}
        res, f = R.compare(a, b, st)
        t2 = time.perf_counter()
        assert res == "iso"
        check_map(a, b, f)
        print(f"96 layers of 64 heads, {weights} weights: {count(a)} instructions, {f.size} graph "
              f"nodes, {sum(len(x) for x in g.succ)} operand slots; translating one program "
              f"{t1 - t0:.2f}s (plain Python), whole comparison {t2 - t1:.2f}s, "
              f"{st.get('passes', 0)} key passes, {st.get('marks', 0)} marks")
    src = bert(12, 12, "unrolled", "named")
    a, b = compiler_a(src), compiler_b(src, rng)
    b2, line = rewire(b, 7, 12)
    res, info = R.compare(a, b2)
    print(f"BERT-base unrolled, head 1 of layer 7 reads head 0's K in B (line {line}): {res}, "
          f"first instruction without a partner: A line {info[0]}, B line {info[1]}")
    assert res == "mismatch" and info[1] == line
    src2 = bert(12, 12, "unrolled", "anonymous")
    res, info = R.compare(compiler_a(src), compiler_b(src2, rng))
    print(f"named against anonymous weights: {res}, A line {info[0]}, B line {info[1]}")
    res, info = R.compare(compiler_a(bert(12, 12)), compiler_b(bert(11, 12), rng))
    print(f"12 layers against 11: {res}, A line {info[0]}, B line {info[1]}")
    print("OK")


if __name__ == "__main__":
    main()
