"""A synthetic model of a region IR, compared through the meta-graph (#58).

The IR is a list of instructions over named locations:

    ("copy", src, dst)                    data movement
    ("compute", op, [srcs], dst, opt)     opt is an optional field (or None)
    ("computex", op, [srcs], dst)         the other spelling of compute with
                                          opt set: same effect, sources in
                                          the reverse order
    ("transform", kind, src, dst)
    ("loop", count, [body])               count >= 1; no branches
    ("group", [members])                  members may run in any order

A source is a location name, ("ext", i) for an external input, or "it" for
the iteration register of the innermost loop. Programs are race free: no
member of a group reads or writes a location another member writes.

`graph` turns a program into a rooted DAG with no location names:

* a node per instruction; its operands are the instructions that last wrote
  its sources, in source order, after operand 0, the entry node of the
  region it sits in (so the region is part of what the instruction is);
* a region (the program, a loop, a group) is an entry node and an exit node;
  the exit takes the entry and the region's sinks (members no other member
  uses) as a multiset, which is what lets group members be reordered. An
  exit is reported at the last line of its region;
* a value carried round a loop is a `carry` node (entry, value before the
  loop) read by the body, closed by a `latch` node (carry, value at the end
  of the body). This keeps the graph acyclic.

Only exit nodes are commutative. `compare` canonicalises the spelling with
the proved Pia kernel `canon_rank` (one instruction for one, so a local
canonicaliser, MetaGraph/LocalCanon.lean), decides isomorphism with
`ir.mixed_iso`, and on failure reports the first mismatch: the first
instruction, in program order, whose key has no partner in the other
program (`exists_first_mismatch`, MetaGraph/Mismatch.lean: every operand of
that instruction has a partner, so the difference is at the instruction).

The translation itself is plain Python and is not proved.
"""

from dataclasses import dataclass, field

import numpy as np

import ir
from pia_bisim import CSR

EXITS = ("end", "loop_end", "group_end")


class Labels:
    """Interned labels, shared by the programs being compared."""

    def __init__(self):
        self.ids: dict[tuple, int] = {}
        self.names: list[tuple] = []

    def id(self, lab: tuple) -> int:
        if lab not in self.ids:
            self.ids[lab] = len(self.names)
            self.names.append(lab)
        return self.ids[lab]


@dataclass
class Graph:
    succ: list[list[int]] = field(default_factory=list)
    lab: list[int] = field(default_factory=list)
    line: list[int] = field(default_factory=list)     # instruction index, pre-order
    root: int = 0


@dataclass
class _Scope:
    entry: int
    written: frozenset                 # locations a loop body writes (empty otherwise)
    loop: bool
    local: dict = field(default_factory=dict)
    carries: dict = field(default_factory=dict)
    members: list = field(default_factory=list)


def _written(block) -> set:
    w = set()
    for ins in block:
        if ins[0] == "loop":
            w |= _written(ins[2])
        elif ins[0] == "group":
            w |= _written(ins[1])
        else:
            w.add(ins[-2] if ins[0] == "compute" else ins[-1])
    return w


def _reads(block) -> set:
    r = set()
    for ins in block:
        if ins[0] == "loop":
            r |= _reads(ins[2])
        elif ins[0] == "group":
            r |= _reads(ins[1])
        else:
            srcs = ins[2] if ins[0] in ("compute", "computex") else [ins[-2]]
            r |= {s for s in srcs if isinstance(s, str) and s != "it"}
    return r


def graph(prog, labels: Labels) -> Graph:
    g = Graph()
    counter = [0]

    used: set = set()

    def node(lab, ops, line, scope=None):
        used.update(ops)
        g.succ.append(list(ops))
        g.lab.append(labels.id(lab))
        g.line.append(line)
        x = len(g.succ) - 1
        if scope is not None:
            scope.members.append(x)
        return x

    def lookup(r, scopes, k):
        sc = scopes[k]
        if r in sc.local:
            return sc.local[r]
        if k == 0:
            raise ValueError(f"location {r!r} is read before it is written")
        v = lookup(r, scopes, k - 1)
        if sc.loop and r in sc.written:
            v = node(("carry",), [sc.entry, v], g.line[sc.entry], sc)
            sc.carries[r] = v
            sc.local[r] = v
        return v

    def source(s, scopes, lab):
        """The operand for a source, or None when it is part of the label
        (an external input, which only `copy` may read)."""
        if isinstance(s, tuple):
            if lab[0] != "copy":
                raise ValueError("only copy reads an external input")
            lab.append(s)
            return None
        if s == "it":
            for sc in reversed(scopes):
                if sc.loop:
                    return sc.entry
            raise ValueError("'it' is read outside a loop")
        return lookup(s, scopes, len(scopes) - 1)

    def close(sc, lab, line):
        sinks = [x for x in sc.members if x not in used]
        return node((lab,), [sc.entry] + sinks, line)

    def block(body, scopes):
        sc = scopes[-1]
        for ins in body:
            line = counter[0]
            counter[0] += 1
            kind = ins[0]
            if kind == "loop":
                if ins[1] < 1:
                    raise ValueError("loop counts start at 1")
                entry = node(("loop", ins[1]), [sc.entry], line)
                inner = _Scope(entry, frozenset(_written(ins[2])), True)
                block(ins[2], scopes + [inner])
                for r, c in inner.carries.items():
                    node(("latch",), [c, inner.local[r]], counter[0] - 1, inner)
                sc.members.append(close(inner, "loop_end", counter[0] - 1))
                sc.local.update(inner.local)   # as endStep in MetaGraph/AllocLoops.lean
            elif kind == "group":
                entry = node(("group",), [sc.entry], line)
                inner = _Scope(entry, frozenset(), False)
                seen_w: set = set()
                seen_r: set = set()
                for m in ins[1]:
                    w, r = _written([m]), _reads([m])
                    if (w | r) & seen_w or w & seen_r:
                        raise ValueError("group members race on a location")
                    block([m], scopes + [inner])   # reads only its own writes in inner
                    seen_w |= w
                    seen_r |= r
                sc.members.append(close(inner, "group_end", counter[0] - 1))
                sc.local.update(inner.local)
            else:
                if kind in ("compute", "computex"):
                    lab = [kind, ins[1]] + ([bool(ins[4])] if kind == "compute" else [])
                    srcs, dst = ins[2], ins[3]
                else:
                    lab = [kind] + ([ins[1]] if kind == "transform" else [])
                    srcs, dst = [ins[-2]], ins[-1]
                ops = [sc.entry]
                for s in srcs:
                    v = source(s, scopes, lab)
                    if v is not None:
                        ops.append(v)
                sc.local[dst] = node(tuple(lab), ops, line, sc)

    top = _Scope(node(("start",), [], -1), frozenset(), False)
    block(prog, [top])
    g.root = close(top, "end", counter[0] - 1)
    return g


def spelling(labels: Labels):
    """The local canonicaliser for the two spellings: `computex op` becomes
    `compute op` with the optional field set and its sources (the operands
    after operand 0) reversed. In the form `ir.canon_rank` takes."""
    canon = np.arange(len(labels.names), dtype=np.uint64)
    rev = np.zeros(len(labels.names), dtype=bool)
    for lab, i in list(labels.ids.items()):
        if lab[0] == "computex":
            canon[i] = labels.id(("compute", lab[1], True))
            rev[i] = True
    canon = np.concatenate([canon, np.arange(len(canon), len(labels.names), dtype=np.uint64)])
    rev = np.concatenate([rev, np.zeros(len(labels.names) - len(rev), dtype=bool)])

    def rule(g: CSR, lab: np.ndarray):
        deg = np.diff(g.off.astype(np.int64))
        src = np.repeat(np.arange(g.n), deg)
        j = np.arange(g.adj.size) - g.off[src].astype(np.int64)
        flip = rev[lab[src].astype(np.int64)] & (j > 0)
        slot = np.where(flip, deg[src] - j, j).astype(np.uint32)
        return slot, canon[lab.astype(np.int64)]
    return rule


def canonical(g: Graph, rule) -> tuple[CSR, np.ndarray]:
    csr = CSR.of_lists(g.succ)
    lab = np.array(g.lab, dtype=np.uint64)
    order = ir.topo_order(csr)
    slot, clab = rule(csr, lab)
    res = ir.canon_rank(csr, slot, clab, order)
    if res is None:
        raise ValueError("the spelling rule did not permute an operand list")
    return res[0], clab


def first_mismatch(g1: Graph, k1: np.ndarray, k2: np.ndarray) -> int | None:
    """The first node of g1, in program order, whose key has no partner left
    among k2 (nodes are numbered in program order, operands first)."""
    left: dict[int, int] = {}
    for k in k2.tolist():
        left[k] = left.get(k, 0) + 1
    for x, k in enumerate(k1.tolist()):
        if left.get(k, 0) == 0:
            return x
        left[k] -= 1
    return None


def equivalent(p1, p2) -> bool:
    """Whether the two programs compute the same thing up to sharing: the
    keys of their exit nodes are equal (`behEq_iff_key`, up to hash
    collisions). This is the notion a hash-consed value graph decides
    (Tristan, Govereau and Morrisett, PLDI 2011): a computation done once
    and used twice equals the same computation done twice. `compare` is
    stricter: it matches the programs instruction for instruction.
    Instructions whose result nothing uses are still counted, because an
    exit takes its region's sinks as a multiset."""
    labels = Labels()
    g1, g2 = graph(p1, labels), graph(p2, labels)
    rule = spelling(labels)
    (c1, l1), (c2, l2) = canonical(g1, rule), canonical(g2, rule)
    cs = np.array([labels.id((e,)) for e in EXITS], dtype=np.uint64)
    key = ir.mixed_keys(c1, l1, np.isin(l1, cs).astype(np.uint8),
                        c2, l2, np.isin(l2, cs).astype(np.uint8))
    return bool(key[g1.root] == key[c1.n + g2.root])


def compare(p1, p2, stats: dict | None = None):
    """("iso", map from the nodes of p1's graph to p2's), or
    ("mismatch", (line in p1, line in p2)) with the first instruction of
    each program that has no partner (None if every one has), or
    ("tie", None) if the search for the group-member matching hit its
    limit. Lines count instructions in pre-order from 0."""
    labels = Labels()
    g1, g2 = graph(p1, labels), graph(p2, labels)
    rule = spelling(labels)
    (c1, l1), (c2, l2) = canonical(g1, rule), canonical(g2, rule)
    comm_ids = [labels.id((e,)) for e in EXITS]
    cs = np.array(comm_ids, dtype=np.uint64)
    key = ir.mixed_keys(c1, l1, np.isin(l1, cs).astype(np.uint8),
                        c2, l2, np.isin(l2, cs).astype(np.uint8))
    k1, k2 = key[: c1.n], key[c1.n:]
    a, b = first_mismatch(g1, k1, k2), first_mismatch(g2, k2, k1)
    if a is not None or b is not None:
        return "mismatch", (None if a is None else g1.line[a], None if b is None else g2.line[b])
    res, f = ir.mixed_iso(c1, l1, g1.root, c2, l2, g2.root, comm_ids, stats=stats)
    if res == "iso":
        return "iso", f
    return ("mismatch", (None, None)) if res == "not" else ("tie", None)
