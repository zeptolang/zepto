#!/usr/bin/env python3
"""Random programs whose texts, big numbers, lists and maps have second names, come out of maps of the caller by `??`, `if` and `match`, are cut
in loops and handed from function to function: what compiler/ir/escape.zepto puts into frames. No program has a `try`, because a function with
one, or called in one, has no places. Every program is written twice, in Zepto and in Python; what Python prints is right.

usage: frames.py PACKAGE [--n 200] [--seed 1] [--jobs 2] [--work DIR] [--modes plain,check,stress,release] [--rt STRESS.elf] [--rs PACKAGE2] [--show SEED] [--keep]
PACKAGE   a folder with bin/zepto
modes     plain: as it is. check: built with ZEPTO_ESCAPE=check (old places are overwritten). stress: with the runtime STRESS.elf of
          native/release_test/stress.py, which collects at every allocation and overwrites what is freed; built with check too.
          release: --release. releasestress: --release with a second package (--rs), because --release takes no other runtime from the
          environment: a copy of PACKAGE with STRESS.elf as lib/zepto/rt_arm64.elf and an rt_inline.ll that ends before its first `define`
          (else rt_alloc is inlined as it is, and nothing collects).
Exit status 1 if a program is wrong. A wrong program is made shorter and left in DIR."""
import argparse, collections, contextlib, io, os, random, signal, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

Z = dict(I="int", S="str", B="big", L="[int]", LS="[str]", M="{str: str}", MB="{str: big}", ML="{str: [int]}", MP="{str: P}", P="P", E="E", OS="str?", OB="big?", T="(str, big)", SS="{str}", SI="{int}")
MAPS = dict(M="S", MB="B", ML="L", MP="P")
VALUES = ["S"] * 8 + ["B"] * 5 + ["L"] * 4 + ["LS"] * 2 + ["M"] * 2 + ["MB", "ML", "MP", "P", "P", "E", "T", "OS", "OS", "OB", "SS", "SI"]
PARAMS = ["S"] * 4 + ["B"] * 2 + ["M"] * 5 + ["MB"] * 3 + ["ML"] * 2 + ["MP"] * 2 + ["L", "LS", "P", "E", "OS", "OB", "T", "SS", "SS", "SI"]
HOLD = dict(M="keptm", MB="keptmb", ML="keptml", SS="keptss", SI="keptsi", L="keptl", LS="keptls")  # where lists, maps and sets are kept as they are
KEYS = ["k", "path", "x", "none"]

PRELUDE_Z = '''struct P {
    k: str
    v: str
    b: big
    l: [int]
    fn both(self, q: str) -> str { return self.k + q }
    fn swap(self) -> str { let old = self.k; self.k = self.v; self.v = old; return old }
}
enum E { T(s: str), G(n: big), N }
let kept: [str] = []
let keptb: [big] = []
let keptl: [[int]] = []
let keptm: [{str: str}] = []
let keptmb: [{str: big}] = []
let keptml: [{str: [int]}] = []
let keptss: [{str}] = []
let keptsi: [{int}] = []
let keptls: [[str]] = []
let gm: {str: str} = {}
let gs = "g"
let gb: big = 7
fn same(s: str) -> str { return s }
fn twice(h: fn(str) -> str, s: str) -> str { return h(h(s)) }
'''
PRELUDE_P = '''
class P:
    def __init__(self, k, v, b, l): self.k, self.v, self.b, self.l = k, v, b, l
    def both(self, q): return cap(self.k + q)
    def swap(self): old = self.k; self.k = self.v; self.v = old; return old
class E:
    def __init__(self, name, x=None): self.name, self.x = name, x
def T(s): return E("T", s)
def G(n): return E("G", n)
N = E("N")
kept, keptb, keptl, gs, gb = [], [], [], "g", 7
keptm, keptmb, keptml, keptss, keptsi, keptls, gm = [], [], [], [], [], [], {}
class Set:
    def __init__(self, items=()): self.d = dict.fromkeys(items)
    def __contains__(self, x): return x in self.d
    def __len__(self): return len(self.d)
    def __iter__(self): return iter(list(self.d))
    def add(self, x): self.d.setdefault(x)
    def discard(self, x): self.d.pop(x, None)
    def copy(self): return Set(self.d)
    def __or__(self, o): return Set(list(self.d) + list(o.d))
    def __sub__(self, o): return Set(x for x in self.d if x not in o.d)
    def __and__(self, o): return Set(x for x in self.d if x in o.d)
def same(s): return s
def twice(h, s): return h(h(s))
def show(v, top=False):
    if v is None: return "none"
    if v is True or v is False: return str(v).lower()
    if isinstance(v, str): return v if top else repr(v)
    if isinstance(v, int): return str(v)
    if isinstance(v, list): return "[" + ", ".join(map(show, v)) + "]"
    if isinstance(v, Set): return "{" + ", ".join(map(show, v)) + "}" if len(v) else "set()"
    if isinstance(v, dict): return "{" + ", ".join(show(a) + ": " + show(b) for a, b in v.items()) + "}"
    if isinstance(v, tuple): return "(" + ", ".join(map(show, v)) + ")"
    if isinstance(v, P): return f"P(k={show(v.k)}, v={show(v.v)}, b={show(v.b)}, l={show(v.l)})"
    return v.name if v.name == "N" else f"{v.name}({show(v.x)})"
class Discard(Exception): pass
steps = [0]
def tick():
    steps[0] += 1
    if steps[0] > 20000: raise Discard()
def cap(s):
    if len(s) > 3000: raise Discard()
    return s
def capb(n):
    if n.bit_length() > 1500: raise Discard()
    return n
def out(*a):
    tick(); print(cap(" ".join(show(x, True) for x in a)))
def opt(x, f): return f() if x is None else x
'''

class Node:
    """A statement: a line in both languages, or heads with blocks."""
    def __init__(self, z=None, p=None, parts=None): self.z, self.p, self.parts = z, p, parts
    def text(self, lang, depth):
        pad = "    " * depth; i = 0 if lang == "z" else 1
        if self.parts is None: return [pad + line for line in (self.z, self.p)[i].split("\n") if line]
        lines = []
        for k, (zh, ph, body) in enumerate(self.parts):
            inner = [line for n in body for line in n.text(lang, depth + 1)]
            if lang == "z": lines += [pad + ("} " if k else "") + zh + " {"] + inner
            else: lines += [pad + ph + ":"] + (inner or [pad + "    pass"])
        return lines + ([pad + "}"] if lang == "z" else [])

class Fn:
    def __init__(self, name, params, ret, body, depth): self.name, self.params, self.ret, self.body, self.depth = name, params, ret, body, depth
    def z(self):
        ps = [f"{n}: {Z[t]}" for n, t in self.params] + (["deep: int"] if self.depth else [])
        return f"fn {self.name}({', '.join(ps)})" + (f" -> {Z[self.ret]}" if self.ret else "") + " {\n" + "\n".join(x for n in self.body for x in n.text("z", 1)) + "\n}"
    def p(self):
        ps = [n for n, t in self.params] + (["deep"] if self.depth else [])
        return f"def {self.name}({', '.join(ps)}):\n    global gs, gb, gm\n    tick()\n" + "\n".join(x for n in self.body for x in n.text("p", 1))

class Make:
    def __init__(self, seed):
        self.r = random.Random(seed); self.n = 0; self.fns = []; self.vars = []; self.pure = True; self.loop = 0; self.locked = set(); self.funs = []; self.ret = None; self.lean = False; self.params = []; self.under = None; self.lists = {}; self.holds = False

    # ---- names
    def new(self, t): self.n += 1; return f"{t.lower()}{self.n}"
    def some(self, t, change=False):
        c = [n for n, u, w in self.vars if u == t and not (change and (not w or n in self.locked))]
        return self.r.choice(c[-6:] if self.r.random() < .6 else c) if c else None
    def key(self):
        s = self.some("S")
        if s and self.r.random() < .15: return s, s
        k = self.r.choice(KEYS); return f'"{k}"', f'"{k}"'
    def lit(self, t):
        r = self.r
        if t == "I": k = str(r.randrange(0, 9)); return k, k
        if t == "S":
            n = r.choice([0, 1, 2, 2, 3, 3, 5, 8, 20, 46, 47, 48, 49, 50, 70]); s = "".join(r.choice("abc/ x,") if r.random() < .8 else r.choice("'Z-7") for _ in range(n)); return f'"{s}"', f'"{s}"'
        if t == "B":
            k = r.choice([r.randrange(-9, 30), r.randrange(2 ** 62, 2 ** 66), -r.randrange(2 ** 100, 2 ** 130), r.randrange(2 ** 250, 2 ** 260), r.randrange(2 ** 300)])
            return f"big({k})" if abs(k) < 2 ** 63 else f"({k})", f"({k})"
        if t == "L": k = "[" + ", ".join(str(r.randrange(-5, 40)) for _ in range(r.choice([1, 2, 3, 7, 8, 9, 12]))) + "]"; return k, k
        if t == "LS": v = [self.lit("S") for _ in range(r.choice([1, 2, 3, 9]))]
        if t == "LS": return "[" + ", ".join(a for a, b in v) + "]", "[" + ", ".join(b for a, b in v) + "]"
        return self.make(t, 9)
    def make(self, t, d):
        """A new value of a type that has parts."""
        r = self.r; e = (lambda u: self.e(u, d + 1)) if d < 3 else (lambda u: self.atom(u))
        def join(pairs, a, b): return a + ", ".join(x for x, y in pairs) + b, a + ", ".join(y for x, y in pairs) + b
        if t in MAPS:
            v = [(k, e(MAPS[t])) for k in r.sample(KEYS[:3] + ["a", "b", "cc"], r.choice([1, 1, 2, 3, 5]))]
            return join([(f'"{k}": {x}', f'"{k}": {y}') for k, (x, y) in v], "{", "}")
        if t in ("SS", "SI"): return (lambda x: (f"({x[0]})", "Set([" + x[1][1:-1] + "])"))(join([e(t[1] if t == "SI" else "S") for _ in range(r.choice([1, 2, 3, 5, 9]))], "{", "}"))
        if t == "LS": return join([e("S") for _ in range(r.randrange(1, 4))], "[", "]")
        if t == "L": return join([e("I") for _ in range(r.randrange(1, 10))], "[", "]")
        if t == "P": return join([e("S"), e("S"), e("B"), e("L")], "P(", ")")
        if t == "T": return join([e("S"), e("B")], "(", ")")
        if t == "E":
            if r.random() < .1: return "N", "N"
            u = r.choice("SB"); return join([e(u)], "T(" if u == "S" else "G(", ")")
        if t == "OS": m = self.some("M") or self.lit("M"); m = (m, m) if isinstance(m, str) else m; k = self.key(); return f"{m[0]}.get({k[0]})", f"{m[1]}.get({k[1]})"
        if t == "OB": m = self.some("MB") or self.lit("MB"); m = (m, m) if isinstance(m, str) else m; k = self.key(); return f"{m[0]}.get({k[0]})", f"{m[1]}.get({k[1]})"
        return self.lit(t)
    def atom(self, t):
        v = self.some(t)
        if v and self.r.random() < .85: return v, v
        return self.lit(t)

    # ---- expressions: (text in Zepto, text in Python)
    def e(self, t, d=0):
        if self.lean:
            if d > 1: return self.atom(t)
            v = self.some(t); k = self.r.randrange(10)
            if d == 0 and k < 5 and t in MAPS.values(): return self.from_map(t, 1) or self.atom(t)
            if t in ("S", "B") and k < 8: return (self.text(1) if t == "S" else self.number(1)) or self.atom(t)
            if v and k < 9: return v, v
        if d > 2 or self.r.random() < (.25 if d == 0 else .5): return self.atom(t)
        for _ in range(9):
            x = self.chosen(t, d)
            if x: return x
        return self.atom(t)
    def chosen(self, t, d):
        r = self.r; e = lambda u: self.e(u, d + 1)
        common = [self.fork] * 2 + [self.from_map] * 3 + [self.call] * 2 + [self.by_match, self.by_block, self.from_part]
        if t in MAPS or t in ("P", "E", "T", "OS", "OB", "LS", "L", "SS", "SI"): common += [lambda t, d: self.make(t, d)] * (5 if t in ("OS", "OB") else 3)
        if t == "I": k = r.randrange(9)
        if t == "I":
            s, b, l = e("S"), e("B"), e("L")
            return [(f"len({s[0]})", f"len({s[1]})"), (f"len({l[0]})", f"len({l[1]})"), (f'{self.dot(s[0])}.count("a")', f'{self.dot(s[1])}.count("a")'), (f'{self.dot(s[0])}.find("b")', f'{self.dot(s[1])}.find("b")'),
                    (f"int({b[0]} % 97)", f"({b[1]} % 97)"), (f"(sum({l[0]}) % 50)", f"(sum({l[1]}) % 50)"), (f"cmp1({s[0]})", f"cmp1({s[1]})") if False else (f"len({s[0]})", f"len({s[1]})"), self.lit("I"), self.atom("I")][k]
        if t == "S" and r.random() < .55: return self.text(d)
        if t == "B" and r.random() < .55: return self.number(d)
        if t == "L" and r.random() < .5:
            a, b = e("L"), e("L"); i, j = r.randrange(0, 3), r.choice([-1, 2, 5, 8]); x = self.new("q")
            return r.choice([(f"{a[0]}[{i}:]", f"{a[1]}[{i}:]"), (f"{a[0]}[:{j}]", f"{a[1]}[:{j}]"), (f"{a[0]}[::-1]", f"{a[1]}[::-1]"), (f"({a[0]} + {b[0]})", f"capl({a[1]} + {b[1]})"), (f"{a[0]}.copy()", f"{a[1]}.copy()"),
                             (f"sorted({a[0]})", f"sorted({a[1]})"), (f"[{x} + 1 for {x} in {a[0]}]", f"[{x} + 1 for {x} in {a[1]}]")])
        if t == "LS" and r.random() < .5:
            s, a, b = e("S"), e("LS"), e("LS"); x = self.new("q"); i = r.randrange(0, 3); m = self.some("M")
            c = [(f'{self.dot(s[0])}.split(",")', f'{self.dot(s[1])}.split(",")'), (f'{self.dot(s[0])}.split("a")', f'{self.dot(s[1])}.split("a")'), (f"{a[0]}[{i}:]", f"{a[1]}[{i}:]"), (f"({a[0]} + {b[0]})", f"capl({a[1]} + {b[1]})"), (f"sorted({a[0]})", f"sorted({a[1]})"),
                 (f"[{x} + {s[0]} for {x} in {a[0]}]", f"[cap({x} + {s[1]}) for {x} in {a[1]}]"), (f"[{x}[1:] for {x} in {a[0]}]", f"[{x}[1:] for {x} in {a[1]}]"), (f"list({s[0]})", f"list({s[1]})")]
            if m: c += [(f"{m}.values()", f"list({m}.values())"), (f"{m}.keys()", f"list({m}.keys())")]
            return r.choice(c)
        if t in ("SS", "SI") and r.random() < .5: a, b = e(t), e(t); o = r.choice("||-&"); return f"({a[0]} {o} {b[0]})", f"({a[1]} {o} {b[1]})"
        if (t in MAPS or t in ("SS", "SI")) and r.random() < .3: a = e(t); return f"{self.dot(a[0])}.copy()", f"{self.dot(a[1])}.copy()"
        return r.choice(common)(t, d)
    def dot(self, x): return f"({x})" if x[0] in "-{" else x
    def text(self, d):
        r = self.r; a, b = self.e("S", d + 1), self.e("S", d + 1); x = [self.dot(q) for q in a]; k = r.randrange(24); n = r.choice([0, 3, 9, 30, 47, 48, 49, 60]); i = r.randrange(0, 3); j = r.choice([-1, -2, 1, 4, 48])
        if k < 3: return f"{x[0]}[{i}:]", f"{x[1]}[{i}:]"
        if k < 5: return f"{x[0]}[:{j}]", f"{x[1]}[:{j}]"
        if k == 5: return f"{x[0]}[{i}:{j}]", f"{x[1]}[{i}:{j}]"
        if k < 9: return f"({a[0]} + {b[0]})", f"cap({a[1]} + {b[1]})"
        if k == 9: return f"({a[0]} + {b[0]})[:{n}]", f"cap({a[1]} + {b[1]})[:{n}]"
        if k == 10:
            u, v = self.atom("S"), self.atom("B"); q = lambda y: y if y.isidentifier() else None
            if q(u[0]) and q(v[0]): w = r.choice(["", ":>9", ":<5"]); return f'f"{{{u[0]}{w}}}-{{{v[0]}}}"', f'cap(f"{{{u[1]}{w}}}-{{{v[1]}}}")'
            return None
        if k == 11: return f"{x[0]} * {i}" if False else f"({a[0]} * {i})", f"cap({a[1]} * {i})"
        if k == 12: m = r.choice(["strip()", "upper()", "lower()", 'lstrip("a")', 'rstrip(" ")', 'strip("/")', 'replace("a", "bb")', 'replace("/", "")', 'removeprefix("a")', 'removesuffix("/")']); return f"{x[0]}.{m}", f"cap({x[1]}.{m})"
        if k == 13: m = r.choice([f"ljust({n})", f'rjust({n}, ".")', f"zfill({n})"]); return f"{x[0]}.{m}", f"{x[1]}.{m}"
        if k == 14: v = self.e("B", d + 1); return f"str({v[0]})", f"str({v[1]})"
        if k == 15: v = self.e("I", d + 1); return f"str({v[0]})", f"str({v[1]})"
        if k == 16: f = r.choice(["min", "max"]); return f"{f}({a[0]}, {b[0]})", f"{f}({a[1]}, {b[1]})"
        if k == 17: v = self.e("LS", d + 1); s = r.choice(["", "/", ", "]); return f'"{s}".join({v[0]})', f'cap("{s}".join({v[1]}))'
        if k == 18 and self.funs: h = r.choice(self.funs); return f"{h}({a[0]})", f"{h}({a[1]})"
        if k == 19 and self.funs: h = r.choice(self.funs); return f"twice({h}, {a[0]})", f"twice({h}, {a[1]})"
        if k == 20: return f"same({a[0]})", f"same({a[1]})"
        if k == 21: v = self.some("P"); return (f"{v}.both({a[0]})", f"{v}.both({a[1]})") if v else None
        if k == 22: v = self.some("P"); return (f"{v}.swap()", f"{v}.swap()") if v else None
        if k == 23 and not self.pure: return "gs", "gs"
        return f"{x[0]}[1:]", f"{x[1]}[1:]"
    def number(self, d):
        r = self.r; a, b = self.e("B", d + 1), self.e("B", d + 1); k = r.randrange(13); n = r.choice([2, 3, 7, 1000, -3, 2 ** 40, 2 ** 70, 10 ** 30]); i = r.randrange(0, 70)
        if k < 3: return f"({a[0]} + {b[0]})", f"capb({a[1]} + {b[1]})"
        if k < 5: return f"({a[0]} - {b[0]})", f"capb({a[1]} - {b[1]})"
        if k < 7: return f"({a[0]} * {b[0]})", f"capb({a[1]} * {b[1]})"
        if k == 7: return f"({a[0]} // {n})", f"({a[1]} // {n})"
        if k == 8: return f"({a[0]} % {n})", f"({a[1]} % {n})"
        if k == 9: return f"(-{a[0]})", f"(-{a[1]})"
        if k == 10: return f"abs({a[0]})", f"abs({a[1]})"
        if k == 11: f = r.choice(["min", "max"]); return f"{f}({a[0]}, {b[0]})", f"{f}({a[1]}, {b[1]})"
        return f"({a[0]} << {i})", f"capb({a[1]} << {i})"
    def cond(self, d=1):
        r = self.r; a, b = self.e("S", d + 1), self.e("S", d + 1); u, v = self.e("B", d + 1), self.e("B", d + 1); k = r.randrange(11); n = r.choice([0, 1, 2, 3, 10, 47, 48]); m = self.some(r.choice(list(MAPS))) or self.some("M"); i = self.e("I", d + 1)
        if k == 0: return f"{a[0]} == {b[0]}", f"{a[1]} == {b[1]}"
        if k == 1: return f"{a[0]} < {b[0]}", f"{a[1]} < {b[1]}"
        if k == 2: return f"len({a[0]}) > {n}", f"len({a[1]}) > {n}"
        if k == 3: return f"{u[0]} < {v[0]}", f"{u[1]} < {v[1]}"
        if k == 4: return f"{u[0]} % 2 == 0", f"{u[1]} % 2 == 0"
        if k == 5: return f'{self.dot(a[0])}.startswith("a")', f'{self.dot(a[1])}.startswith("a")'
        if k == 6: return f'"b" in {a[0]}', f'"b" in {a[1]}'
        if k == 7: return f"{i[0]} % 2 == 1", f"{i[1]} % 2 == 1"
        if k == 8 and d < 3: x, y = self.cond(d + 1), self.cond(d + 1); o = r.choice(["and", "or"]); return f"({x[0]}) {o} ({y[0]})", f"({x[1]}) {o} ({y[1]})"
        q = self.some("SS"); n = self.some("SI")
        if q and r.random() < .5: return f"{a[0]} in {q}", f"{a[1]} in {q}"
        if n and r.random() < .5: return f"{i[0]} in {n} and len({n}) > 1", f"{i[1]} in {n} and len({n}) > 1"
        if m: q = self.key(); return f"{q[0]} in {m}", f"{q[1]} in {m}"
        return f'{a[0]} != ""', f'{a[1]} != ""'
    def fork(self, t, d):
        c, a, b = self.cond(d + 1), self.e(t, d + 1), self.e(t, d + 1)
        return f"(if {c[0]} {{ {a[0]} }} else {{ {b[0]} }})", f"({a[1]} if {c[1]} else {b[1]})"
    def by_block(self, t, d):
        """An `if` whose blocks have variables of their own."""
        c, u = self.cond(d + 1), self.r.choice("SB"); a = self.e(u, d + 1); x = self.new("w"); old = list(self.vars); self.vars += [(x, u, False)] * 2
        y = self.e(t, d + 1); self.vars = old; b = self.e(t, d + 1)
        return f"(if {c[0]} {{ let {x} = {a[0]}; {y[0]} }} else {{ {b[0]} }})", f"((lambda {x}: {y[1]})({a[1]}) if {c[1]} else {b[1]})"
    def from_map(self, t, d):
        r = self.r; k = self.key(); a = self.e(t, d + 1)
        if t in ("OS", "OB"): return self.make(t, d)
        for m, v in MAPS.items():
            if v == t and self.some(m):
                m = self.some(m); how = r.randrange(8)
                if how < 4: return f"({m}.get({k[0]}) ?? {a[0]})", f"opt({m}.get({k[1]}), lambda: {a[1]})"
                if how == 4: return f"{m}.get({k[0]}, {a[0]})", f"{m}.get({k[1]}, {a[1]})"
                if how == 5: return f"(if {k[0]} in {m} {{ {m}[{k[0]}] }} else {{ {a[0]} }})", f"({m}[{k[1]}] if {k[1]} in {m} else {a[1]})"
                x = self.new("w")
                if how == 6: return f"(match {m}.get({k[0]}) {{ none => {a[0]}, {x} => {x} }})", f"(lambda {x}: {a[1]} if {x} is None else {x})({m}.get({k[1]}))"
                return f"({m}.get({k[0]}) ?? {a[0]})", f"opt({m}.get({k[1]}), lambda: {a[1]})"
        return None
    def from_part(self, t, d):
        r = self.r; a = self.e(t, d + 1); c = []
        for n, u, w in self.vars[-20:]:
            if u == "P" and t in ("S", "B", "L"): c += [(f"{n}.{f}",) * 2 for f in dict(S="kv", B="b", L="l")[t]]
            if u == "T" and t in ("S", "B"): c.append((f"{n}.{'SB'.index(t)}", f"{n}[{'SB'.index(t)}]"))
            if u == "MP" and t in ("S", "B", "L"): f = dict(S="v", B="b", L="l")[t]; k = self.key(); p = self.make("P", 3); c.append((f"({n}.get({k[0]}) ?? {p[0]}).{f}", f"opt({n}.get({k[1]}), lambda: {p[1]}).{f}"))
            if u == "O" + t: c += [(f"({n} ?? {a[0]})", f"opt({n}, lambda: {a[1]})"), (f"(if {n} != none {{ {n} }} else {{ {a[0]} }})", f"opt({n}, lambda: {a[1]})")]
            if u == "LS" and t == "S": i = r.randrange(0, 3); c.append((f"(if len({n}) > {i} {{ {n}[{i}] }} else {{ {a[0]} }})", f"({n}[{i}] if len({n}) > {i} else {a[1]})"))
        return r.choice(c) if c else None
    def by_match(self, t, d):
        r = self.r; a, b = self.e(t, d + 1), self.e(t, d + 1); n = self.some("E"); x = self.new("w")
        if n and t in ("S", "B"):
            y = self.new("w"); s = (f"{x}" if t == "S" else f"big(len({x}))", f"{x}" if t == "S" else f"len({x})"); g = (f"{y}" if t == "B" else f"str({y})",) * 2
            return f"(match {n} {{ T({x}) => {s[0]}, G({y}) => {g[0]}, N => {a[0]} }})", f"((lambda {x}: {s[1]})({n}.x) if {n}.name == 'T' else (lambda {y}: {g[1]})({n}.x) if {n}.name == 'G' else {a[1]})"
        i = self.e("I", d + 1); c = self.e(t, d + 1)
        if t == "S" and r.random() < .5: s = self.e("S", d + 1); return f'(match {s[0]} {{ "a" | "b" => {a[0]}, "" => {b[0]}, {x} => {x} }})', f'(lambda {x}: {a[1]} if {x} in ("a", "b") else {b[1]} if {x} == "" else {x})({s[1]})'
        return f"(match {i[0]} {{ 0 => {a[0]}, 1 | 2 => {b[0]}, _ => {c[0]} }})", f"(lambda {x}: {a[1]} if {x} == 0 else {b[1]} if {x} in (1, 2) else {c[1]})({i[1]})"
    def call(self, t, d, f=None):
        c = [g for g in self.fns if g.ret == t]
        if f is None:
            if not c or self.loop > 1: return None
            f = self.r.choice(c)
        a = [self.e(u, d + 1) for n, u in f.params]; deep = ["2"] if f.depth else []
        return f"{f.name}({', '.join([x for x, y in a] + deep)})", f"{f.name}({', '.join([y for x, y in a] + deep)})"

    # ---- statements
    def let(self, t, x=None, d=0):
        n = self.new(t); x = x or self.e(t, d); note = f": {Z[t]}" if t in ("OS", "OB") or self.r.random() < .3 else ""
        self.vars.append((n, t, True)); return Node(f"let {n}{note} = {x[0]}", f"{n} = {x[1]}")
    def block(self, n, loop=0):
        old, funs = list(self.vars), list(self.funs); self.loop += loop; b = [self.stmt() for _ in range(n)]; self.loop -= loop; self.vars, self.funs = old, funs
        return [s for s in b if s]
    def stmt(self):
        r = self.r; k = r.randrange(30)
        if self.lean and self.holds and k in (27, 28):  # a list, a map or a set is kept now and then, on a way that is taken or not
            x = self.change(); c = self.cond(); return Node(parts=[(f"if {c[0]}", f"if {c[1]}", [x])]) if r.random() < .6 else x
        if self.lean:
            t = r.choice("SSSB"); v = self.some(t); w = self.some(t, True)
            if k < 5 and v: return self.let(t, (v, v))
            if k < 7 and self.loop < 2 and self.fns: return self.hand_on()
            if k < 10: return self.let(t)
            if k < 13 and w: x = self.e(t); return Node(f"{w} = {x[0]}", f"{w} = {x[1]}")
            if k < 15: a, b = self.new("n"), self.some("S"); return self.count(a, b) if b else self.say()
            if k < 17 and self.loop < 2: return self.shrink()
            if k < 21 and self.loop < 1: return self.nest()
            if k < 23 and self.loop < 2: return self.repeat()
            if k < 26: return self.say()
        if k < 5:
            t = r.choice("SSSBBL"); v = self.some(t)
            if v: return self.let(t, (v, v))  # a second name
        if k < 9: return self.let(r.choice(VALUES))
        if k < 14:
            t = r.choice(["S", "S", "S", "B", "B", "L", "M", "P", "OS", "E", "T", "ML"]); v = self.some(t, True)
            if v: x = self.e(t); return Node(f"{v} = {x[0]}", f"{v} = {x[1]}")
        if k == 14:
            t = r.choice("SSBL"); a, b = self.some(t, True), self.some(t, True)
            if a and b and a != b: return Node(f"{a}, {b} = {b}, {a}", f"{a}, {b} = {b}, {a}")
        if k == 15:
            v = self.some("S", True); x = self.e("S")
            if v: return Node(f"{v} += {x[0]}", f"{v} = cap({v} + {x[1]})")
        if k == 16: return self.change()
        if k == 17: a, b = self.new("s"), self.new("b"); x = self.e("T"); self.vars += [(a, "S", True), (b, "B", True)]; return Node(f"let {a}, {b} = {x[0]}", f"{a}, {b} = {x[1]}")
        if k < 20: return self.say()
        if k < 23 and self.loop < 2: return self.shrink()
        if k < 26 and self.loop < 2: return self.repeat()
        if k == 26 and not self.loop and self.r.random() < .5:
            h, q = self.new("h"), self.new("q"); old = list(self.vars); self.vars.append((q, "S", False)); funs, self.funs = self.funs, []; x = self.e("S", 1); self.vars, self.funs = old, funs + [h]
            return Node(f"let {h} = ({q}: str) => {x[0]}", f"{h} = lambda {q}: {x[1]}")
        if k == 27 and self.ret is not None and r.random() < .5:
            c, x = self.cond(), self.e(self.ret); return Node(parts=[(f"if {c[0]}", f"if {c[1]}", [Node(f"return {x[0]}", f"return {x[1]}")])])
        if k == 28 and self.loop: c = self.cond(); w = r.choice(["break", "continue"]); return Node(parts=[(f"if {c[0]}", f"if {c[1]}", [Node(w, w)])])
        c = self.cond(); parts = [(f"if {c[0]}", f"if {c[1]}", self.block(r.randrange(1, 4)))]
        if r.random() < .5: parts.append(("else", "else", self.block(r.randrange(1, 3))))
        return Node(parts=parts)
    def count(self, n, s):
        """A number that grows by the length of a text, so that the text is read but not kept."""
        c = [x for x, t, w in self.vars if t == "I" and w and x not in self.locked]
        if c and self.r.random() < .7: n = self.r.choice(c); return Node(f"{n} += len({s})", f"{n} += len({s})")
        self.vars.append((n, "I", True)); return Node(f"let {n} = len({s})", f"{n} = len({s})")
    def say(self):
        c = [n for n, t, w in self.vars]; v = list(dict.fromkeys(self.r.choice(c) for _ in range(self.r.randrange(1, 5)))) if c else ['"-"']
        return Node(f"print({', '.join(v)})", f"out({', '.join(v)})")
    def shrink(self):
        """A text, a list or a number that gets smaller in a loop, as in the programs that were found."""
        r = self.r; t = r.choice("SSSBL"); v = self.some(t, True)
        if not v: return self.let(t)
        n = r.randrange(0, 3); self.locked.add(v); body = self.block(r.randrange(0, 3), 1); self.locked.discard(v)
        cut = f"{v} = {v} // {r.choice([2, 10, 2 ** 33])}" if t == "B" else f"{v} = {v}[{r.choice(['1:', ':-1', '1:', '2:'])}]"
        head = f"{v} > 3" if t == "B" else f"len({v}) > {n}"
        if t == "S" and r.random() < .4: head = r.choice([f'{v} != ""', f'{v}.endswith("/") and len({v}) > 1', f'len({v}) > {n} and "a" in {v}', f'{v}.startswith("a")'])
        step = Node(cut, f"tick(); {cut}"); return Node(parts=[(f"while {head}", f"while {head}", [step] + body if r.random() < .6 or any(True for _ in body if "continue" in "\n".join(_.text("z", 0))) else body + [step])])
    def straight(self, f):
        a = [self.straight_on(u) for n, u in f.params]; deep = ["2"] if f.depth else []
        return f"{f.name}({', '.join([x for x, y in a] + deep)})", f"{f.name}({', '.join([y for x, y in a] + deep)})"
    def straight_on(self, t):
        """An argument as it came: a parameter of this function (so a value goes through two and three functions), or out of a map or a list."""
        k = self.r.random(); own = [n for n, u in self.params if u == t]
        if t in self.lists and k < .3: x = f"{self.lists[t]}[{self.r.randrange(3)}]"; return x, x
        if own and k < .45: n = self.r.choice(own); return n, n
        if k < .85 and t in ("S", "B", "L", "P"): return self.from_map(t, 1) or self.from_part(t, 1) or self.e(t, 1)
        return self.e(t, 1)
    def hand_on(self):
        """A call of an earlier function whose texts and numbers come straight out of a map or a list."""
        f = self.under or self.r.choice(self.fns[-2:]); a = [self.straight_on(u) for n, u in f.params]
        if self.under:  # one parameter goes on as it is
            for j, (n, u) in enumerate(f.params):
                own = [n for n, v in self.params if v == u]
                if u in ("S", "B", "L", "M", "SS", "MB", "ML", "SI") and own: a[j] = (own[0], own[0]); break
        deep = ["1"] if f.depth else []
        return self.let(f.ret, (f"{f.name}({', '.join([x for x, y in a] + deep)})", f"{f.name}({', '.join([y for x, y in a] + deep)})"))
    def nest(self):
        """An outer loop gives a value its second name, an inner one goes on with the first: where the second name begins, the value lies in the
        place that the inner loop writes to, and must move away."""
        r = self.r; t = r.choice("SSSBB"); x = self.some(t, True)
        if not x: return self.let(t, self.from_map(t, 1))
        others = [n for n, u, w in self.vars if u == t and w and n != x and n not in self.locked]; i, j = self.new("i"), self.new("i"); old = list(self.vars); self.locked.add(x); first = self.block(1, 1) if r.random() < .3 else []
        if others and r.random() < .5: y = r.choice(others); body = [Node(f"{y} = {x}", f"{y} = {x}")]
        else: body = [self.let(t, (x, x))]; y = self.vars[-1][0]
        if r.random() < .4: c = self.cond(); body = [Node(parts=[(f"if {c[0]}", f"if {c[1]}", body)])] if self.vars == old else body
        body = first + body
        w = self.some(t) or x; n = r.randrange(1, 9)
        steps = [f"{x}[1:]", f"{x}[1:]", f'{x} + "c"', f'"d" + {x}', f"{x}[:-1]", f"{w}[:9] + {x}[1:]", f'{x}[{n}:] + {x}[:{n}]'] if t == "S" else [f"{x} * 3 + {j}", f"{x} // 3", f"{x} - 1", f"{x} + {n}", f"-{x}", f"{x} * {x} % {10 ** 20 + 39}"]
        go = r.choice(steps); inner = [Node(f"{x} = {go}", f"tick(); {x} = {'cap' if t == 'S' else 'capb'}({go})")]
        if r.random() < .4: inner += self.block(1, 1)
        if r.random() < .3: c = self.cond(); inner.append(Node(parts=[(f"if {c[0]}", f"if {c[1]}", [Node("break", "break")])]))
        a, b = r.randrange(2, 5), r.randrange(2, 5); h = f"for {j} in range({b})"; body.append(Node(parts=[(h, h, inner)]))
        body += [Node(f"print({y}, {x})", f"out({y}, {x})")] if r.random() < .5 else [self.count(self.new("n"), y) if t == "S" else self.say()]
        self.locked.discard(x); self.vars = old; h = f"for {i} in range({a})"
        return Node(parts=[(h, h, [Node("", "tick()")] + body)])
    def repeat(self):
        r = self.r; k = r.randrange(5); i = self.new("i"); old = list(self.vars); t = Node("", "tick()")
        if k == 0:
            n = r.randrange(1, 5); c = self.cond() if r.random() < .3 else None; self.vars.append((i, "I", False)); body = self.block(r.randrange(1, 4), 1); self.vars = old + [(i, "I", False)]
            return Node(parts=[(f"for {i} in range({n})", f"for {i} in range({n})", [t] + ([Node(parts=[(f"if {c[0]}", f"if {c[1]}", [Node("break", "break")])])] if c else []) + body)]) if self.close(old) else None
        if k == 1: a = self.e("S", 1); self.vars.append((i, "S", False)); h = (f"for {i} in ({a[0]})[:5]", f"for {i} in ({a[1]})[:5]")
        elif k == 2: a = self.e("LS", 1); self.vars.append((i, "S", False)); h = (f"for {i} in ({a[0]})[:4]", f"for {i} in ({a[1]})[:4]")
        elif k == 3:
            u = r.choice(list(MAPS)); m = self.some(u)
            if not m: return self.let(u)
            j = self.new("j"); self.vars += [(i, "S", False), (j, MAPS[u], False)]; h = (f"for {i}, {j} in {m}.copy().items()", f"for {i}, {j} in list({m}.items())")
        else: a = self.e("L", 1); self.vars.append((i, "I", False)); h = (f"for {i} in ({a[0]})[:4]", f"for {i} in ({a[1]})[:4]")
        body = self.block(r.randrange(1, 4), 1); self.vars = old
        return Node(parts=[(h[0], h[1], [t] + body)])
    def close(self, old): self.vars = old; return True
    def change(self):
        """Something is changed or kept: the value must move to the heap."""
        r = self.r; c = []; k = self.key()
        for n, t, w in self.vars[-25:]:
            if n in self.locked: continue
            if t in MAPS: x = self.e(MAPS[t], 1); c.append((f"{n}[{k[0]}] = {x[0]}", f"{n}[{k[1]}] = {x[1]}")); c.append((f"{n}.pop({k[0]}, {x[0]})", f"{n}.pop({k[1]}, {x[1]})"))
            if t == "L": i = self.e("I", 1); c += [(f"{n}.append({i[0]})", f"{n}.append({i[1]})"), (f"{n}.sort()", f"{n}.sort()"), (f"if len({n}) > 0 {{ {n}.pop() }}", f"if len({n}) > 0: {n}.pop()")]
            if t == "LS": x = self.e("S", 1); c += [(f"{n}.append({x[0]})", f"{n}.append({x[1]})")] * 2
            if t in ("SS", "SI"): x = self.e(t[1] if t == "SI" else "S", 1); c += [(f"{n}.{f}({x[0]})", f"{n}.{f}({x[1]})") for f in ("add", "add", "discard")]
            if t in HOLD and (not self.pure or self.holds): c += [(f"{HOLD[t]}.append({n})", f"{HOLD[t]}.append({n})")] * 3
            if t == "M" and (not self.pure or self.holds): c.append((f"gm = {n}", f"gm = {n}"))
            if t == "P": x, y = self.e("S", 1), self.e("B", 1); f = r.choice("kv"); c += [(f"{n}.{f} = {x[0]}", f"{n}.{f} = {x[1]}"), (f"{n}.b = {y[0]}", f"{n}.b = {y[1]}")]
        if not self.pure:
            x, y, l = self.e("S", 1), self.e("B", 1), self.e("L", 1)
            c += [(f"kept.append({x[0]})", f"kept.append({x[1]})"), (f"gs = {x[0]}", f"gs = {x[1]}"), (f"gb = {y[0]}", f"gb = {y[1]}"), (f"keptb.append({y[0]})", f"keptb.append({y[1]})"), (f"keptl.append({l[0]})", f"keptl.append({l[1]})")] * 2
        if not c: return self.say()
        z, p = r.choice(c); return Node(z, p)

    # ---- the program
    def function(self, under=None):
        """under: the function that this one calls with one of its own parameters."""
        r = self.r; self.under = under; name = f"f{len(self.fns)}"; params = [(self.new("a"), r.choice(PARAMS)) for _ in range(r.randrange(1, 5))]; depth = r.random() < .15
        self.vars = [(n, t, True) for n, t in params]; self.pure = r.random() < .6; self.ret = r.choice(["S", "S", "S", "B", "B", "L", "M", "P", "OS", "OB", "T", "E", "LS"]); self.funs = []; self.locked = set()
        self.lean = r.random() < .75 or under is not None
        if self.lean:
            self.pure = True; depth = r.random() < .3; self.holds = r.random() < .6; self.ret = r.choice(["S", "S", "B", "I", "M", "SS", "L", "MB"] if self.holds else ["S", "S", "B", "I"])
            params = [(n, r.choice(["M", "M", "M", "MB", "MB", "MP", "ML", "S", "S", "B", "SS", "SS", "SI", "L"])) for n, t in params[:3]]
            if under: params = [(params[0][0], ([t for n, t in under.params if t in ("S", "B", "L", "M", "SS", "MB", "ML", "SI")] or ["S"])[0])] + params[1:]
            self.vars = [(n, t, True) for n, t in params]
        self.params = params; me = Fn(name, params, self.ret, [], depth); body = []; pass_on = r.randrange(0, 3) if under else r.randrange(0, 6) if self.lean and self.fns and r.random() < .7 else -1
        for i in range(r.randrange(3, 8) if self.lean else r.randrange(3, 11)):
            s = self.hand_on() if i == pass_on else None
            if s is None and self.lean and i < 3 and r.random() < .7:  # a value out of a map, its second name, and it gets smaller
                t = r.choice("SSSB"); v = self.some(t)
                if i == 0 and any(MAPS.get(u) == t for n, u in params): s = self.let(t, self.from_map(t, 1))
                if i == 1 and v: s = self.let(t, (v, v))
                if i == 2: s = self.shrink() if r.random() < .5 else self.nest()
            s = s or self.stmt()
            if s: body.append(s)
            if depth and i == 2:
                a = [self.straight_on(u) if self.lean else self.e(u, 1) for n, u in params]; v = self.new("r"); x = self.e(self.ret, 1); self.vars.append((v, self.ret, True))
                note = f": {Z[self.ret]}"
                body += [Node(f"let {v}{note} = {x[0]}", f"{v} = {x[1]}"), Node(parts=[("if deep > 0", "if deep > 0", [Node(f"{v} = {name}({', '.join([x for x, y in a] + ['deep - 1'])})", f"{v} = {name}({', '.join([y for x, y in a] + ['deep - 1'])})")])])]
        body.append(self.say()); x = self.e(self.ret); body.append(Node(f"return {x[0]}", f"return {x[1]}")); me.body = body; self.fns.append(me); self.lean = False; self.holds = False; self.params = []; self.under = None
    def main(self):
        r = self.r; self.vars = []; self.pure = False; self.ret = None; self.funs = []; self.locked = set(); body = []
        for t in r.sample(["S", "B", "L", "M", "MB", "ML", "MP", "P", "OS", "SS", "SI", "LS"], 8): body.append(self.let(t, None if t in ("OS",) else self.make(t, 1) if t not in ("S", "B") else self.lit(t)))
        for t in ("S", "B", "L"):  # nobody changes these, so an index is always right
            n = self.new("fix"); v = [self.lit(t) for _ in range(3)]; self.lists[t] = n; body.append(Node(f"let {n} = [{', '.join(x for x, y in v)}]", f"{n} = [{', '.join(y for x, y in v)}]"))
        for f in self.fns + r.sample(self.fns, len(self.fns)):
            x = self.call(f.ret, 1, f) if r.random() < .6 else self.straight(f)
            if r.random() < .5: body.append(Node(f"print({x[0]})", f"out({x[1]})"))
            else: body.append(self.let(f.ret, x)); body.append(self.say())
            if r.random() < .6: body.append(self.change())  # what was handed over changes afterwards: whoever kept it must see that
        c = [n for n, t, w in self.vars]
        for i in range(0, len(c), 5): body.append(Node(f"print({', '.join(c[i:i + 5])})", f"out({', '.join(c[i:i + 5])})"))
        for x in ("kept, keptb, keptl, gs, gb", "keptm, keptmb, keptml, gm", "keptss, keptsi, keptls"): body.append(Node(f"print({x})", f"out({x})"))
        self.fns.append(Fn("main", [], None, body, False))

def program(seed):
    m = Make(seed)
    for _ in range(m.r.randrange(2, 5)): m.function()
    if m.r.random() < .6:  # a value goes through three functions, sometimes four
        for _ in range(m.r.choice([2, 2, 3])): m.function(m.fns[-1])
    m.main(); return m.fns
def zepto(fns): return PRELUDE_Z + "\n".join(f.z() for f in fns) + "\n"
def python(fns): return PRELUDE_P + "def capl(l):\n    if len(l) > 600: raise Discard()\n    return l\n" + "\n".join(f.p() for f in fns) + "\n"
def right(fns):
    """What the program prints, or None if it is too long to be of use."""
    env = {}; out = io.StringIO(); old = sys.getrecursionlimit()
    try: code = compile(python(fns), "program", "exec")
    except SyntaxError: return None
    try: child = subprocess.run([sys.executable, "-I", "-c", "import sys; exec(compile(sys.stdin.read(), 'program', 'exec'))"], input=python(fns) + "\nmain()\n", capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired: return None  # a program that is made shorter may run without end
    return child.stdout if child.returncode == 0 else ("!" + child.stderr[-300:] if "Discard" not in child.stderr else None)

class Tool:
    def __init__(self, package, rt, rs, work): self.zc = os.path.join(os.path.abspath(package), "bin/zepto"); self.rs = rs and os.path.join(os.path.abspath(rs), "bin/zepto"); self.rt = rt and os.path.abspath(rt); self.work = work
    def one(self, name, text, want, mode):
        """None if the program does what it should, else what it does."""
        src, exe = f"{self.work}/{name}.zepto", f"{self.work}/{name}-{mode}"; env = dict(os.environ); env.pop("ZEPTO_ESCAPE", None)
        with open(src, "w") as f: f.write(text)
        if "check" in mode or "stress" in mode: env["ZEPTO_ESCAPE"] = "check"
        if mode == "stress": env["ZEPTO_RT"] = self.rt
        try:
            b = subprocess.run([self.rs if mode == "releasestress" else self.zc, "build"] + (["--release"] if "release" in mode else []) + [src, "-o", exe], capture_output=True, text=True, env=env, timeout=300)
            if b.returncode: return "BUILD " + (b.stdout + b.stderr).strip()[-500:]
            for step in (["1", "3"] if "stress" in mode else ["0"]):
                r = subprocess.run([exe], capture_output=True, env=dict(env, STRESS=step), timeout=120); out = r.stdout.decode("utf-8", "replace")
                if r.returncode: return f"EXIT {r.returncode} " + r.stderr.decode("utf-8", "replace")[-300:]
                if out != want:
                    a, b = out.split("\n"), want.split("\n"); i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                    return f"WRONG line {i + 1}: {a[i][:200] if i < len(a) else '-'}\n         right: {b[i][:200] if i < len(b) else '-'}"
        except subprocess.TimeoutExpired: return "SLOW"
        finally:
            for f in (exe, exe + ".dSYM"):
                with contextlib.suppress(OSError): os.remove(f)
        return None

def kind(s): return None if s is None else "INTERNAL" if "internal error" in s else s.split()[0]
def shorter(fns, bad, limit=260):
    """Leaves out what is not needed for the same fault."""
    tries = [0]
    def lists(fns):
        todo = [f.body for f in fns]
        while todo:
            b = todo.pop(); yield b
            for n in b:
                if n.parts: todo += [body for z, p, body in n.parts]
    again = True
    while again and tries[0] < limit:
        again = False
        for i in range(len(fns) - 2, -1, -1):
            rest = fns[:i] + fns[i + 1:]; tries[0] += 1
            if bad(rest): fns = rest; again = True
        for b in list(lists(fns)):
            size = max(1, len(b) // 2)
            while size and tries[0] < limit:
                i = len(b) - size
                while i > -size and tries[0] < limit:
                    j = max(i, 0); cut = b[j:i + size]; i -= size
                    if not cut: continue
                    inner = [x for n in cut if n.parts for z, p, body in n.parts for x in body] if len(cut) == 1 else []
                    for new in ([], inner) if inner else ([],):
                        old = list(b); b[j:j + len(cut)] = new; tries[0] += 1
                        if bad(fns): again = True; break
                        b[:] = old
                size //= 2
    return fns

def main():
    a = argparse.ArgumentParser(); a.add_argument("package"); a.add_argument("--n", type=int, default=200); a.add_argument("--seed", type=int, default=1); a.add_argument("--jobs", type=int, default=2)
    a.add_argument("--work"); a.add_argument("--modes", default="plain,check"); a.add_argument("--rt"); a.add_argument("--rs"); a.add_argument("--show", type=int); a.add_argument("--keep", action="store_true"); a.add_argument("--short", type=int, default=3)
    o = a.parse_args()
    if "releasestress" in o.modes and not o.rs or "stress" in o.modes.split(",") and not o.rt: a.error("stress needs --rt, releasestress needs --rs")
    if o.show is not None: f = program(o.show); print(zepto(f)); print("# Python:", (right(f) or "too long").replace("\n", "\n# ")); return 0
    work = o.work or tempfile.mkdtemp(); os.makedirs(work, exist_ok=True); tool = Tool(o.package, o.rt, o.rs, work); count = collections.Counter(); first = collections.defaultdict(list)
    def test(seed):
        fns = program(seed); want = right(fns)
        if want is None: return seed, None, "too long", None
        if want[0:1] == "!": return seed, None, "PYTHON " + want.strip().split("\n")[-1], None
        for mode in o.modes.split(","):
            s = tool.one(f"p{seed}", zepto(fns), want, mode)
            if s: return seed, mode, s, fns
        if not o.keep: os.remove(f"{work}/p{seed}.zepto")
        return seed, None, None, None
    with ThreadPoolExecutor(o.jobs) as pool:
        for seed, mode, s, fns in pool.map(test, range(o.seed, o.seed + o.n)):
            k = "good" if s is None else "too long" if s == "too long" else kind(s) + (f" {mode}" if mode else ""); count[k] += 1
            if k not in ("good", "too long"): first[k].append((seed, mode, s, fns)); print(f"  {k} seed {seed}: {s[:330]}", flush=True)
    for k, found in first.items():
        for seed, mode, s, fns in found[:o.short]:
            if fns is None: continue
            def bad(f):
                want = right(f)
                return want is not None and want[0:1] != "!" and kind(tool.one(f"s{seed}", zepto(f), want, mode)) == kind(s) and (kind(s) != "BUILD" or s[-60:] in (tool.one(f"s{seed}", zepto(f), want, mode) or ""))
            f = shorter(fns, bad); path = f"{work}/short-{seed}-{mode}.zepto"
            with open(path, "w") as out: out.write(zepto(f) + "# right:\n" + "".join(f"# {line}\n" for line in (right(f) or "").split("\n")))
            print(f"  shorter: {path} ({len(zepto(f).splitlines()) - len(PRELUDE_Z.splitlines())} lines)", flush=True)
    print(f"{os.path.basename(os.path.normpath(o.package))} seeds {o.seed}..{o.seed + o.n - 1} {o.modes}: " + ", ".join(f"{v} {k}" for k, v in count.most_common()))
    return 1 if set(count) - {"good", "too long"} else 0

if __name__ == "__main__":
    signal.signal(signal.SIGINT, signal.SIG_DFL); sys.exit(main())
