"""Parts of rows that change while somebody reads them, holds them or runs a method on them: random services against a model in Python.
What the model says (SPEC.md): a part of a row is changed through the row; everything else that is read out of a row is a copy, as it was when it was read; the `self`
of a method is the part itself; evaluation order and `op=` as in Python; what a method leaves behind shares nothing with the row; a route that fails changes nothing.
Every program is a service: steps are routes, their notes and all rows are compared after each, and again after a restart (is every change in the file?).
usage: row_parts.py PACKAGE [--n 40] [--seed 1] [--release] [--rt RT.elf] [--show SEED] [--wait]"""
import argparse, http.client, os, random, shutil, socket, subprocess, sys, tempfile, time
KEYS = ["k", "q", "z"]
Z_HEAD = '''struct In {
    n: int = 0
    t: [int] = []
IN_METHODS}
struct Box {
    n: int = 0
    xs: [int] = []
    ins: [In] = []
    m: {str: int} = {}
    s: {int} = {}
    i: In = In()
BOX_METHODS}
table R { n: int, xs: [int], g: [[int]], m: {str: int}, s: {int}, b: Box, bs: [Box], mb: {str: Box}, ob: Box?, ml: {str: [int]} }
let noted: [str] = []
let kept: [[int]] = []
let steps = 0
fn say(s: str) { noted.append(s) }
fn caught(e: str) {
    eprint(e)  # the test reads there why
    say(if "moved" in e { "MOVED" } else if "in the middle of" in e { "MIDDLE" } else { "caught" })
}
fn tick() {
    steps += 1
    if steps > 400 { fail("too long") }
}
fn si(i: In) -> str { return f"In({i.n}, {i.t})" }
fn sb(b: Box) -> str { return f"Box({b.n}, {b.xs}, {[si(i) for i in b.ins]}, {sorted(b.m.items())}, {sorted(b.s)}, {si(b.i)})" }
fn sl(bs: [Box]) -> str { return str([sb(b) for b in bs]) }
fn sr(r: R) -> str {
    let o = r.ob
    return f"{r.n} {r.xs} {r.g} {sorted(r.m.items())} {sorted(r.s)} {sb(r.b)} {sl(r.bs)} {[(k, sb(b)) for k, b in sorted(r.mb.items(), key=(x: (str, Box)) => x[0])]} {if o == none { "none" } else { sb(o) }} {sorted(r.ml.items())}"
}
fn mk(n: int) -> Box { return Box(n, [n, n + 1], [In(n, [n]), In(n + 1, [])], {"k": n, "q": 1}, {n, 2}, In(n, [n, n])) }
fn see(xs: [int], k: int) -> int {
    say(f"see {xs} {k}")
    return len(xs) + k
}
fn seeb(b: Box, k: int) -> int {
    say(f"seeb {sb(b)} {k}")
    return b.n + k
}
fn push(xs: [int], k: int) -> int {
    xs.append(k)
    return len(xs)
}
fn yes() -> bool { return steps >= 0 }
let turn = 0
fn pause(k: int) -> int {
    let t = turn
    send("pause")
    while turn == t { sleep(0.001) }
    return k
}
fn other(a: R) {
    a.xs.append(70)
    a.b.xs.append(71)
    a.b.n += 100
    a.b.i.t.append(72)
    a.m["o"] = turn
    a.mb["k"] = mk(turn)
    a.g[0].append(73)
    a.s.add(74)
    a.bs[0].xs.append(75)
    a.b.m["k"] = 76
    if len(a.bs[0].ins) > 0 { a.bs[0].ins[0].t.append(77) }
    a.ml["k"] = [78]
    if turn % 3 == 0 {
        a.b = mk(turn)
        a.xs = [turn]
        a.ob = mk(turn + 1)
    }
}
'''
P_HEAD = '''
class Fail(Exception): pass
class Undecided(BaseException): pass
class In:
    def __init__(s, n=0, t=None): s.n = n; s.t = [] if t is None else t
IN_METHODS
class Box:
    def __init__(s, n=0, xs=None, ins=None, m=None, st=None, i=None): s.n = n; s.xs = xs or []; s.ins = ins or []; s.m = m or {}; s.s = st or set(); s.i = i or In()
BOX_METHODS
class R: depth = 0
def tree(x):  # a copy that shares nothing, not even with itself
    if isinstance(x, list): return [tree(y) for y in x]
    if isinstance(x, tuple): return tuple(tree(y) for y in x)
    if isinstance(x, dict): return {k: tree(v) for k, v in x.items()}
    if isinstance(x, set): return set(x)
    if isinstance(x, (In, Box)):
        y = type(x).__new__(type(x)); y.__dict__.update({k: tree(v) for k, v in x.__dict__.items()}); return y
    return x
def parts(x, out):
    if isinstance(x, (list, set, dict, In, Box)): out.append(x)
    for y in x if isinstance(x, list) else x.values() if isinstance(x, dict) else x.__dict__.values() if isinstance(x, (In, Box, R)) else (): parts(y, out)
    return out
def apart(x, known):  # what has come in since shares nothing with what it came from
    def one(y):
        if not isinstance(y, (list, set, dict, In, Box)): return y
        if id(y) not in known: return tree(y)
        known.discard(id(y)); apart(y, known); return y
    if isinstance(x, list): x[:] = [one(y) for y in x]
    elif isinstance(x, dict):
        for k in list(x): x[k] = one(x[k])
    elif isinstance(x, (In, Box, R)):
        for k, v in list(x.__dict__.items()):
            if k != "depth": setattr(x, k, one(v))
def on(row, part, name, args):  # a method on a part of a row: the part is found first, then the arguments
    global changing
    self = part(); was = parts(row, []); known = {id(x) for x in was}; row.depth += 1; t = turn; does = name.startswith("w")
    try:
        a = args()
        if (does or late) and turn != t: self = part()  # it works on the row as it is after the wait; one that only looks has what was there
        changing += does
        try: return tree(getattr(self, name)(*a))
        finally: changing -= does
    finally:
        row.depth -= 1; apart(row, known)  # the parts that were there stay what they are: `row.xs += row.b.f()` holds one of them
        if row.depth == 0: kept[:] = [tree(x) for x in kept]
def put(row, x, name, args):  # row.xs.append(f()): if f puts another list there, Zepto appends to that one, and Python to the old one, where nobody sees it
    was = x(); t = turn; a = args()
    if turn != t: was = x()
    if not any(y is was for y in parts(row, [])): raise Undecided()
    return getattr(was, name)(*a)
def numbers():  # Python knows no overflow
    go, out = [r.__dict__ for r in rows.values()], []
    while go:
        x = go.pop()
        if isinstance(x, int): out.append(x)
        elif isinstance(x, dict): go += x.values()
        elif isinstance(x, (In, Box)): go += x.__dict__.values()
        elif isinstance(x, (list, set, tuple)): go += x
    return out
def there(row, o, t, again):
    if turn != t: return again()
    if row is not None and not any(y is o for y in parts(row, [])): raise Undecided()  # Python changes what is no longer there
    return o
def pause(k):  # others run: they change the rows, whoever has a part of one in hand keeps it as it is now, and what this route has changed is stored
    global turn, snap
    if changing: raise Fail("in the middle of a change")
    turn += 1
    for r in rows.values(): r.__dict__.update({k: tree(v) for k, v in r.__dict__.items()})
    other(rows[1 + turn % 2]); snap = {k: tree(r.__dict__) for k, r in rows.items()}; return k
def other(a):
    a.xs.append(70); a.b.xs.append(71); a.b.n += 100; a.b.i.t.append(72); a.m["o"] = turn; a.mb["k"] = mk(turn); a.g[0].append(73); a.s.add(74); a.bs[0].xs.append(75); a.b.m["k"] = 76; [x.t.append(77) for x in a.bs[0].ins[:1]]; a.ml["k"] = [78]
    if turn % 3 == 0: a.b = mk(turn); a.xs = [turn]; a.ob = mk(turn + 1)
def copy_in(x, at):  # at().i = x: the value first, then the place, once; row.b.i = row.b.i leaves everything where it is
    c = tree(x); o = at(); o.i = x if o.i is x else c
def un(x):
    if x is None: raise Fail("none")
    return x
def say(s): noted.append(s)
def tick():
    global steps
    steps += 1
    if steps > 400: raise Fail("too long")
def si(i): return f"In({i.n}, {i.t})"
def sb(b): return f"Box({b.n}, {b.xs}, {[si(i) for i in b.ins]}, {sorted(b.m.items())}, {sorted(b.s)}, {si(b.i)})"
def sl(bs): return str([sb(b) for b in bs])
def sr(r): return f"{r.n} {r.xs} {r.g} {sorted(r.m.items())} {sorted(r.s)} {sb(r.b)} {sl(r.bs)} {[(k, sb(b)) for k, b in sorted(r.mb.items(), key=lambda x: x[0])]} {'none' if r.ob is None else sb(r.ob)} {sorted(r.ml.items())}"
def mk(n): return Box(n, [n, n + 1], [In(n, [n]), In(n + 1, [])], {"k": n, "q": 1}, {n, 2}, In(n, [n, n]))
def see(xs, k): say(f"see {xs} {k}"); return len(xs) + k
def seeb(b, k): say(f"seeb {sb(b)} {k}"); return b.n + k
def push(xs, k): xs.append(k); return len(xs)
def yes(): return True
'''
class Gen:
    """Every piece is a pair of texts, Zepto and Python. A root is a row (its parts are copied when they are read), `self` or a local struct (they are not)."""
    def __init__(self, seed, wait=False): self.wait = wait; self.r = random.Random(seed); self.fns = 0; self.n = 0; self.methods = {"Box": [], "In": []}; self.level = 0
    def name(self): self.n += 1; return f"v{self.n}"
    def pick(self, *w): return self.r.choices([x for x, _ in w], [y for _, y in w])[0]
    # --- places: (zepto, python, root, of a row?) ---
    def root(self, sc, box=False):
        c = [x for x in sc["roots"] if not box or x[1] != "In"]
        return self.r.choice(c)
    def ix(self, sc, d):  # an index of a list
        r = self.r.random() * (.75 if sc.get("pure") else 1)
        if r < .55: return ("0", "0")
        if r < .75: return ("-1", "-1")
        z, p = self.int(sc, d); return (f"({z}) % 2", f"({p}) % 2")
    def key(self): return f'"{self.r.choice(KEYS[:2] if self.r.random() < .9 else KEYS)}"'
    def box(self, sc, d):
        n, t, row = self.root(sc, True)
        if t == "Box": return (n, n, n if row else None, row)
        k = self.pick(("b", 4), ("bs", 5), ("mb", 2), ("ob", 1))
        if k == "b": return (f"{n}.b", f"{n}.b", n, True)
        if k == "bs": z, p = self.ix(sc, d); return (f"{n}.bs[{z}]", f"{n}.bs[{p}]", n, True)
        if k == "mb": q = self.key(); return (f"{n}.mb[{q}]", f"{n}.mb[{q}]", n, True)
        return (f"{n}.ob!", f"un({n}.ob)", n, True)
    def inn(self, sc, d):
        c = [x for x in sc["roots"] if x[1] == "In"]
        if c and (len(c) == len(sc["roots"]) or self.r.random() < .5): n, _, row = self.r.choice(c); return (n, n, None, False)
        z, p, n, row = self.box(sc, d)
        if self.r.random() < .4: return (z + ".i", p + ".i", n, row)
        i = self.ix(sc, d); return (f"{z}.ins[{i[0]}]", f"{p}.ins[{i[1]}]", n, row)
    def li(self, sc, d):
        rows = [x for x in sc["roots"] if x[1] == "R"]
        if rows and self.r.random() < .45:
            n = self.r.choice(rows)[0]; k = self.pick(("xs", 5), ("g", 2), ("ml", 1))
            if k == "xs": return (f"{n}.xs", f"{n}.xs", n, True)
            if k == "g": i = self.ix(sc, d); return (f"{n}.g[{i[0]}]", f"{n}.g[{i[1]}]", n, True)
            q = self.key(); return (f"{n}.ml[{q}]", f"{n}.ml[{q}]", n, True)
        if any(x[1] != "In" for x in sc["roots"]) and self.r.random() < .6: z, p, n, row = self.box(sc, d); return (z + ".xs", p + ".xs", n, row)
        z, p, n, row = self.inn(sc, d); return (z + ".t", p + ".t", n, row)
    def bm(self, sc, d, col):  # a map or a set, of a row or a Box
        n, t, row = self.root(sc, True)
        if t == "R" and self.r.random() < .5: return (f"{n}.{col}", f"{n}.{col}", n, True)
        z, p, n, row = self.box(sc, d); return (f"{z}.{col}", f"{p}.{col}", n, row)
    def copy(self, x): return (x[0], f"tree({x[1]})" if x[3] else x[1])
    # --- values ---
    def int(self, sc, d):
        r = self.r.random()
        if d <= 0 or r < .3:
            v = sc["ints"]
            if v and self.r.random() < .5: x = self.r.choice(v); return (x, x)
            x = str(self.r.randrange(9)); return (x, x)
        if self.wait and self.r.random() < .2: z, p = self.int(sc, d - 1); return (f"pause({z})", f"pause({p})")
        k = self.pick(("chg", 5), ("len", 2), ("at", 2), ("n", 2), ("meth", 4), ("sum", 1), ("count", 1), ("get", 1), ("see", 1), ("comp", 1), ("in", 1), ("block", 1))
        if k == "chg" and self.fns: f = f"chg{self.r.randrange(self.fns)}"; z, p = self.int(sc, d - 1); return (f"{f}({z})", f"{f}({p})")
        if k == "meth":
            m = self.meth(sc, d, "int")
            if m: return m
        if k == "len": x = self.li(sc, d - 1); return (f"len({x[0]})", f"len({x[1]})")
        if k == "at": x = self.li(sc, d - 1); i = self.ix(sc, d - 1); return (f"{x[0]}[{i[0]}]", f"{x[1]}[{i[1]}]")
        if k == "sum": x = self.li(sc, d - 1); y = self.int(sc, d - 1); c = self.copy(x); return (f"sum({x[0]}, {y[0]}) % 97", f"sum({c[1]}, {y[1]}) % 97")
        if k == "count": x = self.li(sc, d - 1); y = self.int(sc, d - 1); return (f"{x[0]}.count({y[0]})", f"{x[1]}.count({y[1]})")
        if k == "get" and any(x[1] != "In" for x in sc["roots"]): x = self.bm(sc, d - 1, "m"); y = self.int(sc, d - 1); q = self.key(); return (f"{x[0]}.get({q}, {y[0]})", f"{x[1]}.get({q}, {y[1]})")
        if k == "see": x = self.li(sc, d - 1); y = self.int(sc, d - 1); c = self.copy(x); return (f"see({x[0]}, {y[0]})", f"see({c[1]}, {y[1]})")
        if k == "comp":
            x = self.li(sc, d - 1); v = self.name(); s2 = dict(sc, ints=sc["ints"] + [v]); y = self.int(s2, d - 1); c = self.copy(x)
            if not x[3]: return (f"len({x[0]})", f"len({x[1]})")
            return (f"sum([({y[0]}) % 50 for {v} in {x[0]}]) % 97", f"sum([({y[1]}) % 50 for {v} in {c[1]}]) % 97")
        if k == "in": x = self.li(sc, d - 1); y = self.int(sc, d - 1); return (f"(if {y[0]} in {x[0]} {{ 1 }} else {{ 0 }})", f"(1 if {y[1]} in {x[1]} else 0)")
        x = self.inn(sc, d - 1); return (f"{x[0]}.n", f"{x[1]}.n")
    def list_(self, sc, d):
        r = self.r.random()
        if r < .4: x = [self.int(sc, d - 1) for _ in range(self.r.randrange(1, 3))]; return ("[" + ", ".join(a for a, _ in x) + "]", "[" + ", ".join(b for _, b in x) + "]")
        x = self.li(sc, d - 1)
        if r < .7: return self.copy(x)
        if r < .85: a = self.int(sc, d - 1); return (f"{x[0]}[{a[0]} % 3:]", f"{x[1]}[{a[1]} % 3:]")
        m = self.meth(sc, d, "[int]"); return m or self.copy(x)
    def box_(self, sc, d):
        if self.r.random() < .5 or not any(x[1] != "In" for x in sc["roots"]): z, p = self.int(sc, d - 1); return (f"mk({z})", f"mk({p})")
        return self.copy(self.box(sc, d - 1))
    def meth(self, sc, d, gives):
        t = self.r.choice(["Box", "Box", "In"]); t = t if any(x[1] != "In" for x in sc["roots"]) else "In"; ms = [m for m in self.methods[t] if gives in (None, m[2]) and not (sc.get("looks") and m[0][0] == "w")]; sp = dict(sc, pure=self.wait)
        if not ms: return None
        m = self.r.choice(ms); x = (self.box if t == "Box" else self.inn)(sp, d - 1); a = [{"int": self.int, "[int]": self.list_, "Box": self.box_}[k](sc, d - 1) for k in m[1]]
        z = f"{x[0]}.{m[0]}({', '.join(q[0] for q in a)})"; p = ", ".join(q[1] for q in a)
        if not x[3]: return (z, f"{x[1]}.{m[0]}({p})")
        return (z, f"on({x[2]}, lambda: {x[1]}, '{m[0]}', lambda: ({p}{',' if a else ''}))")
    def put(self, x, name, args): return f"put({x[2]}, lambda: {x[1]}, '{name}', lambda: ({args},))" if x[3] else f"{x[1]}.{name}({args})"
    def op(self, t, row, of, at, val):  # of[at] += val: the old value is read before val is worked out, the new one goes where the place is then
        i = "" if at == ".n" else f"{t}i = {at[1:-1]}; "; at = "[" + t + "i]" if i else at; return f"{t}t = turn; {t}o = {of}; {i}{t}k = {t}o{at}; {t}v = {val}; {t}o = there({row}, {t}o, {t}t, lambda: {of}); {t}o{at} = {t}k + {t}v"
    def inside(self, t, x, o, val):  # x o= val for a list or a set: the place is found once, and again after a wait
        if x[-1] == "]":
            i, depth = len(x) - 1, 1
            while depth: i -= 1; depth += {"]": 1, "[": -1}.get(x[i], 0)
            of, first, at = x[:i], f"{t}i = {x[i + 1:-1]}; ", f"[{t}i]"
        else: of, at = x.rsplit(".", 1); first, at = "", "." + at
        return f"{t}t = turn; {t}o = {of}; {first}{t}l = {t}o{at}; {t}v = {val}; {t}o = {of} if turn != {t}t else {t}o; {t}l = {t}o{at} if turn != {t}t else {t}l; {t}l {o} {t}v; {t}o{at} = {t}l"
    # --- statements: lists of (zepto line, python line) with the depth in blanks ---
    def change(self, sc, d):
        k = self.pick(("append", 5), ("set", 4), ("setn", 3), ("assign", 4), ("op", 6), ("pop", 3), ("m", 3), ("s", 3), ("bs", 4), ("opn", 3), ("ins", 2), ("clear", 1), ("sort", 1), ("swap", 1)); boxes = any(x[1] != "In" for x in sc["roots"]); rows = [x for x in sc["roots"] if x[1] == "R"]; sp = dict(sc, pure=self.wait, roots=sc.get("writes") or sc["roots"]); T = self.name(); boxes = any(x[1] != "In" for x in sp["roots"])
        if k in ("append", "clear", "sort", "pop", "set", "assign", "op", "opn"):
            x = self.li(sp, d)
            if k == "append": y = self.int(sc, d); return [(f"{x[0]}.append({y[0]})", self.put(x, "append", y[1]))]
            if k == "clear": return [(f"{x[0]}.clear()", f"{x[1]}.clear()")]
            if k == "sort": o = self.r.choice(["sort", "reverse"]); return [(f"{x[0]}.{o}()", f"{x[1]}.{o}()")]
            if k == "pop": return [(f"{x[0]}.pop()", f"{x[1]}.pop()")] if self.r.random() < .5 else [(f"{x[0]}.insert(0, {(y := self.int(sc, d))[0]})", self.put(x, "insert", "0, " + y[1]))]
            if k == "set": i, y = self.ix(sp, d), self.int(sc, d); return [(f"{x[0]}[{i[0]}] = {y[0]}", f"{T}v = {y[1]}; {T}o = {x[1]}; {T}i = {i[1]}; {T}t = turn; there({x[2] if x[3] else None}, {T}o, {T}t, None)[{T}i] = {T}v")]
            if k == "opn": i, y = self.ix(sp, d), self.int(sc, d); return [(f"{x[0]}[{i[0]}] += {y[0]}", self.op(T, x[2] if x[3] else None, x[1], f"[{i[1]}]", y[1]))]
            if k == "assign": y = self.list_(sc, d); return [(f"{x[0]} = {y[0]}", f"{x[1]} = {'tree(' + y[1] + ')' if x[3] else y[1]}")]
            if self.r.random() < .25: return [(f"if len({x[0]}) < 100 {{ {x[0]} *= 2 }}", f"if len({x[1]}) < 100: {x[1]} *= 2")]
            y = self.list_(sc, d); return [(f"if len({x[0]}) < 100 {{ {x[0]} += {y[0]} }}", f"if len({x[1]}) < 100: " + self.inside(T, x[1], '+=', y[1]))]
        if k == "setn" or not boxes: x = self.inn(sp, d); y = self.int(sc, d); o = self.r.choice(["=", "+="]); return [(f"{x[0]}.n {o} {y[0]}", f"{x[1]}.n = {y[1]}" if o == "=" else self.op(T, x[2] if x[3] else None, x[1], ".n", y[1]))]
        if k == "m":
            x = self.bm(sp, d, "m"); q = self.key(); y = self.int(sc, d); o = self.r.choice(["=", "=", "+="])
            return [(f"{x[0]}[{q}] {o} {y[0]}", f"{x[1]}[{q}] = {y[1]}" if o == "=" else self.op(T, x[2] if x[3] else None, x[1], f"[{q}]", y[1]))] if self.r.random() < .7 else [(f"{x[0]}.pop({q})", f"{x[1]}.pop({q})")]
        if k == "s":
            x = self.bm(sp, d, "s"); y = [self.int(sc, d) for _ in range(self.r.randrange(1, 3))]; o = self.r.choice(["|=", "-=", "&=", "^=", "add", "discard"])
            if o in ("add", "discard"): return [(f"{x[0]}.{o}({y[0][0]})", self.put(x, o, y[0][1]))]
            return [(f"{x[0]} {o} {{{', '.join(q[0] for q in y)}}}", self.inside(T, x[1], o, '{' + ', '.join(q[1] for q in y) + '}'))]
        if k == "ins":
            x = self.box(sp, d); r = self.r.random()
            if r < .4: y = self.int(sc, d); return [(f"{x[0]}.ins.append(In({y[0]}, [7]))", self.put((x[0] + ".ins", x[1] + ".ins", x[2], x[3]), "append", f"In({y[1]}, [7])"))]
            if r < .7: return [(f"{x[0]}.ins.pop(0)", f"{x[1]}.ins.pop(0)")]
            y = self.inn(sc, d); return [(f"{x[0]}.i = {y[0]}", f"copy_in({y[1]}, lambda: {x[1]})" if x[3] or y[3] else f"{x[1]}.i = {y[1]}")]
        if not rows: return self.change(sc, d)
        n = self.r.choice(rows)[0]; y = self.box_(sc, d); c = f"tree({y[1]})"; k = "swap" if k == "swap" else self.pick(("append", 4), ("pop", 3), ("set", 3), ("b", 3), ("mb", 2), ("ob", 1), ("+=", 1))
        if k == "swap": o = self.r.choice(rows)[0]; return [(f"{n}.xs, {o}.b.xs = {o}.b.xs, {n}.xs", f"{n}.xs, {o}.b.xs = tree({o}.b.xs), tree({n}.xs)")]
        if k == "append": return [(f"{n}.bs.append({y[0]})", f"put({n}, lambda: {n}.bs, 'append', lambda: ({c},))")]
        if k == "+=": return [(f"{n}.bs += [{y[0]}]", self.inside(T, n + ".bs", "+=", f"[{c}]"))]
        if k == "pop": return [(f"if len({n}.bs) > 1 {{ {n}.bs.pop(0) }}", f"if len({n}.bs) > 1: {n}.bs.pop(0)")]
        if k == "set": return [(f"{n}.bs[0] = {y[0]}", f"{T}v = {c}; {n}.bs[0] = {T}v")]
        if k == "b": return [(f"{n}.b = {y[0]}", f"{n}.b = {c}")]
        if k == "ob": return [(f"{n}.ob = {y[0]}", f"{n}.ob = {c}")]
        q = self.key(); return [(f"{n}.mb[{q}] = {y[0]}", f"{n}.mb[{q}] = {c}")]
    def stmt(self, sc, d):  # its lines end with its number: a shorter program leaves out all lines with it
        self.sid = getattr(self, "sid", 0) + 1; me = self.sid; return [(z + f" #@{me};", p + f" #@{me};") for z, p in self.stmt_(sc, d)]
    def stmt_(self, sc, d):
        if sc.get("looks") and all(x[0] == "self" for x in sc["roots"]): x = [self.copy(self.li(sc, d)), self.int(sc, d), self.copy(self.li(sc, d))]; return [("say(f\"" + " ".join("{" + a + "}" for a, _ in x) + "\")", "say(' '.join([" + ", ".join(f"str({b})" for _, b in x) + "]))")]
        if sc.get("looks"): sc = dict(sc, writes=[x for x in sc["roots"] if x[0] != "self"])
        boxes = any(x[1] != "In" for x in sc["roots"]); rows = [x for x in sc["roots"] if x[1] == "R"]
        k = self.pick(("change", 10), ("say", 3), ("let", 4), ("for", 4), ("meth", 5), ("if", 1), ("try", 2 if sc["depth"] < 2 else 0), ("alias", 2 if sc["self"] else 0), ("keep", 1 if sc.get("top") and not self.wait else 0), ("clos", 1 if rows else 0), ("fail", .3)); ind = lambda b: [("    " + z, "    " + p) for z, p in b]
        if k == "change": return self.change(sc, d)
        if k == "say":
            x = [self.copy(self.li(sc, d)), self.int(sc, d), self.copy(self.li(sc, d))]; return [("say(f\"" + " ".join("{" + a + "}" for a, _ in x) + "\")", "say(' '.join([" + ", ".join(f"str({b})" for _, b in x) + "]))")]
        if k == "meth":
            m = self.meth(sc, d, None)
            if m: v = self.name(); return [(f"let {v} = {m[0]}", f"{v} = {m[1]}"), (f"say(str({v}))", f"say(str({v}))")]
            return self.change(sc, d)
        if k == "let":
            v = self.name()
            if self.r.random() < .5 or not boxes: x = self.copy(self.li(sc, d)); out = [(f"let {v} = {x[0]}", f"{v} = {x[1]}")]; mine = [(f"{v}.append({(y := self.int(sc, 0))[0]})", f"{v}.append({y[1]})")]; show = (f"say(f\"{{{v}}}\")", f"say(str({v}))")
            else: x = self.copy(self.box(sc, d)); out = [(f"let {v} = {x[0]}", f"{v} = {x[1]}")]; mine = [(f"{v}.i.t.append(7)", f"{v}.i.t.append(7)")]; show = (f"say(sb({v}))", f"say(sb({v}))")
            return out + self.change(sc, d) + (mine if self.r.random() < .4 else []) + [show]
        if k == "alias":  # another name for a part of self
            v = self.name(); x = self.li(dict(sc, roots=[y for y in sc["roots"] if y[0] == "self"]), 0); y = self.int(sc, d); r = self.r.random()
            if r < .4: return [(f"let {v} = {x[0]}", f"{v} = {x[1]}")] + self.change(sc, d) + [(f"{v}.append({y[0]})", f"{v}.append({y[1]})")]
            if r < .7: return [(f"push({x[0]}, {y[0]})", f"push({x[1]}, {y[1]})")]
            return [(f"let {v} = [{x[0]}]", f"{v} = [{x[1]}]")] + self.change(sc, d) + [(f"{v}[0] += [{y[0]}]", f"{v}[0] += [{y[1]}]")]
        if k == "keep":
            m = self.box(sc, 0); return [(f"{m[0]}.keep()", f"on({m[2]}, lambda: {m[1]}, 'keep', lambda: ())" if m[3] else f"{m[1]}.keep()")]
        if k == "clos":
            v = self.name(); s2 = dict(sc, ints=["w"], self=False, depth=2); b = self.change(s2, 1); y = self.int(sc, 1); q = self.li(sc, 1); c = self.copy(q)
            return [(f"let {v} = (w: int) => {{", f"def {v}(w):")] + ind(b) + [("    return w + 1", "    return w + 1"), ("}", "")] + [(f"say(f\"{{see({q[0]}, {v}({y[0]}))}} {{{v}(1)}}\")", f"say(' '.join([str(see({c[1]}, {v}({y[1]}))), str({v}(1))]))")]
        if k == "fail": x = self.int(sc, d); return [(f"if {x[0]} % 5 == 4 {{ fail(\"no\") }}", f"if {x[1]} % 5 == 4: raise Fail('no')")]
        s2 = dict(sc, depth=sc["depth"] + 1, top=False)
        if k == "if": c = self.int(sc, d); return [(f"if {c[0]} % 2 == 0 {{", f"if {c[1]} % 2 == 0:")] + ind(self.change(s2, d)) + [("} else {", "else:")] + ind(self.change(s2, d)) + [("}", "")]
        if k == "try" and sc["depth"] < 2: return [("try {", "try:")] + ind([("tick()", "tick()")] + self.stmt(s2, d) + self.stmt(s2, d)) + [("} catch e { caught(e) }", "except (Fail, IndexError, KeyError, ZeroDivisionError) as e: say('MIDDLE' if 'in the middle of' in str(e) else 'caught')")]
        if k == "for" and sc["depth"] < 2:
            v, w = self.name(), self.name(); end = self.pick(([], 5), ([("if len(noted) % 3 == 0 { break }", "if len(noted) % 3 == 0: break")], 1), ([(f"if len(noted) % 4 == 0 {{ continue }}", "if len(noted) % 4 == 0: continue")], 1)); t = [("tick()", "tick()")]
            kind = self.pick(("li", 4), ("boxes", 3 if rows else 0), ("items", 3 if boxes else 0), ("enum", 1), ("zip", 1), ("ins", 2 if boxes else 0))
            if kind == "li":
                x = self.li(sc, d); c = self.copy(x); s3 = dict(s2, ints=sc["ints"] + [v]); b = self.stmt(s3, d) + end + [(f"say(f\"{{{v}}}\")", f"say(str({v}))")]; return [(f"for {v} in {x[0]} {{", f"for {v} in {c[1]}:")] + ind(t + b) + [("}", "")]
            if kind == "enum": x = self.li(sc, d); c = self.copy(x); s3 = dict(s2, ints=sc["ints"] + [v, w]); return [(f"for {v}, {w} in enumerate({x[0]}) {{", f"for {v}, {w} in enumerate({c[1]}):")] + ind(t + self.stmt(s3, d) + end + [(f"say(f\"{{{v}}} {{{w}}}\")", f"say(f'{{{v}}} {{{w}}}')")]) + [("}", "")]
            if kind == "zip": x, y = self.li(sc, d), self.list_(sc, d); c = self.copy(x); s3 = dict(s2, ints=sc["ints"] + [v, w]); return [(f"for {v}, {w} in zip({x[0]}, {y[0]}) {{", f"for {v}, {w} in list(zip({c[1]}, {y[1]})):")] + ind(t + self.stmt(s3, d) + end + [(f"say(f\"{{{v}}} {{{w}}}\")", f"say(f'{{{v}}} {{{w}}}')")]) + [("}", "")]
            if kind == "items":
                x = self.bm(sc, d, "m"); s3 = dict(s2, ints=sc["ints"] + [w]); form = self.r.choice(["", "sorted"]) if x[3] else "sorted"  # the order of a map is that of its insertions in both
                return [(f"for {v}, {w} in {form}({x[0]}.items()) {{" if form else f"for {v}, {w} in {x[0]}.items() {{", f"for {v}, {w} in {form or 'list'}(tree({x[1]}).items()):")] + ind(t + self.stmt(s3, d) + end + [(f"say(f\"{{{v}}} {{{w}}}\")", f"say(f'{{{v}}} {{{w}}}')")]) + [("}", "")]
            if kind == "ins": x = self.box(sc, d); c = (f"{x[0]}.ins", f"tree({x[1]}.ins)" if x[3] else f"list({x[1]}.ins)"); z = c[0] if x[3] else c[0] + ".copy()"; s3 = dict(s2, roots=sc["roots"] + ([(v, "In", False)] if self.r.random() < .4 else [])); return [(f"for {v} in {z} {{", f"for {v} in {c[1]}:")] + ind(t + self.stmt(s3, d) + end + [(f"say(si({v}))", f"say(si({v}))")]) + [("}", "")]
            n = self.r.choice(rows)[0]; s3 = dict(s2, roots=sc["roots"] + ([(v, "Box", False)] if self.r.random() < .4 else [])); return [(f"for {v} in {n}.bs {{", f"for {v} in tree({n}.bs):")] + ind(t + self.stmt(s3, d) + end + [(f"say(sb({v}))", f"say(sb({v}))")]) + [("}", "")]
        return self.change(sc, d)
    def program(self):
        r = self.r; zf, pf = [], []; mz = {"Box": [], "In": []}; mp = {"Box": [], "In": []}; ind = lambda b, k: [("    " * k + z, "    " * k + p) for z, p in b]; made = []
        def rows(who): return [(f"let {n} = R.get({i})!", f"{n} = un(rows.get({i}))") for n, i in who]
        for i in range(r.randrange(5, 8)):  # functions and methods in turn, each may call those before it
            if i % 2 == 0:
                who = r.sample([("a", 1), ("b", 2)], r.choice([1, 1, 2])); sc = dict(roots=[(n, "R", True) for n, _ in who], ints=["k"], self=False, depth=1); b = rows(who) + [("tick()", "tick()")]
                for _ in range(r.randrange(1, 3)): b += self.stmt(sc, 1)
                e = self.int(sc, 1); zf += [f"fn chg{self.fns}(k: int) -> int {{"] + [z for z, _ in ind(b, 1)] + [f"    return ({e[0]}) % 50", "}"]; pf += [f"def chg{self.fns}(k):"] + [p for _, p in ind(b, 1)] + [f"    return ({e[1]}) % 50"]; self.fns += 1
            else:
                for t in ("Box", "In"):
                    does = r.random() < .5; m = f"{'w' if does else 'm'}{i}{t.lower()}"; args = r.choice([["int"], ["int"], ["int", "[int]"], ["int", "Box"], []]); names = {"int": "k", "[int]": "ys", "Box": "o"}; gives = r.choice(["int", "int", "[int]"]); ro = [("self", t, False)] + ([("o", "Box", False)] if "Box" in args and r.random() < .3 else [])
                    out = [("a", 1)] if r.random() < .35 else []; sc = dict(roots=ro + [(n, "R", True) for n, _ in out], ints=["k"] if "int" in args else [], self=not self.wait or does, looks=self.wait and not does, depth=1); b = rows(out) + [("tick()", "tick()")] + [("self.n += 1", "self.n += 1")] * does
                    for _ in range(r.randrange(1, 3)): b += self.stmt(sc, 1)
                    e = self.int(sc, 1) if gives == "int" else self.li(dict(sc, roots=[("self", t, False)]), 0)
                    mz[t] += [f"    fn {m}(self{''.join(f', {names[q]}: {q}' for q in args)}) -> {gives} {{"] + [z for z, _ in ind(b, 2)] + [f"        return {e[0]}", "    }"]; mp[t] += [f"    def {m}(self{''.join(f', {names[q]}' for q in args)}):"] + [p for _, p in ind(b, 2)] + [f"        return {e[1]}"]; made.append((t, (m, args, gives, i)))
                for t, m in made[-2:]: self.methods[t].append(m)
        mz["Box"] += ["    fn keep(self) { kept.append(self.xs) }"]; mp["Box"] += ["    def keep(self): kept.append(self.xs)"]
        steps = r.randrange(5, 9)
        for i in range(steps):
            sc = dict(roots=[("a", "R", True), ("b", "R", True)], ints=[], self=False, depth=0, top=True); b = rows([("a", 1), ("b", 2)])
            for _ in range(r.randrange(1, 4)): b += self.stmt(sc, 2)
            zf += [f"fn step{i}() {{"] + [z for z, _ in ind(b, 1)] + ["}"]; pf += [f"def step{i}():"] + [p for _, p in ind(b, 1)]
        z = Z_HEAD.replace("IN_METHODS", "\n".join(mz["In"]) + "\n").replace("BOX_METHODS", "\n".join(mz["Box"]) + "\n") + "\n".join(zf) + '''
route POST "/new" (n: int = 0) -> int { return R.add(n=n, xs=[n, 5], g=[[1], [n]], m={"k": n, "q": 2}, s={n, 3}, b=mk(n), bs=[mk(n + 1), mk(n + 2)], mb={"k": mk(n), "q": mk(4)}, ob=mk(6), ml={"k": [n], "q": []}).id }
route POST "/do/{i}" (i: int) -> str {
    noted.clear()
    kept.clear()
    steps = 0
''' + "".join(f"    if i == {i} {{ step{i}() }}\n" for i in range(steps)) + '''    say(str(kept))
    return "|".join(noted)
}
route GET "/turn" () -> int { return turn }
route GET "/all" () -> str { return "#".join([sr(x) for x in R]) }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
        p = P_HEAD.replace("IN_METHODS", "\n".join(mp["In"])).replace("BOX_METHODS", "\n".join(mp["Box"])) + "\n".join(x for x in pf if x.strip()) + '''
def new(n):
    r = R(); r.n = n; r.xs = [n, 5]; r.g = [[1], [n]]; r.m = {"k": n, "q": 2}; r.s = {n, 3}; r.b = mk(n); r.bs = [mk(n + 1), mk(n + 2)]; r.mb = {"k": mk(n), "q": mk(4)}; r.ob = mk(6); r.ml = {"k": [n], "q": []}; rows[len(rows) + 1] = r
'''
        if self.wait: z = z.replace('(i: int) -> str {', '(i: int) -> Events {').replace('    return "|".join(noted)\n}', '    send("done " + "|".join(noted))\n}\nroute POST "/other" () {\n    turn += 1\n    other(R.get(1 + turn % 2)!)\n}')
        else: z = z.replace('    send("pause")\n', "")
        return z, p, steps
class Service:
    def __init__(self, exe, d, env):
        s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close(); self.log = open(d + ".log", "a+"); self.p = subprocess.Popen([exe, str(self.port), d], stdout=self.log, stderr=self.log, env=env); self.c = None
        for _ in range(3000):
            if self.p.poll() is not None: raise Exception("ends at once")
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); return
            except OSError: time.sleep(.004)
    def __call__(self, m, path):
        if not self.c: self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
        self.c.request(m, path); r = self.c.getresponse(); return r.status, r.read().decode()
    def events(self, path):  # a route that waits for others: every "pause" is answered by a change that another request makes
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30); c.request("POST", path); r = c.getresponse()
        if r.status != 200: b = r.read().decode(); c.close(); return r.status, b
        while True:
            l = r.readline().decode()
            if l.startswith("data: pause"): self("POST", "/other")
            elif l.startswith("data: done"): r.read(); c.close(); return 200, l[11:].rstrip("\n")
            elif not l: c.close(); return 500, "ended"
    def end(self): self.p.terminate(); return self.p.wait()
def needed(z, calls):
    """The functions and methods of the program that these steps reach."""
    import re
    z = re.sub(r" *(#@\d+; *)+$", "", z, flags=re.M); body = {m.group(2): m.group(0) for m in re.finditer(r"^( *)fn (\w+)\([^\n]*\{\n.*?^\1\}$", z, re.M | re.S)}; go = [f"step{i}" for i in calls]; seen = []
    while go:
        x = go.pop()
        if x in seen or x not in body: continue
        seen.append(x); go += re.findall(r"\b(step\d+|chg\d+|[mw]\d+\w+|keep)\(", body[x])
    return "\n".join("  " + l for x in reversed(seen) for l in body[x].split("\n"))
def differ(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]: i += 1
    return f"\n  is:    ...{a[max(0, i - 60):i + 90]}\n  model: ...{b[max(0, i - 60):i + 90]}"
def shorter(pk, seed, rel, rt, calls):
    """Leaves out calls and statements as long as the program is still wrong."""
    g = Gen(seed, WAIT); g.program(); drop = []; bad = lambda dr, c: one(pk, seed, rel, rt, dr, c)[0] == "BAD"
    if not bad([], calls): return [], calls  # by chance only
    if bad([], calls[-1:]): calls = calls[-1:]
    i = 0
    while i < len(calls) - 1:
        c = calls[:i] + calls[i + 1:]
        if bad([], c): calls = c
        else: i += 1
    ids = list(range(1, g.sid + 1)); size = max(1, len(ids) // 4)
    while size:
        i = 0
        while i < len(ids):
            part = ids[i:i + size]
            if bad(drop + part, calls): drop += part; del ids[i:i + size]
            else: i += size
        size //= 2
    return drop, calls
def without(t, drop): return "\n".join(l for l in t.split("\n") if not any(f"#@{i};" in l for i in drop))
WAIT = False; HITS = []  # failed fsyncs
def one(pk, seed, rel, rt, drop=(), calls=None):
    z, p, steps = Gen(seed, WAIT).program(); z, p = without(z, drop), without(p, drop); d = tempfile.mkdtemp(); f = d + "/p.zepto"; open(f, "w").write(z); env = dict(os.environ, ZEPTO_RT=os.path.abspath(rt)) if rt else dict(os.environ)
    b = subprocess.run([pk + "/bin/zepto", "build", *rel, f, "-o", d + "/p"], capture_output=True, text=True, env=env)
    if b.returncode: shutil.rmtree(d) if "internal" not in b.stdout + b.stderr else None; return "refused", (b.stdout + b.stderr).strip().split("\n")[0].split("error: ")[-1], f
    g = dict(rows={}, noted=[], kept=[], steps=0, turn=0, changing=0, snap={}, late=False); exec(compile(p, "model", "exec"), g); r = random.Random(seed); run = dict(os.environ, ZEPTO_TEST_FSYNC=d + "/flag") if rt else None; s = Service(d + "/p", d + "/data", run); failed = 0; done = []; good = False
    try:
        for n in (1, 4): s("POST", f"/new?n={n}"); g["new"](n)
        for k, i in enumerate(calls if calls is not None else [r.randrange(steps) for _ in range(steps * 2)]):
            done.append(i); was, turn = g["tree"]({a: b.__dict__ for a, b in g["rows"].items()}), g["turn"]; may = []
            def back(to):
                for a, b in g["tree"](to).items(): g["rows"][a].__dict__.clear(); g["rows"][a].__dict__.update(b, depth=0)
            for late in (False, True)[:1 + WAIT]:  # a method that only looks may count as one that changes (`let t = self`): then it too looks for the part again
                back(was); g["noted"].clear(); g["kept"].clear(); g["steps"] = g["changing"] = 0; g["snap"] = was; g["turn"] = turn; g["late"] = late
                try: g[f"step{i}"](); want = (200, "|".join(g["noted"] + [str(g["kept"])]))
                except g["Undecided"]: good = True; return "left: the place was replaced by its own argument", failed, f
                except (g["Fail"], IndexError, KeyError, ZeroDivisionError, ValueError, RecursionError) as e: want = (500, "MIDDLE" if "in the middle of" in str(e) else type(e).__name__); back(g["snap"])  # everything is as it was
                may.append((want, g["tree"]({a: b.__dict__ for a, b in g["rows"].items()}), g["turn"]))
            failed += want[0] == 500
            hit = rt and r.random() < .2
            if hit: open(d + "/flag", "w").write("1")
            size = os.path.getsize(d + "/data.log"); got = s.events(f"/do/{i}") if WAIT else s("POST", f"/do/{i}")
            if hit:
                if os.path.exists(d + "/flag"): os.remove(d + "/flag")
                else:  # the rows are taken back, a global is not: `turn` counts every /other that had begun
                    now = int(s("GET", "/turn")[1]); HITS.append(seed)
                    if not turn <= now <= max(m[2] for m in may): return "BAD", (done, f"after a failed fsync in step{i} turn is {now}, before it {turn}, the model {[m[2] for m in may]}"), f
                    may = [((500, "fsync"), was, now)]
            told = open(d + "/data.log").read()[size:]
            if "MOVED" in got[1] or "moved" in told: good = True; return "stopped: elements of the list moved", failed, f  # said aloud; Python goes on
            if "integer overflow" in told or any(abs(x) > 2**63 for x in g["numbers"]()): good = True; return "stopped: integer overflow", failed, f
            fits = [m for m in may if got[0] == m[0][0] and (got[0] != 200 or got[1] == m[0][1])]
            if ("MIDDLE" in got[1] or "in the middle of" in told) and not any("MIDDLE" in m[0][1] for m in fits): good = True; return "stopped: a look at a part that counts as a change waits", failed, f
            want = may[0][0]
            if not fits: return "BAD", (done, f"step{i}: {got[0]}, model {want[0]} {want[1][:60] if want[0] != 200 else ''} {differ(got[1], want[1]) if got[0] == want[0] else ''}\n  log: {told[-300:]}"), f
            for again in (0, 1):
                a = s("GET", "/all")[1]
                for m in fits:
                    back(m[1]); g["turn"] = 0 if again else m[2]; w = "#".join(g["sr"](x) for x in g["rows"].values())
                    if a == w: break
                else:
                    if WAIT and got[0] == 500 and "in the middle of" in told: good = True; return "stopped: a look at a part that counts as a change waits", failed, f  # it stopped at an earlier wait than the model
                    return "BAD", (done, f"the rows after step{i}{' and a restart' if again else ''} ({got[0]}, model {want[0]} {want[1][:60] if want[0] != 200 else ''}): {differ(a, w)}\n  log: {told[-300:]}"), f
                if again or r.random() < .75: break
                s.end(); s = Service(d + "/p", d + "/data", run); g["turn"] = 0
        good = True
    except Exception as e: return "BAD", (done, f"{type(e).__name__} {e} (exit {s.p.poll()}) step{i}: {open(d + '/data.log').read()[-500:]}"), f
    finally:
        s.end()
        if not sys.exc_info()[0] and good: shutil.rmtree(d)
    return "right", failed, f
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("--n", type=int, default=40); o.add_argument("--seed", type=int, default=1); o.add_argument("--release", action="store_true"); o.add_argument("--rt"); o.add_argument("--show", type=int); o.add_argument("--long", action="store_true"); o.add_argument("--wait", action="store_true"); a = o.parse_args(); WAIT = a.wait
    if a.show is not None: z, p, _ = Gen(a.show, a.wait).program(); print(z); sys.exit()
    c = {}; why = {}; failed = 0
    for s in range(a.seed, a.seed + a.n):
        k, t, f = one(a.package, s, ["--release"] * a.release, a.rt); c[k] = c.get(k, 0) + 1
        if k == "BAD":
            if a.long: print(f"== seed {s} {f}: {t[1]}", flush=True); continue
            drop, calls = shorter(a.package, s, ["--release"] * a.release, a.rt, t[0]); k2, t2, f2 = one(a.package, s, ["--release"] * a.release, a.rt, drop, calls); t = t2 if k2 == "BAD" else t; print(f"== seed {s} calls {calls} {f2}: {t[1]}", flush=True); print(needed(without(Gen(s, a.wait).program()[0], drop), calls), flush=True)
        elif k == "refused": why[t] = why.get(t, 0) + 1
        else: failed += t
    print(f"{os.path.basename(a.package)} seeds {a.seed}..{a.seed + a.n - 1}: " + ", ".join(f"{n} {k}" for k, n in sorted(c.items())) + f"; {failed} steps failed in both" + (f", {len(HITS)} fsyncs failed" if a.rt else ""))
    for t, n in sorted(why.items(), key=lambda x: -x[1])[:12]: print(f"   refused {n}: {t[:200]}")
    sys.exit(1 if c.get("BAD") or not c.get("right") else 0)
