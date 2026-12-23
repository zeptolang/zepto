#!/usr/bin/env python3
"""The same random body of code in every place where code can stand, against a reckoning in Python.

    places.py PACKAGE WORK [--minutes M | --batches N] [--seed S] [--bodies N] [--only PLACE;...] [--without PLACE;...]
              [--try] [--release] [--target T [--run "COMMAND THAT RUNS A PROGRAM OF T"]] [--old PACKAGE] [--mask] [--show N]

PACKAGE holds bin/zepto and lib/zepto/; WORK is a folder for the programs. Comparing two builds with each other shows no fault that
both have; here the right output comes from body.py. A find is shortened and printed as a whole program with what is right.
Last line: PLACES OK or PLACES WRONG, exit 0 or 1; exit 2 if nothing could be tested."""
import argparse, collections, http.client, json, os, random, re, resource, shlex, shutil, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import body as B
from body import INT, STR, BOOL, FLOAT, LI, LS, MAP, SET, OPT, TUP, PAIR, KIND

PLACES = {}  # name -> (function, mode, needs)
def place(name, mode="run", *needs):
    def put(f): PLACES[name] = (f, mode, needs); return f
    return put

class Body:
    """a body with the pieces of text that the places put together"""
    mask = False  # leave out the known fault of bc01bb57: `try` in the first value of a global or in a default
    def __init__(self, tree):
        self.b = tree; self.T = tree["T"]; self.line, self.failed = B.reckon(tree); self.ret = has(tree["stmts"], "ret") or has(tree["x"], "ret")
        self.scalar = all(d[2] in (INT, STR, BOOL, FLOAT) for d in tree["decls"]); self.d = B.Text(tree["names"]).last(B.plain(self.T))

    def fits(self, needs):
        for n in needs:
            if n == "calm" and self.mask and has(self.b["stmts"], "try") | has(self.b["x"], "try"): return False
            if n == "calm" and (self.failed or self.leaves()): return False  # nothing leaves the body but its value
            if n == "stays" and self.top_ret: return False
            if n == "sure" and self.failed: return False
            if n == "scalar" and not self.scalar: return False
            if n == "plain" and self.T == OPT: return False
            if n == "str" and self.T != STR: return False
            if n == "column" and self.T in (SET, PAIR, KIND): return False
        return True

    def leaves(self): return self.top_ret
    @property
    def top_ret(self): return leaves(self.b["stmts"]) or leaves(self.b["x"])

    def parts(self, where=None):
        t = B.Text(self.b["names"], where); return t.block(self.b["decls"]), t.block(self.b["stmts"]), t
    def fn(self, where=None, decls=True):
        d, s, t = self.parts(where); return (d if decls else "") + s + "return " + t.x(self.b["x"])
    def val(self, where=None, decls=True):
        d, s, t = self.parts(where); return (d if decls else "") + s + t.last(self.b["x"])
    def ifx(self): return f"if yes() {{\n{self.val()}\n}} else {{ {self.d} }}"

def leaves(x):
    """is there a `return` that belongs to the body itself, not to a function declared in it?"""
    if isinstance(x, (list, tuple)):
        if x and isinstance(x, tuple) and x[0] in ("fn", "sortk"): return leaves(x[2]) if x[0] == "sortk" else False
        if x and isinstance(x, tuple) and x[0] == "ret": return True
        return any(leaves(y) for y in x)
    return False

def has(x, k): return isinstance(x, (list, tuple)) and (len(x) > 0 and isinstance(x, tuple) and x[0] == k or any(has(y, k) for y in x))

def said(k, call, pre=""):
    """the line of main for the place number k"""
    return f'{pre}try {{ print("@{k}", {call}, take()) }} catch e {{ print("@{k}", "failed", e, take()) }}\n'
def fn(k, b, text): return f"fn p{k}() -> {b.T} {{\n{text}\n}}\n", said(k, f"p{k}()")

# --- places of a function
@place("function")
def _(k, b): return fn(k, b, b.fn())
@place("recursive")
def _(k, b): return f"fn p{k}(w_n: int) -> {b.T} {{\nif w_n > 0 {{ return p{k}(w_n - 1) }}\n{b.fn()}\n}}\n", said(k, f"p{k}(3)")
@place("method")
def _(k, b): return f"struct S{k} {{ w_v: int\nfn go(self) -> {b.T} {{\n{b.fn()}\n}}\n}}\n", said(k, f"S{k}(1).go()")
@place("method of an enum")
def _(k, b): return f"enum E{k} {{ A{k}(w_v: int), B{k}\nfn go(self, w_n: int) -> {b.T} {{\nreturn match self {{ A{k}(w_v) if w_v == w_n => {{\n{b.val()}\n}}\n_ => {b.d} }}\n}}\n}}\n", said(k, f"A{k}(2).go(2)")
@place("function in a function")
def _(k, b): return fn(k, b, f"let w_a = 5\nfn w_f(w_b: int) -> {b.T} {{\nw_a += w_b\n{b.fn()}\n}}\nlet w_r = w_f(2)\nif w_a != 7 {{ fail(\"LOST\") }}\nreturn w_r")
@place("function value")
def _(k, b): return fn(k, b, f"let w_f = () => {{\n{b.fn()}\n}}\nreturn w_f()")
@place("function value, passed on")
def _(k, b): return f"fn w_do{k}(w_n: int, w_f: fn(int) -> {b.T}) -> {b.T} {{ return w_f(w_n) }}\n" + f"fn p{k}() -> {b.T} {{\nreturn w_do{k}(4, w_x => {{\n{b.fn()}\n}})\n}}\n", said(k, f"p{k}()")
@place("function value of a global")
def _(k, b): return f"let g{k} = () => {{\n{b.fn()}\n}}\n", said(k, f"g{k}()")
@place("variables outside a function value")
def _(k, b): return fn(k, b, f"{b.parts()[0]}let w_f = () => {{\n{b.fn(decls=False)}\n}}\nreturn w_f()")
@place("variables outside a function in a function")
def _(k, b): return fn(k, b, f"{b.parts()[0]}fn w_f() -> {b.T} {{\n{b.fn(decls=False)}\n}}\nreturn w_f()")
@place("variables as parameters")
def _(k, b):
    t = B.Text(b.b["names"]); ds = b.b["decls"]
    return f"fn p{k}({', '.join(f'{t.v(d[1])}: {d[2]}' for d in ds)}) -> {b.T} {{\n{b.fn(decls=False)}\n}}\n", said(k, f"p{k}({', '.join(t.x(d[3]) for d in ds)})")
@place("variables as default parameters")
def _(k, b):
    t = B.Text(b.b["names"]); ds = b.b["decls"]
    return f"fn p{k}({', '.join(f'{t.v(d[1])}: {d[2]} = {t.x(d[3])}' for d in ds)}) -> {b.T} {{\n{b.fn(decls=False)}\n}}\n", said(k, f"p{k}()")
@place("variables as globals")
def _(k, b):
    where = {d[1]: f"g{k}_{b.b['names'][d[1]]}" for d in b.b["decls"]}
    return b.parts(where)[0] + f"fn p{k}() -> {b.T} {{\n{b.fn(where, False)}\n}}\n", said(k, f"p{k}()")
@place("variables as fields")
def _(k, b):
    n = b.b["names"]; where = {d[1]: "self.w_" + n[d[1]] for d in b.b["decls"]}; t = B.Text(n)
    fields = "\n".join(f"w_{n[d[1]]}: {d[2]} = {t.x(d[3])}" for d in b.b["decls"])
    return f"struct S{k} {{ {fields}\nfn go(self) -> {b.T} {{\n{b.fn(where, False)}\n}}\n}}\n", said(k, f"S{k}().go()")
@place("variables as columns", "run", "scalar")
def _(k, b):
    n = b.b["names"]; where = {d[1]: "w_row.w_" + n[d[1]] for d in b.b["decls"]}; t = B.Text(n)
    fields = "\n".join(f"w_{n[d[1]]}: {d[2]} = {t.x(d[3])}" for d in b.b["decls"])
    return f"table R{k} {{ {fields} }}\nfn p{k}(w_row: R{k}) -> {b.T} {{\n{b.fn(where, False)}\n}}\n", said(k, f"p{k}(R{k}.add())")
@place("in a loop, the last time")
def _(k, b): return fn(k, b, f"let w_r = {b.d}\nfor w_i in range(3) {{\ntake()\nw_r = {b.ifx()}\n}}\nreturn w_r")
@place("called again and again")
def _(k, b): return f"fn p{k}() -> {b.T} {{\n{b.fn()}\n}}\n", f"for w_i in range(4) {{ try {{ p{k}() }} catch _ {{}}\ntake() }}\n" + said(k, f"p{k}()")

# --- a block as a value inside a function
def value(name, before, after="return w_r", mode="run", *needs):
    @place(name, mode, *needs)
    def _(k, b, before=before, after=after): return fn(k, b, before.replace("$IF", b.ifx()).replace("$V", b.val()).replace("$D", b.d).replace("$T", b.T) + "\n" + after)
value("if as a value", "let w_r = $IF")
value("else as a value", "let w_r = if not yes() { $D } else {\n$V\n}")
value("elif as a value", "let w_r = if not yes() { $D } elif yes() {\n$V\n} else { $D }")
value("match as a value", "let w_r = match tick(3) * 0 { 1 => $D\n0 => {\nnoted.clear()\ntotal = 0\n$V\n}\n_ => $D }")
value("returned value", "return $IF", "")
value("value of a value", "let w_r = if yes() {\nlet w_q = $IF\nw_q\n} else { $D }")
value("part of a list", "let w_r = [$D, $IF, $D][1]")
value("part of a tuple", "let w_r = (1, $IF, 2.5)[1]")
value("value of a map", "let w_r = {7: $IF}[7]")
value("element of a comprehension", "let w_r = [if w_i == 1 {\n$V\n} else { $D } for w_i in range(3)][1]")
value("after ??", "let w_n: [$T] = []\nlet w_o: $T? = if yes() { none } else { $D }\nlet w_r = w_o ?? $IF", "return w_r", "run", "plain")
value("argument", "fn w_id(w_a: int, w_b: $T, w_c: int) -> $T { return if w_a + w_c == 9 { w_b } else { $D } }\nlet w_r = w_id(4, $IF, 5)")
value("assigned", "let w_r = $D\nw_r = $IF")
value("appended", "let w_l: [$T] = []\nw_l.append($IF)\nlet w_r = w_l[0]")
value("among many variables", 'let w_1 = 3\nlet w_2 = "q"\nlet w_3 = [1, 2]\nlet w_4 = 2.5\nlet w_5 = w_1 * 7\nlet w_6 = 0\nlet w_7 = w_5 + 1\nlet w_8 = w_7 + 1\nlet w_9 = w_8 + 1\nlet w_r = $IF\n'
    'if w_1 != 3 or w_2 != "q" or w_3 != [1, 2] or w_4 != 2.5 or w_5 != 21 or w_6 != 0 or w_7 != 22 or w_8 != 23 or w_9 != 24 { fail("LOST") }')
value("statements in if", "let w_r = $D\nif yes() {\nw_r = $IF\n}")
value("in try", "let w_r = $D\nlet w_e: str? = none\ntry {\nw_r = $IF\n} catch e { w_e = e }\nif w_e != none { fail(w_e) }")
value("in catch", "let w_r = $D\ntry { fail(\"x\") } catch _ {\nw_r = $IF\n}")
value("in a condition", "let w_r = $D\nif (if yes() {\nw_r = $IF\ntrue\n} else { false }) and yes() { return w_r }\nfail(\"LOST\")", "return w_r")
value("in the condition of a loop", "let w_r = $D\nlet w_n = 0\nwhile (if w_n == 0 {\nw_r = $IF\ntrue\n} else { false }) { w_n += 1 }")
value("after a loop that was left", "let w_r = $D\nfor w_i in range(9) {\nif w_i < 2 { continue }\ntry {\nw_r = $IF\nbreak\n} catch w_e { fail(w_e) }\n}")

value("in the guard of an arm", "let w_r = $D\nlet w_s = match 1 { 1 if (if yes() {\nw_r = $IF\ntrue\n} else { false }) => 5\n_ => 6 }\nif w_s != 5 { fail(\"LOST\") }")
value("in a sort key", "let w_r = $D\nlet w_s = sorted([1], key=w_x => {\nw_r = $IF\nreturn w_x\n})\nif w_s != [1] { fail(\"LOST\") }", "return w_r", "run", "stays")
value("in the condition of a comprehension", "let w_r = [$D]\nlet w_s = [w_x for w_x in [4] if (if yes() {\nw_r.append($IF)\ntrue\n} else { false })]\nif w_s != [4] { fail(\"LOST\") }", "return w_r[1]")
value("in an f-string", "let w_r = f\"<{$IF}>\"[1:-1]", "return w_r", "run", "str")
value("text of an error", "let w_r = \"\"\ntry { fail($IF) } catch w_e { w_r = w_e }", "return w_r", "run", "str", "calm")
value("function value kept in a list", "let w_r = $D\nlet w_fs = [w_x => {\nw_r = $IF\nreturn w_x + 1\n}]\nif w_fs[0](2) != 3 { fail(\"LOST\") }", "return w_r", "run", "stays")
value("in a loop over a map", "let w_r = $D\nlet w_m = {\"a\": 1, \"b\": 2}\nlet w_t = 0\nfor w_k, w_v in w_m.items() {\nw_t += w_v\nif w_k == \"b\" { w_r = $IF }\n}\nif w_t != 3 { fail(\"LOST\") }")
value("part of a value", "let w_r = $D\nlet w_o = One(3)\nmatch w_o { One(w_n) if w_n == 3 => {\nw_r = $IF\nif w_n != 3 { fail(\"LOST\") }\n}\n_ => {} }")

# --- values before main and defaults
def top(name, text, call, mode="run", *needs):
    @place(name, mode, "calm", *needs)
    def _(k, b, text=text, call=call):
        f = lambda t: t.replace("$IF", b.ifx()).replace("$V", b.val()).replace("$D", b.d).replace("$T", b.T).replace("$K", str(k))
        return f(text), said(k, f(call)) if call.count(",") == 0 or not call.startswith("=") else f'print("@{k}", {f(call[1:])})\n'
top("global", "let g$K = $IF\nlet h$K = take()\n", "=g$K, h$K")
top("global, else", "let g$K = if not yes() { $D } else {\n$V\n}\nlet h$K = take()\n", "=g$K, h$K")
top("global, match", "let g$K = match 1 { 2 => $D\n1 => {\n$V\n}\n_ => $D }\nlet h$K = take()\n", "=g$K, h$K")
top("global, list", "let g$K = [$D, $IF]\nlet h$K = take()\n", "=g$K[1], h$K")
top("global, comprehension", "let g$K = [if w_i == 1 {\n$V\n} else { $D } for w_i in range(3)]\nlet h$K = take()\n", "=g$K[1], h$K")
top("global, argument", "fn id$K(w_a: $T) -> $T { return w_a }\nlet g$K = id$K($IF)\nlet h$K = take()\n", "=g$K, h$K")
top("global, value of a value", "let g$K = if yes() {\nlet w_q = $IF\nw_q\n} else { $D }\nlet h$K = take()\n", "=g$K, h$K")
top("global, function value", "let g$K = (() => {\nreturn $IF\n})()\nlet h$K = take()\n", "=g$K, h$K")
top("global, default of a field", "struct S$K { w_v: $T = $IF }\nlet g$K = S$K()\nlet h$K = take()\n", "=g$K.w_v, h$K")
top("global, default parameter", "fn d$K(w_v: $T = $IF) -> $T { return w_v }\nlet g$K = d$K()\nlet h$K = take()\n", "=g$K, h$K")
top("default parameter", "fn d$K(w_n: int, w_v: $T = $IF) -> $T { return w_v }\n", "d$K(1)")
top("default parameter of a method", "struct S$K { w_n: int\nfn go(self, w_v: $T = $IF) -> $T { return w_v }\n}\n", "S$K(1).go()")
top("default of a field", "struct S$K { w_n: int, w_v: $T = $IF }\n", "S$K(1).w_v")
top("default of a field, from JSON", "struct S$K { w_n: int, w_v: $T = $IF }\nfn j$K() -> $T {\nlet w_s: S$K = parse_json(\"{\\\"w_n\\\": 1}\")\nreturn w_s.w_v }\n", "j$K()", "run", "column")
top("default of a value", "enum E$K { A$K(w_n: int, w_v: $T = $IF), B$K }\nfn q$K() -> $T { return match A$K(1) { A$K(_, w_v) => w_v\nB$K => $D } }\n", "q$K()")
top("default of a column", "table R$K { w_n: int, w_v: $T = $IF }\n", "R$K.add(w_n=1).w_v", "run", "column")
top("default parameter, in a function value", "fn d$K(w_n: int, w_v: $T = $IF) -> $T { return w_v }\nfn u$K() -> $T {\nlet w_f = () => d$K(1)\nreturn w_f()\n}\n", "u$K()")
top("default parameter of a default", "fn d$K(w_v: $T = $IF) -> $T { return w_v }\nfn u$K(w_v: $T = d$K()) -> $T { return w_v }\n", "u$K()")
top("default parameter, after a failure", "fn d$K(w_n: int, w_v: $T = $IF) -> $T { return w_v }\nfn u$K() -> $T {\nlet w_r = $D\nlet w_a = 4\ntry {\nw_a = 5\nw_r = d$K(1)\nfail(\"x\")\n} catch _ { w_a += 1 }\nif w_a != 6 { fail(\"LOST\") }\nreturn w_r\n}\n", "u$K()")
@place("default of a function in a function", "run", "calm")
def _(k, b): return fn(k, b, f"fn w_f(w_n: int, w_v: {b.T} = {b.ifx()}) -> {b.T} {{ return w_v }}\nreturn w_f(1)")

# --- the test block itself, and routes: asked with `call` in a test, or over HTTP in a service that runs
def ask(method, path, body=None, kept=True): return (method, path, body, kept)  # kept: the value lies in kept{k}, otherwise it is the answer
def keep(k, b): return f"let kept{k}: [{b.T}] = []\n"
def body_keeps(k, b, pause=""): d, s, t = b.parts(); return f'{d}{pause}{s}kept{k}.append({t.x(b.b["x"])})\n'

@place("test", "test only", "calm")
def _(k, b): d, s, t = b.parts(); return f'test "p{k}" {{\n{d}{s}print("@{k}", {t.x(b.b["x"])}, take())\n}}\n', ""
@place("route", "test", "calm")
def _(k, b): return f'{keep(k, b)}route GET "/p{k}" () -> str {{\n{body_keeps(k, b)}return "ok"\n}}\n', ask("GET", f"/p{k}")
@place("route that returns", "test", "str", "sure")
def _(k, b): return f'route POST "/p{k}/{{w_id}}" (w_id: int, w_q: str = "") -> str {{\n{b.fn()}\n}}\n', ask("POST", f"/p{k}/7", None, False)
@place("parameter of a route", "test", "str", "sure")
def _(k, b): return f'fn a{k}(req: Request) -> str {{\n{b.fn()}\n}}\nroute GET "/p{k}" (w_v: str = a{k}) -> str {{ return w_v }}\n', ask("GET", f"/p{k}", None, False)
@place("default of a query parameter", "test", "str", "calm")
def _(k, b): return f'route GET "/p{k}" (w_v: str = {b.ifx()}) -> str {{ return w_v }}\n', ask("GET", f"/p{k}", None, False)
@place("default of a field in a body", "test", "calm", "column")
def _(k, b): return f'struct S{k} {{ w_n: int, w_v: {b.T} = {b.ifx()} }}\n{keep(k, b)}route POST "/p{k}" (body: S{k}) -> str {{\nkept{k}.append(body.w_v)\nreturn "ok"\n}}\n', ask("POST", f"/p{k}", '{"w_n": 1}')
@place("events, after a pause", "test", "calm")
def _(k, b): return f'{keep(k, b)}route GET "/p{k}" () -> Events {{\n{body_keeps(k, b, "sleep(0.001)" + chr(10))}send("ok")\n}}\n', ask("GET", f"/p{k}")
@place("events, in try after a pause", "test", "calm")
def _(k, b): return f'{keep(k, b)}route GET "/p{k}" () -> Events {{\nlet w_a = 1\ntry {{\nw_a = 2\nsleep(0.001)\nkept{k}.append({b.ifx()})\nw_a += 1\nsleep(0.001)\nfail("x")\n}} catch _ {{ w_a += 10 }}\nif w_a != 13 {{ kept{k}.clear() }}\nsend("ok")\n}}\n', ask("GET", f"/p{k}")
@place("route, after fetch", "test", "calm")
def _(k, b): return f'{keep(k, b)}route GET "/p{k}" () -> str {{\n{body_keeps(k, b, f"""let w_a = fetch("http://127.0.0.1:PORT/four"){chr(10)}""")}return w_a.body\n}}\n', ask("GET", f"/p{k}")
@place("route, in try with fetch", "test", "calm")
def _(k, b): return f'{keep(k, b)}route GET "/p{k}" () -> str {{\nlet w_a = 1\ntry {{\nw_a = 2\nlet w_b = fetch("http://127.0.0.1:PORT/four")\nkept{k}.append({b.ifx()})\nw_a += len(w_b.body)\nfail("x")\n}} catch _ {{ w_a += 10 }}\nif w_a != 16 {{ kept{k}.clear() }}\nreturn "ok"\n}}\n', ask("GET", f"/p{k}")
# --- only in a service that runs
@place("every", "serve", "calm")
def _(k, b): d, s, t = b.parts(); return f'let ran{k} = false\nevery 0.01 {{\nif not ran{k} {{\nran{k} = true\n{d}{s}print("@{k}", {t.x(b.b["x"])}, take())\n}}\n}}\n', ""
@place("migrate", "serve", "calm")
def _(k, b): d, s, t = b.parts(); return f'migrate "m{k}" {{\n{d}{s}print("@{k}", {t.x(b.b["x"])}, take())\n}}\n', ""

@place("migrate a row", "serve", "calm")
def _(k, b): d, s, t = b.parts(); return f'migrate "m{k}" (w_row: Base) {{\n{d}{s}print("@{k}", {t.x(b.b["x"])}, take())\n}}\n', ""

@place("new column on stored rows", "serve", "calm", "column")
def _(k, b): return f'table Old{k} {{ n: int, w_s: str = take(), w_v: {b.T} = {b.ifx()}, w_t: str = take() }}\nlet ran{k} = false\nevery 0.01 {{\nif not ran{k} {{\nran{k} = true\nlet w_o = Old{k}.get(1)!\nif w_o.n == {k} {{ print("@{k}", w_o.w_v, w_o.w_t) }}\n}}\n}}\n', ""

# ---------------------------------------------------------------- run

BASE = "table Base { n: int }\n"  # a migrate runs only on a data folder that was there before
OLD = 160  # tables with one row each, which get a new column with a default
FIRST = BASE + "".join(f"table Old{k} {{ n: int }}\n" for k in range(OLD)) + "let turns = 0\nevery 0.01 {\n    turns += 1\n    if turns == 1 {\n        Base.add(n=1)\n" + "".join(f"        Old{k}.add(n={k})\n" for k in range(OLD)) + "    } else { exit(0) }\n}\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n"

# what the language does not have yet; the program is refused with a message, so nobody gets a wrong result
KNOWN = [("f-string", "is not closed"), ("default", "in a function value is not supported yet"), ("function value", "the returned value should be"), ("function value", "the types of these values are not known yet")]
def known(p, r): return isinstance(r, tuple) and r[0] == "refused" and any(w in p and m in r[1] for w, m in KNOWN)

def asked(k, how, top, mode):
    """the text for a route: in a test the line that calls it, in a service a second route that shows what came out"""
    method, path, body, kept = how
    if mode == "web": return top + f'route GET "/show{k}" () -> str {{ return f"{{{f"kept{k}[0]" if kept else chr(34) * 2}}} {{take()}}" }}\n', ""
    call = f'call("{method}", "{path}"' + (f", body={body}" if body else "") + ")"
    return top, f'if {call}.status == 200 {{ print("@{k}", kept{k}[0], take()) }}\n' if kept else f'print("@{k}", {call}.body, take())\n'

def serve_and_ask(exe, port, data, what):
    """starts the service, asks every route once and then what it left"""
    os.makedirs(data, exist_ok=True); lines = []
    for f in os.listdir(data): os.unlink(os.path.join(data, f))
    p = subprocess.Popen([exe, str(port), data], cwd=os.path.dirname(data), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    def get(method, path, body=None):
        c = http.client.HTTPConnection("127.0.0.1", port, timeout=20); c.request(method, path, body, {"Content-Type": "application/json"} if body else {}); r = c.getresponse(); t = r.read().decode(); c.close(); return r.status, t
    try:
        for _ in range(400):
            try: get("GET", "/four"); break
            except OSError: time.sleep(0.02)
            if p.poll() is not None: break
        for k, (method, path, body, kept) in enumerate(what):
            status, text = get(method, path, body); shown, rest = get("GET", f"/show{k}")
            if status == shown == 200: lines.append(f"@{k} " + (rest if kept else text + rest))
    except (OSError, http.client.HTTPException): pass
    rc = p.poll()
    if rc is None: p.terminate()
    err = p.communicate(timeout=30)[1].decode("utf-8", "replace")
    return (0 if rc is None else rc), "\n".join(lines), err or f"exit {rc}"

def sh(cmd, cwd, limit):
    try: p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=limit, stdin=subprocess.DEVNULL); return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired as t: return "time", (t.stdout or b"").decode("utf-8", "replace"), ""

def fresh(first, port, work, data):
    """the data folder as the program before this one left it"""
    old = os.path.join(work, "first")
    if not os.path.isdir(old): sh([first, str(port), old], work, 60)
    os.makedirs(data, exist_ok=True)
    for f in os.listdir(data): os.unlink(os.path.join(data, f))
    for f in os.listdir(old): shutil.copy(os.path.join(old, f), data)

def go(exe, first, mode, port, work, what, foreign):
    """runs a program that was built: (exit status, output, errors, how often it was started again)"""
    data = os.path.join(work, "data")
    end = time.time() + 60; again = -1
    while again < 2:  # under emulation about one start in 200 falls over: only what comes three times counts
        again += 1
        if mode == "serve": fresh(first, port, work, data)
        rc, out, err = serve_and_ask(exe, port, data, what) if mode == "web" else sh([exe] + ([str(port), data] if mode == "serve" else []), work, 60)
        if "address already in use" in err and time.time() < end: again -= 1; time.sleep(0.3); continue  # another program has the port
        if rc == 0 or not foreign: break
    return rc, out, err or f"exit {rc}", again

def far():
    """the other end of --run: the programs come in through the pipe"""
    size, more, mode, port, what = json.loads(sys.stdin.buffer.readline()); work = tempfile.mkdtemp(prefix="places-far-")
    try:
        for name, n in (("main.exe", size), ("first.exe", more)):
            with open(os.path.join(work, name), "wb") as f: f.write(sys.stdin.buffer.read(n))
            os.chmod(os.path.join(work, name), 0o755)
        print(json.dumps(go(os.path.join(work, "main.exe"), os.path.join(work, "first.exe"), mode, port, work, what, True)))
    finally: shutil.rmtree(work)

def length(t):
    """for an index below 0 the length stands in the message or not, depending on the type of the list; this is not a find"""
    return re.sub(r"(index out of range \[-\d+\]) with length \d+", r"\1", t)

class Runner:
    def __init__(self, a, package=None):
        self.prefix = shlex.split(getattr(a, "run", None) or "")
        self.a, self.work = a, os.path.abspath(a.work); os.makedirs(self.work, exist_ok=True); self.port = 10000 + os.getpid() % 10000; self.zepto = os.path.join(package or a.package, "bin/zepto")
        self.flip = False; self.count = collections.Counter(); self.refused = collections.Counter(); self.example = {}; self.n = 0

    def sh(self, cmd, limit): self.count["processes"] += 1; return sh(cmd, self.work, limit)

    def first(self):
        """the program before this one, which leaves the data folder"""
        if os.path.exists(os.path.join(self.work, "first.exe")): return
        with open(os.path.join(self.work, "first.zepto"), "w") as f: f.write(FIRST)
        self.sh([self.zepto, "build", *(["--target", self.a.target] if self.a.target else []), "first.zepto", "-o", "first.exe"], 300)

    def start(self, exe, mode, items):
        """what a program that was built does; with --run it goes there through the pipe, a shared folder can lag behind"""
        what = [PLACES[p][0](k, b)[1] for k, (b, p) in enumerate(items)] if mode == "web" else None
        if not self.prefix: return go(exe, os.path.join(self.work, "first.exe"), mode, self.port, self.work, what, bool(self.a.target))
        with open(exe, "rb") as f: main = f.read()
        first = b""
        if mode == "serve":
            with open(os.path.join(self.work, "first.exe"), "rb") as f: first = f.read()
        head = json.dumps([len(main), len(first), mode, self.port, what]).encode() + b"\n"
        try: p = subprocess.run([*self.prefix, "python3", os.path.abspath(__file__), "--far"], cwd=self.work, capture_output=True, timeout=400, input=head + main + first)
        except subprocess.TimeoutExpired: return "time", "", "", 0
        if p.returncode: raise SystemExit("PLACES NOTHING TESTED: the other system does not answer: " + p.stderr.decode("utf-8", "replace")[-300:])
        return json.loads(p.stdout)

    def text(self, items, mode):
        """the program, and for each line the item it belongs to"""
        tops, mains, owner = [], [], []
        gone = "".join(f"drop Old{k}\n" for k in range(OLD) if not (k < len(items) and items[k][1] == "new column on stored rows")) if mode == "serve" else ""
        for k, (b, p) in enumerate(items):
            t, m = PLACES[p][0](k, b)
            if isinstance(m, tuple): t, m = asked(k, m, t, mode)
            tops.append(B.indent(t).replace("PORT", str(self.port))); mains.append(B.indent(m))
        out = [B.PRELUDE]; owner += [None] * B.PRELUDE.count("\n")
        for k, t in enumerate(tops): out.append(t); owner += [k] * t.count("\n")
        head = {"run": "fn main() {\n", "test": 'route GET "/four" () -> str { return "four" }\nfn main() {}\ntest "all" {\nfake_fetch("http://", Response("four"))\n', "web": 'route GET "/four" () -> str { return "four" }\nfn main() {\n    serve(port=int(args()[0]), data=args()[1])\n', "serve": BASE + gone + 'let turns = 0\nevery 0.01 {\n    turns += 1\n    if turns > 2 { exit(0) }\n}\nfn main() {\n    serve(port=int(args()[0]), data=args()[1])\n'}[mode]
        out.append(head); owner += [None] * head.count("\n")
        for k, m in enumerate(mains): out.append(m); owner += [k] * m.count("\n")
        out.append("}\n"); return "".join(out), owner

    def once(self, items, mode):
        """({number: line}, refused {number: message}, what went wrong)"""
        text, owner = self.text(items, mode); src = os.path.join(self.work, "main.zepto"); exe = os.path.join(self.work, "main.exe")
        open(src, "w").write(text); self.count["programs"] += 1
        if mode == "test": rc, out, err = self.sh([self.zepto, "test", "main.zepto"], 120)
        else:
            if os.path.exists(exe): os.unlink(exe)
            rc, out, err = self.sh([self.zepto, "build", *(["--release"] if self.a.release else []), *(["--target", self.a.target] if self.a.target else []), "main.zepto", "-o", "main.exe"], 600)
            if rc == 0 and not os.path.exists(exe): return {}, {}, "no program"
            if rc == 0:
                if mode == "serve": self.first()
                rc, out, err, again = self.start(exe, mode, items); self.count["started again"] += again
        errors = {}
        for m in re.finditer(r"main\.zepto:(\d+):\d+: error: (.*)", out + err):
            k = owner[int(m[1]) - 1] if int(m[1]) <= len(owner) else None
            if k is not None: errors.setdefault(k, m[2])
        lines = {}
        for m in re.finditer(r"^(?:    > )?@(\d+) (.*)$", out, re.M): lines.setdefault(int(m[1]), m[2])
        return lines, errors if not lines else {}, f"exit {rc}: " + " / ".join((err.strip() or out.strip()).split("\n")[-3:])[:300]

    def results(self, items, mode, alone=False):
        """for each item its line, or a tuple (kind, message)"""
        if not items: return []
        lines, errors, why = self.once(items, mode)
        out = [lines.get(k) for k in range(len(items))]
        left = [k for k in range(len(items)) if out[k] is None]
        if not left: return out
        if errors:
            for k, m in errors.items(): out[k] = ("refused", m)
        elif len(items) == 1: return [("refused" if "native:" in why or "error" in why and "exit 1" in why else "crash", why)]
        left = [k for k in range(len(items)) if out[k] is None]
        for part in ([left] if errors or len(left) < len(items) and len(left) > 1 and not alone else [left[:len(left) // 2], left[len(left) // 2:]]):
            for k, r in zip(part, self.results([items[k] for k in part], mode, alone=not errors)): out[k] = r
        return out

    def test(self, items):
        """[(body, place, right, got)] of all items whose line is not the right one"""
        bad = []
        native = self.a.release or self.a.target
        for mode in ("run", "test", "test only", "serve"):
            part = [(b, p) for b, p in items if PLACES[p][1] == mode]
            if mode == "test" and (self.flip or native): mode = "web"
            if mode == "run" and self.flip and not native or mode == "test only" and not native: mode = "test"  # the same, called from a test
            if mode == "test only": continue
            for (b, p), r in zip(part, self.results(part, mode)):
                self.count["compared"] += 1
                if r == b.line or isinstance(r, str) and length(r) == length(b.line): continue
                if isinstance(r, tuple) and r[0] == "refused": self.count["refused"] += 1; self.refused[p if "function" != p else "function", re.sub(r"`[^`]*`|\d+", "..", r[1])[:110]] += 1; self.example.setdefault(re.sub(r"`[^`]*`|\d+", "..", r[1])[:110], (b, p)); 
                bad.append((b, p, b.line, r))
        return bad

# ---------------------------------------------------------------- shorter programs

def smaller(x):
    """trees that are one step smaller than x"""
    if isinstance(x, list):
        n = len(x); size = n
        while size >= 1:
            for i in range(0, n, size): yield x[:i] + x[i + size:]
            size //= 2
        for i, s in enumerate(x):
            for inner in splice(s): yield x[:i] + inner + x[i + 1:]
            for t in smaller(s): yield x[:i] + [t] + x[i + 1:]
        return
    if not isinstance(x, tuple) or not x: return
    if len(x) > 1 and isinstance(x[0], str) and x[1] in B.TYPES and x[0] in EXPR:
        least = B.plain(x[1])
        if x != least and x[0] != "lit": yield least
        if x[0] == "lit" and x[1] == INT and x[2] not in (0, 1): yield ("lit", INT, 1)
        for y in parts(x):
            if y is not x and y[1] == x[1]: yield y
    if x[0] == "if" and isinstance(x[1], tuple):
        if x[2] is not None: yield ("if", x[1], None)
        for i in range(len(x[1])):
            if len(x[1]) > 1: yield ("if", x[1][:i] + x[1][i + 1:], x[2])
    for i, y in enumerate(x):
        if i and isinstance(y, (tuple, list)):
            for t in smaller(y): yield x[:i] + (t,) + x[i + 1:]

EXPR = {"lit", "var", "some", "bin", "neg", "not", "and", "or", "cmp", "in", "list", "tup", "set", "map", "pair", "kind", "call", "callv", "meth", "ix", "slice", "fld", "tix", "else", "bang", "fstr", "ifx", "matchx", "comp", "sortk"}
def parts(x):
    for y in x[2:]:
        if isinstance(y, tuple) and len(y) > 1:
            if isinstance(y[0], str) and y[0] in EXPR and y[1] in B.TYPES: yield y
            yield from parts(("", "", *y) if not (isinstance(y[0], str) and y[0] in EXPR) else y)
        elif isinstance(y, list): yield from parts(("", "", *y))

def splice(s):
    k = s[0]
    if k == "if": yield from ([*b] for _, b in s[1]); yield from ([[*s[2]]] if s[2] is not None else [])
    if k in ("while", "for"): yield [*(s[2] if k == "while" else s[3])]
    if k == "try": yield [*s[1]]; yield [*s[3]]
    if k == "match": yield from ([*b] for _, _, b in s[2])

def size(x): return 1 + sum(map(size, x)) if isinstance(x, (list, tuple)) else 1

def shorten(run, b, p, seconds=60):
    """the smallest body found that is still wrong in place p and right in a plain function, if this one was"""
    end = time.time() + seconds; sane = None if p == "function" else "function"
    kind = lambda r: r[0] if isinstance(r, tuple) else "wrong"
    first = {q: r for _, q, _, r in run.test([(b, p)] + ([(b, sane)] if sane else []))}
    if p not in first: return b, None
    own = Body({**b.b, "names": {i: i for i in b.b["names"]}})  # a name for each variable, or a block that is taken apart brings two of the same name together
    if p not in {q for _, q, _, _ in run.test([(own, p)])}: return b, first[p]
    b = own
    if sane in first: sane = None
    want, best, tried = kind(first[p]), b, 0
    def candidates(tree):
        for part in ("stmts", "decls", "x"):
            if part == "x":
                for y in smaller(tree["x"]): yield {**tree, "x": y}
                if tree["x"][0] == "ifx": yield {**tree, "x": tree["x"][3][1], "stmts": tree["stmts"][:-1] + tree["x"][3][0] + tree["stmts"][-1:]}
            else:
                for y in smaller(tree[part]): yield {**tree, part: y}
    again = True
    while again and time.time() < end:
        again = False; batch = []; gen = candidates(best.b)
        while time.time() < end:
            batch = []
            for c in gen:
                if any(len(d) != 5 or d[0] != "let" for d in c["decls"]) or not c["decls"]: continue
                if c["stmts"] and c["stmts"][-1][0] == "obs": c = {**c, "stmts": c["stmts"][:-1] + [("obs", tuple(i for i in c["stmts"][-1][1] if any(d[1] == i for d in c["decls"])))]}
                try: n = Body(c)
                except Exception: continue
                if not n.fits(PLACES[p][2]) or size(c["stmts"]) + size(c["decls"]) + size(c["x"]) >= size(best.b["stmts"]) + size(best.b["decls"]) + size(best.b["x"]): continue
                batch.append(n)
                if len(batch) == 24: break
            if not batch: break
            wrong = {}
            for n, q, _, r in run.test([(n, q) for n in batch for q in ([p, sane] if sane else [p])]): wrong.setdefault(id(n), {})[q] = kind(r)
            good = [n for n in batch if wrong.get(id(n), {}).get(p) == want and (not sane or sane not in wrong[id(n)])]
            if good: best = min(good, key=lambda n: size(n.b["stmts"]) + size(n.b["decls"]) + size(n.b["x"])); again = True; break
    last = {q: r for _, q, _, r in run.test([(best, p)])}
    return best, last.get(p)

def older(run, old, bad):
    """of the items that are not right now, those that were right in an older version"""
    if not bad: return []
    wrong = {(id(b), p) for b, p, _, _ in old.test([(b, p) for b, p, _, _ in bad])}
    return [(b, p, r) for b, p, _, r in bad if (id(b), p) not in wrong]

def main():
    if sys.argv[1:2] == ["--far"]: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); return far()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # a program that dies under emulation would leave a gigabyte behind, each time
    ap = argparse.ArgumentParser(); ap.add_argument("package"); ap.add_argument("work"); ap.add_argument("--minutes", type=float, default=1); ap.add_argument("--seed", type=int, default=1); ap.add_argument("--bodies", type=int, default=12)
    ap.add_argument("--batches", type=int, help="so many times BODIES, whatever the time"); ap.add_argument("--try", dest="tries", action="store_true", help="only bodies with a try of their own that fit into one of the places of --only"); ap.add_argument("--only"); ap.add_argument("--without"); ap.add_argument("--release", action="store_true"); ap.add_argument("--target"); ap.add_argument("--run", help="what stands before a program to run it on its own system"); ap.add_argument("--old", help="an older package: lists what it did right and this one does not"); ap.add_argument("--mask", action="store_true"); ap.add_argument("--show", type=int, default=6); ap.add_argument("--seconds", type=float, default=40)
    a = ap.parse_args(); a.package = os.path.abspath(a.package); Body.mask = a.mask; run = Runner(a); rand = random.Random(a.seed); end = time.time() + a.minutes * 60
    chosen = [p for p in PLACES if (not a.only or p in a.only.split(";")) and (not a.without or p not in a.without.split(";"))]
    old = None; lost = collections.Counter(); lost_one = {}
    if a.old: b = argparse.Namespace(**{**vars(a), "work": a.work + "-old"}); old = Runner(b, os.path.abspath(a.old))
    kinds = {}; bodies = trouble = 0; per = collections.Counter()
    turns = 0
    while turns < a.batches if a.batches else time.time() < end:
        turns += 1; batch = []; run.flip = rand.random() < 0.2
        while len(batch) < a.bodies:
            tree = B.Make(rand, rand.choice([6, 10, 16, 24])).body()
            try: b = Body(tree)
            except B.Discard: continue
            if b.failed and rand.random() < 0.75: continue
            if a.tries and not ((has(b.b["stmts"], "try") or has(b.b["x"], "try")) and any(b.fits(PLACES[p][2]) for p in chosen)): continue
            batch.append(b)
        # a body the compiler refuses in a plain function says something about this generator, not about a place
        bad = run.test([(b, "function") for b in batch]); plain = {id(b): r for b, _, _, r in bad}; items = []
        for b in batch:
            r = plain.get(id(b)); inner = any(has(b.b[q], w) for q in ("stmts", "x") for w in ("fn", "pass", "sortk")) and rand.random() < 0.97
            if isinstance(r, tuple) and r[0] == "refused": trouble += 1; continue
            bodies += 1; items += [(b, p) for p in chosen if p != "function" and b.fits(PLACES[p][2]) and not (inner and "default" in p and p != "variables as default parameters")]  # refused, and dear to find out
            if r is not None: kinds.setdefault(("function", r[0] if isinstance(r, tuple) else "wrong"), []).append((b, r))
        for _, p in items: per[p] += 1
        found = run.test(items)
        if old:
            old.flip = run.flip
            for b, p, r in older(run, old, bad + found): lost[p, r[0] if isinstance(r, tuple) else "wrong"] += 1; lost_one.setdefault((p, r[0] if isinstance(r, tuple) else "wrong"), (b, r))
        for b, p, _, r in found:
            if not known(p, r): kinds.setdefault((p, r[0] if isinstance(r, tuple) else "wrong"), []).append((b, r))
    print(f"{bodies} bodies in {len(chosen)} places, {run.count['compared']} outputs compared with Python, {run.count['programs']} programs, {trouble} bodies refused everywhere" + (f", {run.count['started again']} started again" if run.count['started again'] else ""))
    for (p, m), n in run.refused.most_common(14): print(f"  refused {n:4} {p}: {m}")
    for (p, kind), n in lost.items(): print(f"LOST {kind}: {p}: {n} right in the older version: {str(lost_one[p, kind][1])[:150]}")
    if old: print(f"{sum(lost.values())} outputs that the older version had right and this one has not")
    shown = 0
    for (p, kind), l in sorted(kinds.items(), key=lambda x: (x[0][1] == "refused", -len(x[1]))):
        print(f"FIND {kind}: {p}: {len(l)} of {per[p] or bodies} bodies")
        if shown >= a.show: continue
        shown += 1; b, r = min(l, key=lambda x: size(x[0].b["stmts"])); b, got = shorten(run, b, p, a.seconds)
        t, m = PLACES[p][0](0, b); t, m = asked(0, m, t, "test") if isinstance(m, tuple) else (t, m); print("    " + (B.indent(t) + B.indent(m)).replace("\n", "\n    ").rstrip()); print(f"    right: {b.line}\n    got:   {got if got else 'not again: ' + str(r)}")
    print("PLACES NOTHING TESTED" if not bodies else "PLACES WRONG" if kinds else "PLACES OK"); sys.exit(2 if not bodies else 1 if kinds else 0)

if __name__ == "__main__": main()
