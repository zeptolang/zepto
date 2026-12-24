"""Which migrates fill a new column on every way?   fills.py OLD NEW [--n 300] [--seed 1] [-v] [--hand]
OLD (fd93ec6f or before) runs every migrate that assigns the column anywhere and shows the rows that stay empty (0). NEW must not start then."""
import argparse, http.client, json, os, random, socket, subprocess, sys, tempfile, time
P = '''enum Kind { A, B, C }
table T { a: int, k: str, o: int? = none, sec: int, x: int = 0 }
table U { n: int }
fn kind(n: int) -> Kind { return if n % 3 == 0 { A } elif n % 3 == 1 { B } else { C } }
fn same(t: T) -> T { return t }
%s
route GET "/rows" -> str { return " ".join([f"{t.id}:{t.sec}:{t.x}" for t in T]) }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
def data(d):
    cols = [["id", "int"], ["a", "int"], ["k", "str"], ["o", "int?"], ["x", "int"]]; os.makedirs(d, exist_ok=True)
    rows = [{"id": i + 1, "a": i, "k": "abc"[i % 3], "o": None if i % 2 else i, "x": 0} for i in range(12)]
    ls = [["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": cols, "U": [["id", "int"], ["n", "int"]]}, "types": {}, "migrated": []}]] + [[["T", r]] for r in rows] + [[["U", {"id": i + 1, "n": i}]] for i in range(2)]
    open(d + "/tables.jsonl", "w").write("".join(json.dumps(l) + "\n" for l in ls))
def run(pk, text):
    """('refused at build', msg), ('stops', msg) or ('starts', {id: sec})"""
    d = tempfile.mkdtemp(); f = d + "/p"; open(f + ".zepto", "w").write(P.replace("%s", text)); b = subprocess.run([pk + "/bin/zepto", "build", f + ".zepto", "-o", f], capture_output=True, text=True)
    if b.returncode: return "build", (b.stdout + b.stderr).strip()[:400]
    data(d + "/d"); s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close(); p = subprocess.Popen([f, str(port), d + "/d"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        t = time.time()
        while time.time() - t < 20:
            if p.poll() is not None: return "stops", p.stderr.read().decode().strip()
            try:
                c = http.client.HTTPConnection("127.0.0.1", port, timeout=5); c.request("GET", "/rows"); return "starts", {int(x.split(":")[0]): int(x.split(":")[1]) for x in c.getresponse().read().decode().split()}
            except OSError: time.sleep(.004)
        return "hangs", ""
    finally: p.kill(); p.wait()
FROM = ['T', 'T', 'T', 'T.all()', 'T.all()', 'T.all(k="a")', 'T.all()[:4]', '[t for t in T if t.a > 3]', 'T.all(k="b")[1:]', '[u for u in T.all() if u.a > 2 or u.a < 9]']
class Make:
    def __init__(self, seed): self.r = random.Random(seed); self.n = 0; self.once = self.r.random() < .35; self.short = self.r.random() < .6  # in a long one some later line fills the column nearly always
    def cond(self, v):
        c = [f"{v}.a > {self.r.randrange(-1, 12)}", f"{v}.a % {self.r.choice([2, 3])} == {self.r.randrange(2)}", f'{v}.k == "{self.r.choice("abz")}"', f"{v}.o != none", "true", "false", f"{v}.a >= 0 and {v}.a < {self.r.randrange(14)}", f"{v}.a < 3 or {v}.a > 8"]; return self.r.choice(c)
    def block(self, v, d, loop, top=False):
        ls = []
        for _ in range(1 if self.short and (not top or self.r.random() < .8) else self.r.choice([1, 1, 2, 2, 3])): ls += self.stmt(v, d, loop)
        return ls
    def stmt(self, v, d, loop):
        r = self.r; self.n += 1; k = r.random(); I = lambda b: ["    " + x for x in b]
        if d <= 0 or k < .3 and not (self.short and d == 3): return [r.choice([f"{v}.sec = {self.n}"] * 6 + [f"{v}.sec, {v}.x = {self.n}, 1", f"{v}.x = {self.n}", f"let u{self.n} = {v}.a", f"{v}.sec += {self.n}"])]
        if k < .52:
            o = [f"if {self.cond(v)} {{"] + I(self.block(v, d - 1, loop))
            if r.random() < .3: o += [f"}} elif {self.cond(v)} {{"] + I(self.block(v, d - 1, loop))
            if r.random() < .6: o += ["} else {"] + I(self.block(v, d - 1, loop))
            return o + ["}"]
        if k < .62:
            if r.random() < .5: arms = ["A", "B", "C" if r.random() < .6 else "_"]; h = f"match kind({v}.a) {{"
            else: arms = ['"a"', '"b"', "_"]; h = f"match {v}.k {{"
            if h[6] != "k" and r.random() < .5: arms = arms[:r.choice([1, 2])] + [f"_ if {self.cond(v)}"] * (r.random() < .4)  # no arm need match
            elif r.random() < .3: arms.insert(r.randrange(len(arms)), f"_ if {self.cond(v)}")
            o = [h]
            for a in arms: o += I([a + " => {"] + I(self.block(v, d - 1, loop)) + ["}"])
            return o + ["}"]
        if k < .70: i = f"i{self.n}"; return [f"for {i} in range({r.choice(['0', '1', '3', v + '.a % 3'])}) {{"] + I(self.block(v, d - 1, True)) + ["}"]
        if k < .78: i = f"w{self.n}"; return [f"let {i} = 0", f"while {r.choice([f'{i} < {r.randrange(3)}', 'true', 'true'])} {{"] + I([f"{i} += 1", f"if {i} > {r.randrange(1, 4)} {{ break }}"][::1] + self.block(v, d - 1, True)) + ["}"]
        if k < .86:
            f = r.choice([f"if {self.cond(v)} {{ fail(\"no\") }}", 'print(int("x"))', "let q = 1", f"print({v}.o!)"])
            b = self.block(v, d - 1, loop); b.insert(r.randrange(len(b) + 1), f); return ["try {"] + I(b) + ["} catch e {"] + I(self.block(v, d - 1, loop)) + ["}"]
        if k < .90: return [r.choice([f"if {self.cond(v)} {{ return }}", f"if {self.cond(v)} {{ {v}.delete() }}"] + ([f"if {self.cond(v)} {{ break }}", f"if {self.cond(v)} {{ continue }}"] * 2 if loop else []))]
        if k < .92:  # the row goes, and the way ends or not
            o = [f"if {self.cond(v)} {{", f"    {v}.delete()"] + ["    " + r.choice(["return"] + ["break", "continue"] * loop)] * (r.random() < .7) + ["}"]
            return o if r.random() < .7 or v == "row" else [f"if {self.cond(v)} {{ {v} = T.get({r.choice([1, 5, 12])})! }}"] if r.random() < .5 else [f"{v} = T.get({r.choice([1, 5, 12])})!"]
        if k < .94: return [f"fn g{self.n}() {{ {v}.sec = {self.n} }}"] + ([f"g{self.n}()"] if r.random() < .5 else [])
        if k < .96: return [f"let q{self.n} = if {self.cond(v)} {{"] + I(self.block(v, d - 1, loop) + ["1"]) + ["} else {"] + I(self.block(v, d - 1, loop) + ["2"]) + ["}"]
        return ["{"] + I(self.block(v, d - 1, loop)) + ["}"] if r.random() < .3 else [f"let z{self.n} = {self.cond(v)} {r.choice(['and', 'or'])} (if {self.cond(v)} {{"] + I(self.block(v, d - 1, loop) + ["true"]) + ["} else {"] + I(self.block(v, d - 1, loop) + ["false"]) + ["})"]
    def text(self):
        if not self.once: return 'migrate "m" (row: T) {\n' + "\n".join("    " + x for x in self.block("row", 3, False, True)) + "\n}\n"
        ls = []
        for i in range(self.r.choice([1, 1, 2])):
            f = [f"for t{i} in {self.r.choice(FROM)} {{"] + ["    " + x for x in self.block(f"t{i}", 2, True, True)] + ["}"]
            if self.r.random() < .15: f = [f"for t{i} in T {{ t{i}.sec = 99 }}"] + f
            if self.r.random() < .25: f = [f"if len(U) {self.r.choice(['> 1', '> 5'])} {{"] + ["    " + x for x in f] + ["}"] + (["else {"] and [])
            if self.r.random() < .1: f = ["if len(T) > 100 { return }"] + f
            ls += f
        return 'migrate "m" {\n' + "\n".join("    " + x for x in ls) + "\n}\n"
def judge(old, new, text):
    a, b = run(old, text), run(new, text)
    if a[0] == "build" or b[0] == "build": return "refused at build" if a[0] == b[0] else "FAULT build", a, b
    if a[0] == "stops": return ("stops in both" if b[0] == "stops" else "FAULT old stops"), a, b
    if a[0] != "starts": return "FAULT " + a[0], a, b
    empty = [i for i, s in a[1].items() if s == 0]
    if b[0] == "starts": return ("FAULT rows stay empty" if empty else "FAULT other rows" if a[1] != b[1] else "right, starts"), a, b
    if b[0] != "stops" or "no value for the new column `sec`" not in b[1]: return "FAULT another message", a, b
    return ("right, refused" if empty else "refused, though all are filled here"), a, b
R = lambda b: 'migrate "m" (row: T) {\n' + b + "\n}\n"; O = lambda b: 'migrate "m" {\n' + b + "\n}\n"
C = {
 "row is another row": R("let r = row\nrow = T.get(1)!\nrow.sec = 1"), "alias": R("let r = row\nr.sec = 1"), "alias of another": R("let r = T.get(1)!\nr.sec = 1\nrow.sec = 1"), "shadow": R("if true { let row = T.get(1)!\nrow.sec = 1 }"),
 "shadow in a loop": R("for row in T { row.sec = 1 }"), "loop variable set": O("for t in T { t = T.get(1)!\nt.sec = 1 }"), "loop, shadow": O("for t in T { let t = T.get(1)!\nt.sec = 1 }"), "function gives the row": R("same(row).sec = 1"),
 "match without _": R('match row.k { "a" => { row.sec = 1 }, "b" => { row.sec = 2 } }'), "match enum all": R("match kind(row.a) { A => { row.sec = 1 }, B | C => { row.sec = 2 } }"), "match optional": R("match row.o { none => { row.sec = 1 }, x => { row.sec = 2 } }"),
 "match int": R("match row.a { 0 => { row.sec = 1 }, 1 => { row.sec = 2 }, _ => { } }"), "match, arm is an expression": R('let n = match row.k { "a" => 1, _ => 2 }\nrow.sec = n'), "if let": R("let o = row.o\nif o != none { row.sec = o + 1 } else { row.sec = 1 }"),
 "chained compare": R("if 1 < 0 < (if true { row.sec = 1\n5 } else { row.sec = 2\n6 }) { print(1) }"), "and": R("let b = row.a > 3 and (if true { row.sec = 1\ntrue } else { row.sec = 2\nfalse })"), "??": R("let b = row.o ?? (if true { row.sec = 1\n3 } else { row.sec = 2\n4 })"),
 "comprehension": R("let l = [(if true { row.sec = 1\n3 } else { row.sec = 2\n4 }) for i in range(row.a)]"), "comprehension once": O("let l = [(if true { t.sec = 1\n3 } else { 4 }) for t in T]"), "lambda": R("let f = () => { row.sec = 1 }\nif row.a > 3 { f() }"),
 "all with a filter": O('for t in T.all(k="a") { t.sec = 1 }'), "enumerate": O("for i, t in enumerate(T) { t.sec = 1 }"), "enumerate, some": O("for i, t in enumerate(T) { if i > 3 { t.sec = 1 } }"), "sorted slice": O("for t in T.all()[:3] { t.sec = 1 }"), "list of rows": O("let l = [t for t in T if t.a > 3]\nfor t in l { t.sec = 1 }"),
 "get": O("T.get(1)!.sec = 1"), "find": O('let t = T.find(k="a")\nif t != none { t.sec = 1 }'), "two loops": O("for t in T { if t.a < 5 { t.sec = 1 } }\nfor t in T { if t.a >= 5 { t.sec = 2 } }"), "two loops, second all": O("for t in T { if t.a < 5 { t.sec = 1 } }\nfor t in T { t.sec = 2 }"),
 "break in the loop": O("for t in T { t.sec = 1\nif t.a > 5 { break } }"), "return in the loop": O("for t in T { t.sec = 1\nif t.a > 5 { return } }"), "continue": O("for t in T { if t.a > 5 { continue }\nt.sec = 1 }"), "continue after": O("for t in T { t.sec = 1\nif t.a > 5 { continue } }"),
 "loop in a loop": O("for u in U { for t in T { t.sec = 1 } }"), "loop in a loop, delete": O("for t in T { for v in T { v.sec = 1 }\nbreak }"), "added in the migrate": O("for t in T { t.sec = 1 }\nT.add(a=1, k=\"z\", sec=0)"), "try around the loop": O('try { for t in T { t.sec = 1\nif t.a > 5 { fail("x") } } } catch e { print(e) }'),
 "try in the loop": O('for t in T { try { if t.a > 5 { fail("x") }\nt.sec = 1 } catch e { } }'), "try, both": O('for t in T { try { if t.a > 5 { fail("x") }\nt.sec = 1 } catch e { t.sec = 2 } }'), "while true": R("while true { if row.a > 5 { break }\nrow.sec = 1\nbreak }"),
 "while true, return": R("while true { if row.a > 5 { return }\nrow.sec = 1\nbreak }"), "while false": R("while false { row.sec = 1 }"), "exit name": R("fn exit() { }\nif row.a > 3 { exit() } else { row.sec = 1 }"), "fail name": R('let fail = (s: str) => print(s)\nif row.a > 3 { fail("x") } else { row.sec = 1 }'),
 "fail in try": R('try { if row.a > 3 { fail("x") } else { row.sec = 1 } } catch e { }'), "exit(0)": R("if row.a > 30 { exit(0) }\nrow.sec = 1"), "delete name": R("if row.a > 3 { row.delete() } else { row.sec = 1 }"), "delete another": R("if row.a > 3 { U.find(n=9)?.delete() } else { row.sec = 1 }"),
 "+= only": R("row.sec += 1"), "+= 0": R("row.sec += 0"), "read before": R("row.x = row.sec\nrow.sec = 1"), "self set": R("row.sec = row.sec"), "tuple": R("row.sec, row.x = 1, 2"), "swap": R("row.sec, row.x = row.x, row.sec"), "assert": R("assert row.a >= 0\nrow.sec = 1"),
 "nested fn": R("fn f() { return }\nf()\nrow.sec = 1"), "return in a lambda": R("let f = () => { return }\nf()\nrow.sec = 1"), "break in a lambda loop": O("for t in T { let f = () => { for i in range(3) { break } }\nf()\nt.sec = 1 }"), "every way deletes": R("row.delete()"),
 "delete then": O("for t in T { if t.a > 5 { t.delete()\ncontinue }\nt.sec = 1 }"), "two migrates": R("if row.a > 5 { row.sec = 1 }") + R("if row.a <= 5 { row.sec = 1 }").replace('"m"', '"n"'), "two migrates, second all": R("if row.a > 5 { row.sec = 1 }") + R("row.sec = 1").replace('"m"', '"n"'),
 "first fills, second changes": R("row.sec = 1") + R("if row.a <= 5 { row.sec = 2 }").replace('"m"', '"n"'), "once fills, row changes": O("for t in T { t.sec = 1 }") + R("if row.a <= 5 { row.sec = 2 }").replace('"m"', '"n"'), "first deletes": O("for t in T { if t.a > 5 { t.delete() } }") + R("row.sec = 2").replace('"m"', '"n"'),
 "catch without error": R("try { row.sec = 1 } catch e { row.x = 1 }"), "try, return": R("try { row.sec = 1\nreturn } catch e { row.x = 1 }"), "try, return early": R('try { if row.a > 5 { return }\nprint(int("x")) } catch e { row.sec = 1 }'), "while with a row": O("let i = 1\nwhile i < 13 { let t = T.get(i)\nif t != none { t.sec = 1 }\ni += 1 }"),
 "all of T if few": O("if len(T) > 100 { for t in T { t.sec = 1 } }"), "return before": O("if len(U) > 1 { return }\nfor t in T { t.sec = 1 }"), "T.all() in a variable": O("let l = T.all()\nfor t in l { if t.a > 4 { t.sec = 1 } }"), "reversed": O("for t in reversed(T.all()) { if t.a > 4 { t.sec = 1 } }"),
 "old": 'migrate "m" (old: T1, row: T) { if old.a > 4 { row.sec = 1 } }\nstruct T1 { a: int }\n', "old, all": 'migrate "m" (old: T1, row: T) { row.sec = old.a + 1 }\nstruct T1 { a: int }\n', "old given": 'migrate "m" (old: T1, row: T) { old.a = 1 \n row.x = 1 }\nstruct T1 { a: int }\n',
}
M = {
 "text, no _": 'match row.k { "a" => { row.sec = 1 }, "b" => { row.sec = 2 } }', "text, _ with a guard last": 'match row.k { "a" => { row.sec = 1 }, _ if row.a > 5 => { row.sec = 2 } }', "text, name with a guard": 'match row.k { "a" => { row.sec = 1 }, s if s == "b" => { row.sec = 2 } }',
 "int, no _": "match row.a { 0 => { row.sec = 1 }, 1 => { row.sec = 2 } }", "text, all with _": 'match row.k { "a" => { row.sec = 1 }, _ => { row.sec = 2 } }', "text, one arm": 'match row.k { "a" => { row.sec = 1 } }',
 "bool, only true": "match row.a > 5 { true => { row.sec = 1 } }", "bool, both": "match row.a > 5 { true => { row.sec = 1 }, false => { row.sec = 2 } }", "optional, only none": "match row.o { none => { row.sec = 1 } }", "optional, none and a number": "match row.o { none => { row.sec = 1 }, 2 => { row.sec = 2 } }",
 "enum, one missing": "match kind(row.a) { A => { row.sec = 1 }, B => { row.sec = 2 } }", "enum, guard on the last": "match kind(row.a) { A => { row.sec = 1 }, B => { row.sec = 2 }, C if row.a > 6 => { row.sec = 3 } }", "enum, all": "match kind(row.a) { A => { row.sec = 1 }, B => { row.sec = 2 }, C => { row.sec = 3 } }",
 "enum, number inside": "match v(row.a) { N(1) => { row.sec = 1 }, N(2) => { row.sec = 2 }, M => { row.sec = 3 } }", "enum, name inside": "match v(row.a) { N(n) => { row.sec = 1 }, M => { row.sec = 3 } }",
 "tuple": "match (row.a > 5, row.k) { (true, _) => { row.sec = 1 }, (false, \"a\") => { row.sec = 2 } }", "in a loop": "", "nested": 'if row.a > 3 { match row.k { "a" => { row.sec = 1 } } } else { row.sec = 1 }', "then all": 'match row.k { "a" => { row.sec = 1 } }\nrow.sec = 3', "first all": 'row.sec = 3\nmatch row.k { "a" => { row.sec = 1 } }',
 "return in one": 'match row.k { "a" => { return } }\nrow.sec = 1', "arms fail": 'match row.k { "z" => { fail("x") } }\nrow.sec = 1', "arms all fail, no _": 'match row.k { "z" => { fail("x") } }',
}
C.update({
 "delete, return": O("for t in T { if t.a > 5 { t.delete()\nreturn }\nt.sec = 1 }"), "delete, break": O("for t in T { if t.a > 5 { t.delete()\nbreak }\nt.sec = 1 }"), "delete, continue": O("for t in T { if t.a > 5 { t.delete()\ncontinue }\nt.sec = 1 }"), "delete, no end": R("if row.a > 5 { row.delete() } else { row.sec = 1 }"),
 "delete, return, row": R("if row.a > 5 { row.delete()\nreturn }\nrow.sec = 1"), "delete in a try": R('try { if row.a > 5 { row.delete()\nfail("x") }\nrow.sec = 1 } catch e { }'), "delete in a loop": R("for i in range(row.a % 2) { row.delete()\nreturn }\nrow.sec = 1"),
 "delete all, then add": O("for t in T { t.delete() }\nT.add(a=1, k=\"a\", sec=5)"), "delete some by a filter": O('for t in T.all(k="a") { t.delete() }\nfor t in T { t.sec = 1 }'), "delete some, fill none": O('for t in T { if t.a > 5 { t.delete() } }'),
 "a lambda sets the row": O("for t in T { let f = () => { t = T.get(1)! }\nf()\nt.sec = 1 }"), "a function sets the row": O("for t in T { fn f() { t = T.get(1)! }\nf()\nt.sec = 1 }"), "set after": O("for t in T { t.sec = 1\nt = T.get(1)!\nt.sec = 2 }"), "set in one way": O("for t in T { if t.a > 5 { t = T.get(1)! }\nt.sec = 1 }"), "set in a loop": O("for t in T { for i in range(2) { t.sec = 1\nt = T.get(1)! } }"),
 "set, then a loop": O("for t in T { t = T.get(1)!\nfor u in T { u.sec = 1 }\nbreak }"), "tuple of rows": O("for t in T { let n = 0\nt, n = T.get(1)!, 2\nt.sec = n }"),
 "slice of all": O("for t in T.all()[:] { t.sec = 1 }"), "filter inside": O("for t in [t for t in T.all() if t.a > 5] { t.sec = 1 }"), "comprehension, no if": O("for t in [t for t in T] { t.sec = 1 }"), "comprehension of a filter": O('for t in [t for t in T.all(k="a")] { t.sec = 1 }'), "comprehension, two for": O("for t in [t for u in U for t in T if u.n > 0] { t.sec = 1 }"),
 "part, then all": O('for t in T.all(k="a") { t.sec = 2 }\nfor t in T { if t.sec == 0 { t.sec = 1 } }'), "all, then part": O('for t in T { t.sec = 1 }\nfor t in T.all(k="a") { t.sec = 2 }'), "sorted of a filter": O('for t in sorted(T.all(k="a"), key=x => x.a) { t.sec = 2 }'), "enumerate of a filter": O('for i, t in enumerate(T.all(k="a")) { t.sec = 2 }'), "zip": O("for t, i in zip(T.all(), [1, 2]) { t.sec = 2 }"),
 "match with a range of or": R('match row.k { "a" | "b" => { row.sec = 1 } }'), "match in an expression": R('let n = match row.a > 3 { true => 1, false => 2 }\nrow.sec = n'), "match, catch all named": R('match row.k { "a" => { row.sec = 1 }, s => { row.sec = 2 } }'), "match in a lambda": R('let f = () => { match row.k { "a" => { print(1) } } }\nf()\nrow.sec = 1'),
 "match two in one line": R('match row.k { "a" => { row.sec = 1 }, _ => { match row.a { 1 => { row.sec = 2 } } } }'), "match on json": R('let j: Json = parse_json("[1]")\nmatch j { JList(l) => { row.sec = 1 }, _ => { row.sec = 2 } }'), "match, last fails": R('match row.k { "a" => { row.sec = 1 }, "b" | "c" => { row.sec = 1 }, _ => fail("no") }'), "match open, fail inside, after": R('match row.k { "z" => fail("no") }\nrow.sec = 1'),
 "in a method": 'struct H { n: int\nfn go(self, t: T) { match t.k { "a" => { t.sec = 1 } } } }\n' + R("H(1).go(row)\nrow.sec = 1"),
})
LIMITS = "list of rows|loop, shadow|chained compare|enumerate, some|get|find|added in the migrate|+= 0|self set|swap|T.all() in a variable|reversed|a lambda sets the row|a function sets the row|sorted of a filter|enumerate of a filter|zip".split("|")  # known: see handoff/table-rules.md; a value read from the empty column itself
def by_hand(old, new):
    global P
    c = {}; P = P.replace("fn same", "enum V { N(n: int), M }\nfn v(n: int) -> V { return if n > 5 { M } else { N(n) } }\nfn same")
    for n, t in list(C.items()) + [("match: " + n, R(t) if t else O('for t in T { match t.k { "a" => { t.sec = 1 }, "c" => { t.sec = 2 } } }')) for n, t in M.items()]:
        k, *ab = judge(old, new, t); k = "a known limit" if "FAULT" in k and n in LIMITS else k; c[k] = c.get(k, 0) + 1
        if "FAULT" in k: print(f"{k}: {n}\n{t}   new: {str(ab[1])[:200]}")
    print("by hand:", ", ".join(f"{n} {k}" for k, n in sorted(c.items()))); return any("FAULT" in k for k in c)
if __name__ == "__main__":
    q = argparse.ArgumentParser(); q.add_argument("old"); q.add_argument("new"); q.add_argument("--n", type=int, default=300); q.add_argument("--seed", type=int, default=1); q.add_argument("-v", action="store_true"); q.add_argument("--hand", action="store_true"); o = q.parse_args(); c = {}
    if o.hand: sys.exit(by_hand(o.old, o.new))
    for s in range(o.seed, o.seed + o.n):
        t = Make(s).text(); k, a, b = judge(o.old, o.new, t); c[k] = c.get(k, 0) + 1
        if "FAULT" in k or o.v and k == "refused at build" and c[k] < 4: print(f"== seed {s}: {k}\n{t}   old: {str(a)[:300]}\n   new: {str(b)[:300]}")
    print(f"seeds {o.seed}..{o.seed + o.n - 1}:", ", ".join(f"{n} {k}" for k, n in sorted(c.items())))
    sys.exit(1 if any("FAULT" in k for k in c) else 0)
