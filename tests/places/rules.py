#!/usr/bin/env python3
"""Random types with field rules, nested in lists, maps, sets, optionals, structs and enums, and random JSON for them, right and wrong. Which is which
is worked out here, from SPEC.md ("Field rules"): a rule is checked wherever a value of the type is read from a request or from JSON.

usage: rules.py PACKAGE [--n 100] [--seed 1] [--release] [--tuples] [--ways returned,struct,arg,let,body,field,partial,form] [--work DIR] [--show SEED] [-v]
SILENT    a value that breaks a rule is taken       STRICT   a right value is refused       OTHER   what comes out is not what went in
BUILD     the compiler refuses the program          EXIT     the program ends or the service does not answer
Not a fault here, but counted: `fn f(t: str) -> S? { return parse_json(t) }` refuses the JSON value null, with a message.
Exit status 1 if there is one of them. With 0.2.7 many are SILENT: sets, parts of enums, what parse_json returns."""
import argparse, collections, datetime, json, os, random, re, socket, subprocess, sys, tempfile, time, urllib.error, urllib.parse, urllib.request

NAMES = ["admin", "member", "x y", "é"]
class T:
    """k: the kind; z: how it is written; ok(v): whether a JSON value of the right shape keeps all rules; bad: whether it can be broken at all"""
    def __init__(self, k, z, **a): self.k, self.z = k, z; self.__dict__.update(a)

def date_ok(s):
    if not re.fullmatch(r"\d{4}-\d\d-\d\d", s): return False
    try: datetime.date(int(s[:4]), int(s[5:7]), int(s[8:])); return True
    except ValueError: return False
def time_ok(s):
    m = re.fullmatch(r"(\d{4}-\d\d-\d\d)T(\d\d):(\d\d)(?::(\d\d))?Z?", s)
    return bool(m) and date_ok(m[1]) and int(m[2]) < 24 and int(m[3]) < 60 and int(m[4] or 0) < 60

class Make:
    def __init__(self, seed, tuples): self.r = random.Random(seed); self.defs = []; self.n = 0; self.tuples = tuples
    def name(self, p): self.n += 1; return f"{p}{self.n}"
    def leaf(self, key=False):
        r = self.r; k = r.randrange(9 if key else 11)
        a = r.choice([None, 0, 1, 2]); b = r.choice([None, 2, 3, 5]) if a is not None else r.choice([2, 3, 5]); span = f"{'' if a is None else a}..{'' if b is None else b}"
        inside = lambda n: (a is None or n >= a) and (b is None or n <= b)
        if k == 0: return T("str", "str", ok=lambda v: True, rule=False)
        if k == 1: return T("int", "int", ok=lambda v: True, rule=False)
        if k == 2: return T("str", f"str({span})", ok=lambda v: inside(len(v)), rule=True)
        if k == 3: x = r.choice(["[a-z]+", "[a-z0-9]*", "[0-9]+-?[a-z]", "(ab|c)+"]); return T("str", f'str({span}, "{x}")', ok=lambda v: inside(len(v)) and re.fullmatch(x, v) is not None, rule=True)
        if k in (4, 5): n = r.sample(NAMES, r.choice([1, 2, 3])); return T("str", "str(" + " | ".join(f'"{x}"' for x in n) + ")", ok=lambda v: v in n, rule=True)
        if k == 6: return T("str", "str(date)", ok=date_ok, rule=True)
        if k == 7: return T("str", "str(datetime)", ok=time_ok, rule=True)
        if k == 8: a, b = a if a is None else a - 1, b; span = f"{'' if a is None else a}..{'' if b is None else b}"; return T("int", f"int({span})", ok=lambda v: (a is None or v >= a) and (b is None or v <= b), rule=True)
        if k == 9: return T("float", "float(0.0..1.0)", ok=lambda v: 0 <= v <= 1, rule=True)
        return T("bool", "bool", ok=lambda v: True, rule=False)
    def alias(self, t):
        if self.r.random() < .4 and t.k not in ("struct", "enum", "opt"): n = self.name("N"); self.defs.append(f"type {n} = {t.z}"); return T(**{**t.__dict__, "z": n})
        return t
    def type(self, d=0, opt=True):
        r = self.r; k = r.randrange(12) if d < 3 else 0
        if k < 3: return self.alias(self.leaf())
        if k == 3 and opt: e = self.type(d + 1, False); return T("opt", e.z + "?", e=e)
        if k in (4, 5):
            e = self.type(d + 1); a, b = r.choice([(None, None), (None, None), (1, 2), (None, 1), (0, 3)])
            return self.alias(T("list", f"[{e.z}]" + ("" if b is None else f"({'' if a is None else a}..{b})"), e=e, a=a, b=b))
        if k in (6, 7): e = self.alias(self.leaf(True)); return self.alias(T("set", "{" + e.z + "}", e=e))
        if k == 8: key = self.alias(self.leaf(True)); e = self.type(d + 1); return self.alias(T("map", "{" + key.z + ": " + e.z + "}", key=key, e=e))
        if k == 9:
            f = [(f"f{i}", self.type(d + 1)) for i in range(r.randrange(1, 4))]; n = self.name("S"); self.defs.append(f"struct {n} {{ " + ", ".join(f"{a}: {t.z}" for a, t in f) + " }"); return T("struct", n, f=f)
        if k == 10 and self.tuples: p = [self.type(d + 1) for _ in range(2)]; return T("tuple", "(" + ", ".join(t.z for t in p) + ")", p=p)
        n = self.name("E"); v = [(f"V{n[1:]}x{i}", [(f"p{j}", self.type(d + 1)) for j in range(r.randrange(0, 3))]) for i in range(r.randrange(2, 4))]
        self.defs.append(f"enum {n} {{ " + ", ".join(a + (("(" + ", ".join(f"{b}: {t.z}" for b, t in p) + ")") if p else "") for a, p in v) + " }"); return T("enum", n, v=v)
    # values: of the right shape, but a rule may be broken
    def text(self, t, wrong):
        r = self.r; c = ["", "a", "ab", "abc", "abcab", "abcdef", "admin", "member", "x y", "é", "éé", "ééé", "A", "1a", "12-b", "7", "adminx", " admin", "2026-05-01", "2026-02-29", "2024-02-29", "2026-13-01", "2026-5-1", "2026-05-01T12:30", "2026-05-01T12:30:59Z",
             "2026-05-01T24:00", "2026-05-01T12:30:60", "2026-05-01 12:30", "c", "cab", "ab\n"]
        c = [x for x in c if t.ok(x) != wrong]; return r.choice(c) if c else r.choice(["", "ab"])
    def value(self, t, p):
        r = self.r; w = r.random() < p
        if t.k == "str": return self.text(t, w)
        if t.k == "int": c = [x for x in (-2, -1, 0, 1, 2, 3, 4, 5, 6, 99) if t.ok(x) != w]; return r.choice(c or [1])
        if t.k == "float": return r.choice([-0.1, 1.5, 2.0]) if w else r.choice([0.0, 0.25, 1.0])
        if t.k == "bool": return r.random() < .5
        if t.k == "opt": return None if r.random() < .3 else self.value(t.e, p)
        if t.k == "list": n = (t.b + 1 if w else r.randint(t.a or 0, t.b)) if t.b is not None else r.randrange(0, 4); return [self.value(t.e, p) for _ in range(n)]
        if t.k == "set": return [self.value(t.e, p) for _ in range(r.randrange(0, 4))]
        if t.k == "map": return {(str(k) if isinstance(k, int) else k): self.value(t.e, p) for k in [self.value(t.key, p) for _ in range(r.randrange(0, 3))]}
        if t.k == "struct": return {n: self.value(u, p) for n, u in t.f}
        if t.k == "tuple": return [self.value(u, p) for u in t.p]
        n, parts = r.choice(t.v); return {n: {a: self.value(u, p) for a, u in parts}} if parts else n
def ok(t, v):
    if t.k in ("str", "int", "float", "bool"): return t.ok(v)
    if t.k == "opt": return v is None or ok(t.e, v)
    if t.k == "list": return (t.a is None or len(v) >= t.a) and (t.b is None or len(v) <= t.b) and all(ok(t.e, x) for x in v)
    if t.k == "set": return all(ok(t.e, x) for x in v)
    if t.k == "map": return all(ok(t.key, int(k) if t.key.k == "int" else k) and ok(t.e, x) for k, x in v.items())
    if t.k == "struct": return all(ok(u, v.get(n)) for n, u in t.f)
    if t.k == "tuple": return all(ok(u, x) for u, x in zip(t.p, v))
    return True if isinstance(v, str) else all(ok(u, v[n].get(a)) for n, parts in t.v if n in v for a, u in parts)
def ok_before(t, v, inside=False):
    """The same as 0.2.7 saw it: a rule in a set, in a tuple and in a part of an enum did not count, but one of a field of a struct in there did."""
    if t.k in ("str", "int", "float", "bool"): return inside or t.ok(v)
    if t.k == "opt": return v is None or ok_before(t.e, v, inside)
    if t.k == "list": return (inside or ((t.a is None or len(v) >= t.a) and (t.b is None or len(v) <= t.b))) and all(ok_before(t.e, x, inside) for x in v)
    if t.k == "set": return True
    if t.k == "map": return all((inside or ok(t.key, int(k) if t.key.k == "int" else k)) and ok_before(t.e, x, inside) for k, x in v.items())
    if t.k == "struct": return all(ok_before(u, v.get(n)) for n, u in t.f)
    if t.k == "tuple": return all(ok_before(u, x, True) for u, x in zip(t.p, v))
    return True if isinstance(v, str) else all(ok_before(u, v[n].get(a), True) for n, parts in t.v if n in v for a, u in parts)
def lit(t, v):
    """The value as it is written in Zepto: made by the program itself, so checked only where it goes into a table."""
    if v is None: return "none"
    if t.k == "str": return json.dumps(v, ensure_ascii=False)
    if t.k in ("int", "float"): return str(v)
    if t.k == "bool": return str(v).lower()
    if t.k == "opt": return lit(t.e, v)
    if t.k == "list": return "[" + ", ".join(lit(t.e, x) for x in v) + "]"
    if t.k == "set": return "{" + ", ".join(lit(t.e, x) for x in dict.fromkeys(v)) + "}"
    if t.k == "map": return "{" + ", ".join((k if t.key.k == "int" else lit(t.key, k)) + ": " + lit(t.e, x) for k, x in v.items()) + "}"
    if t.k == "struct": return t.z + "(" + ", ".join(lit(u, v[n]) for n, u in t.f) + ")"
    if t.k == "tuple": return "(" + ", ".join(lit(u, x) for u, x in zip(t.p, v)) + ")"
    if isinstance(v, str): return v
    return next(n + "(" + ", ".join(lit(u, v[n][a]) for a, u in parts) + ")" for n, parts in t.v if n in v)
def plain(t, v):
    """The value as it must come out again."""
    if v is None or t.k in ("str", "int", "float", "bool"): return v
    if t.k == "opt": return plain(t.e, v)
    if t.k == "list": return [plain(t.e, x) for x in v]
    if t.k == "set": return list(dict.fromkeys(v))
    if t.k == "map": return {k: plain(t.e, x) for k, x in v.items()}
    if t.k == "struct": return {n: plain(u, v[n]) for n, u in t.f}
    if t.k == "tuple": return [plain(u, x) for u, x in zip(t.p, v)]
    return v if isinstance(v, str) else {n: {a: plain(u, v[n][a]) for a, u in parts} for n, parts in t.v if n in v}
def slim(v):  # null and a missing field are the same
    return {k: slim(x) for k, x in v.items() if x is not None} if isinstance(v, dict) else [slim(x) for x in v] if isinstance(v, list) else v

CLI, WEB = ["returned", "struct", "arg", "let", "opt", "list", "direct", "assign", "append", "either", "value", "map", "store", "inferred"], ["body", "field", "partial", "query"]
def program(seed, ways, tuples):
    m = Make(seed, tuples); types = [m.type() for _ in range(3)]; z = []; web = any(w in WEB for w in ways)
    for i, t in enumerate(types):
        w = t.z; z += [f"struct B{i} {{ f: {w} }}", f"struct W{i} {{ a: int = 0, b: B{i}? }}"]
        o = "" if t.k == "opt" else "?"
        z += [f"fn returned{i}(t: str) -> {w} {{ return parse_json(t) }}", f"fn struct{i}(t: str) -> {w} {{ let b: B{i} = parse_json(t); return b.f }}", f"fn take{i}(v: {w}) -> {w} {{ return v }}", f"fn arg{i}(t: str) -> {w} {{ return take{i}(parse_json(t)) }}",
              f"fn let{i}(t: str) -> {w} {{ let b: W{i} = parse_json(t); return b.b!.f }}", f"fn list{i}(t: str) -> [{w}] {{ return parse_json(t) }}"]
        if any(w in ways for w in CLI[6:-1]):
            one = next((lit(t, v) for v in (m.value(t, 0) for _ in range(30)) if ok(t, v)), None)
            z += [f"fn direct{i}(t: str) -> {w} {{ let v: {w} = parse_json(t); return v }}", f"fn append{i}(t: str) -> {w} {{ let l: [{w}] = []; l.append(parse_json(t)); return l[0] }}",
                  f"fn value{i}(t: str) -> {w} {{ let p: fn(str) -> {w} = (t: str) => parse_json(t); return p(t) }}", f'fn map{i}(t: str) -> {w} {{ let d: {{str: {w}}} = parse_json(t); return d["f"] }}']
            z += [f"fn assign{i}(t: str) -> {w} {{ let v: {w} = {one}; v = parse_json(t); return v }}", f"fn either{i}(t: str) -> {w} {{ return if len(t) > 0 {{ parse_json(t) }} else {{ take{i}({one}) }} }}",
                  f"fn store{i}(t: str) -> {w} {{ let b = B{i}({one}); b.f = parse_json(t); return b.f }}"] if one is not None else [f"fn assign{i}(t: str) -> {w} {{ return parse_json(t) }}", f"fn either{i}(t: str) -> {w} {{ return parse_json(t) }}", f"fn store{i}(t: str) -> {w} {{ return parse_json(t) }}"]
        if "inferred" in ways and t.k in ("int", "str", "float") and t.rule:  # the type comes from an operator or a built-in: the rule of its operand is not declared here
            a = {"int": ["a + b", "a * b", "-a", "a - 1", "min(a, b)", "max(a, 9)", "abs(a)", "sum([a, b])", "a // 2", "a % 7", "[a, b][0] + 1", "divmod(a, 7)[0]", "a ^ b", "[x * 2 for x in [a, b]][0]"],
                 "str": ['a + b', 'a.upper()', 'f"{a}{b}"', 'a.replace("a", "b")', 'a[:1]', 'a + "x"', '", ".join([a, b])', "a * 2", "str(a)"], "float": ["a + b", "a * 2.0", "-a", "min(a, b)", "abs(a)", "a / 2.0"]}[t.k]
            e, how = m.r.choice(a), m.r.randrange(5)
            z += [f"fn inferred{i}(t: str) -> {t.k} {{ return from{i}({lit(t, m.value(t, 0))}, {lit(t, m.value(t, 0))}, t) }}", f"fn from{i}(a: {w}, b: {w}, t: str) -> {t.k} {{ " +
                  [f'let r = if t == "" {{ {e} }} else {{ parse_json(t) }}; return r', f"let l = [{e}]; l.append(parse_json(t)); return l[1]", f"let r = {e}; r = parse_json(t); return r", f'let r = match t {{ "" => {e}, _ => parse_json(t) }}; return r',
                   f'let d = {{"k": {e}}}; d["m"] = parse_json(t); return d["m"]'][how] + " }"]
        if o: z.append(f"fn opt{i}(t: str) -> {w}? {{ return parse_json(t) }}")
        if web:
            z += [f'route POST "/body{i}" (body: B{i}) -> {w} {{ return body.f }}', f'route POST "/field{i}" (f: {w} = body) -> {w} {{ return f }}', f'route POST "/partial{i}" (body: partial B{i}) -> str {{ return if body.has("f") {{ to_json(body.f) }} else {{ "nothing" }} }}']
            if t.k in ("str", "int", "float") and t.rule: z.append(f'route GET "/query{i}" (f: {w}) -> {w} {{ return f }}')
    calls = [(f"{w}{i}", w, i) for i in range(3) for w in ways if w in CLI and not (w == "opt" and types[i].k == "opt") and not (w == "inferred" and not (types[i].k in ("int", "str", "float") and types[i].rule))]
    main = "fn main() {\n    let port = int(env(\"PORT\") ?? \"0\")\n    if port > 0 { serve(port=port, data=env(\"DATA\")!); return }\n" if web else "fn main() {\n"
    main += "    for line in read_lines() {\n        let name, t = line.split(\"\\t\")\n        try {\n"
    main += "".join(f"            {'if' if k == 0 else '} elif'} name == \"{c}\" {{ print(\"yes \" + to_json({c}(t)))\n" for k, (c, w, i) in enumerate(calls)) + ("            }\n" if calls else "") + "        } catch e { print(\"no \" + e.replace(\"\\n\", \" \")) }\n    }\n}\n"
    docs = []
    for i, t in enumerate(types):
        for k in range(14):
            v = m.value(t, [0, 0, .08, .2, .4][k % 5]); good = ok(t, v)
            for w in ways:
                if w in CLI and any(c[1] == w and c[2] == i for c in calls): docs.append((w, i, {"struct": {"f": v}, "let": {"b": {"f": v}}, "list": [v], "map": {"f": v}}.get(w, v), good or w == "inferred", plain(t, v)))
                if w in ("body", "partial"): docs.append((w, i, {"f": v}, good, plain(t, v)))
                if w == "field": docs.append((w, i, {"f": v}, good, plain(t, v)))
                if w == "query" and t.k in ("str", "int", "float") and t.rule: docs.append((w, i, v, good, v))
    return "\n".join(m.defs + z) + "\n" + main, docs, types

CODE = """struct Opts { dark: bool = false, size: int(1..5) = 3 }
fn opts() -> Opts { return parse_json("{\\"dark\\": true}") }
fn tried() -> int {
    try { let o: Opts = parse_json("{\\"size\\": 9}"); return o.size } catch e { return 7 }
}
fn changed() -> int {
    for r in Row0.all() { try { r.name = "much too long" } catch e { return 7 } }
    return 7
}
"""
def stored(seed, tuples, newer=False):
    """A service with a table for each type. What an older version let in and stored must load, be shown, found and changed as before."""
    m = Make(seed, tuples); types = [m.type() for _ in range(3)]; z = list(m.defs); mine = []; r = random.Random(seed); more = r.random() < .5
    if newer and more:  # a field that the stored rows do not have
        z = [d[:-2] + ", " + r.choice(["o: Opts = opts()", "o: int = tried()", "o: int = 7"]) + " }" if d.startswith("struct ") and r.random() < .5 else d for d in z] + [CODE]
    for i, t in enumerate(types):
        z += [f"table Row{i} {{ f: {t.z}, n: int = 0, name: str(1..5) = \"abc\"" + (r.choice(["", ", o: Opts = opts()", ", o: int = tried()"]) if newer and more else "") + " }", *([f"struct Late{i} {{ a: int = changed(), f: {t.z} }}", f'route POST "/late{i}" (b: Late{i} = body) -> int {{ return b.a }}'] if newer and more else []), f'route POST "/add{i}" (f: {t.z} = body) -> int {{ return Row{i}.add(f=f).id }}', f'route GET "/all{i}" () -> [Row{i}] {{ return Row{i}.all() }}', f'route POST "/up{i}" () {{ for r in Row{i}.all() {{ r.n = r.n + 1 }} }}',
              f'route POST "/copy{i}/{{id}}" (id: int) {{ let r = Row{i}.get(id)!; Row{i}.add(f=r.f, n=5) }}', f'route POST "/drop{i}/{{id}}" (id: int) {{ Row{i}.get(id)!.delete() }}']
        for k in range(6):
            v = m.value(t, [0, .3, .5][k % 3]); mine.append((i, k, v))
            z += [f'route POST "/make{i}x{k}" () {{ Row{i}.add(f={lit(t, v)}) }}', f'route POST "/set{i}x{k}/{{id}}" (id: int) {{ Row{i}.get(id)!.f = {lit(t, v)} }}']
    docs = [(i, v, ok(t, v), plain(t, v)) for i, t in enumerate(types) for v in (m.value(t, [0, .3, .5][k % 3]) for k in range(9))]
    return "\n".join(z) + '\nfn main() { serve(port=int(env("PORT")!), data=env("DATA")!) }\n', docs, types, mine, more
def ask(port, path, body=None):
    q = urllib.request.Request(f"http://127.0.0.1:{port}{path}", None if body is None else json.dumps(body).encode(), {"Content-Type": "application/json"}, method="GET" if body is None else "POST")
    try:
        with urllib.request.urlopen(q, timeout=10) as x: return x.status, x.read().decode()
    except urllib.error.HTTPError as e: return e.code, e.read().decode()
    except OSError as e: return 0, str(e)
def free():
    with socket.socket() as x: x.bind(("127.0.0.1", 0)); return x.getsockname()[1]
class Service:
    def __init__(self, exe, port, data):
        self.port = port; self.p = subprocess.Popen([exe], env=dict(os.environ, PORT=str(port), DATA=data), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        for _ in range(300):
            if self.p.poll() is not None: break
            try: socket.create_connection(("127.0.0.1", port), 1).close(); break
            except OSError: time.sleep(.02)
    def end(self): self.p.kill(); return self.p.communicate()[1].decode()[-400:]
def old_part(text):
    """What is shown without the field `o`, which only the new program has."""
    def cut(v): return {k: cut(x) for k, x in v.items() if k != "o"} if isinstance(v, dict) else [cut(x) for x in v] if isinstance(v, list) else v
    try: return cut(json.loads(text))
    except ValueError: return text
def old_rows(o, seed, work, tell, count):
    exe = {}
    for name, pk in (("old", o.stored), ("new", o.package)):
        z, docs, types, mine, more = stored(seed, o.tuples, name == "new"); src = f"{work}/s{seed}-{name}.zepto"
        with open(src, "w") as f: f.write(z)
        exe[name] = f"{work}/s{seed}-{name}"; b = subprocess.run([os.path.abspath(pk) + "/bin/zepto", "build"] + ["--release"] * o.release + [src, "-o", exe[name]], capture_output=True, text=True)
        if b.returncode:
            if name == "old": count["not for tables"] += 1; return
            tell("BUILD", seed, (b.stdout + b.stderr).strip()[-400:]); return
    data = tempfile.mkdtemp(prefix=f"d{seed}-", dir=work); port = free(); s = Service(exe["old"], port, data); wrong = 0; new = ok_before if o.before else ok; show = lambda: [ask(port, f"/all{i}") for i in range(3)]
    for i, v, good, want in docs:
        code, text = ask(port, f"/add{i}", {"f": v}); wrong += code == 200 and not good
        if v is not None and (code == 200) != ok_before(types[i], v): tell("MODEL", seed, f"{types[i].z}: {json.dumps(v, ensure_ascii=False)} -> {code} {text[:160]}")
    before = show(); end = s.end(); count["rows that break a rule, stored by the old version"] += wrong
    if any(c != 200 for c, t in before): tell("EXIT", seed, f"{before} {end}"); return
    def rows(): return [(i, r["id"], r.get("f")) for i, (c, t) in enumerate(before) for r in json.loads(t)]
    for step in ("load", "count up", "copy", "by the program", "drop the wrong ones", "all right", "load again"):
        port = free(); s = Service(exe["new"], port, data); now = show(); have = rows()
        loose = o.before or not all(ok(types[i], v) for i, k, v in have); change = ok_before if loose else ok
        if [(c, old_part(t)) for c, t in now] != [(c, old_part(t)) for c, t in before]: tell(f"LOST at {step}", seed, f"{[b for b, n in zip(before, now) if b != n][:1]} -> {[n for b, n in zip(before, now) if b != n][:1]} {s.end()}"); return
        def expect(what, path, i, v, rule, body={}):
            code, text = ask(port, path, body); count["changes and new rows"] += 1
            if (code in (200, 204)) != rule(types[i], v) or code not in (200, 204, 400, 409): tell(("SILENT " if code in (200, 204) else "STRICT ") + what, seed, f"{'with' if loose else 'without'} a wrong row, {types[i].z}: {json.dumps(v, ensure_ascii=False)} -> {code} {text[:160]}")
            return code
        if step == "count up":
            for i in range(3):
                c, t = ask(port, f"/up{i}", {})
                if c not in (200, 204): tell("STRICT another column", seed, f"{types[i].z} -> {c} {t[:160]}")
        if step == "copy":
            for i, k, v in have[::3]: expect("copy", f"/copy{i}/{k}", i, v, new)
        if step in ("by the program", "all right"):
            count["starts " + ("with" if loose else "without") + " a wrong row"] += 1
            for i, k, v in mine:
                if more and v is not None: expect("after a default", f"/late{i}", i, v, new, {"b": {"f": v}})
                expect("make", f"/make{i}x{k}", i, v, new); ids = [r for r in rows() if r[0] == i]
                if ids: expect("set", f"/set{i}x{k}/{ids[k % len(ids)][1]}", i, v, change)
        if step == "drop the wrong ones" and not o.before:
            for i, k, v in have:
                if not ok(types[i], v) and ask(port, f"/drop{i}/{k}", {})[0] not in (200, 204): tell("DROP", seed, str((i, k, v)))
        if step == "load again":
            for i, v, good, want in docs:
                if v is not None: expect("add", f"/add{i}", i, v, new, {"f": v})
        before = show()
        for i, (c, t) in enumerate(before):
            if c != 200: tell("EXIT", seed, f"/all{i} {c} {t[:200]} {s.end()}"); return
        s.end()
    count["services through"] += 1; [os.remove(x) for x in exe.values()]

def judge(good, out, want, w):
    """None if it is right. out: None refused, else the JSON text."""
    if out is None: return "STRICT" if good and want is not Ellipsis else None
    if not good: return "SILENT"
    try: got = json.loads(out)
    except ValueError: return "OTHER"
    return None if slim(got) == slim([want] if w == "list" else want) else "OTHER"

def main():
    a = argparse.ArgumentParser(); a.add_argument("package"); a.add_argument("--n", type=int, default=100); a.add_argument("--seed", type=int, default=1); a.add_argument("--release", action="store_true"); a.add_argument("--tuples", action="store_true")
    a.add_argument("--ways", default="returned,struct,arg,let,opt,list,body,field,partial,query"); a.add_argument("--work"); a.add_argument("--show", type=int); a.add_argument("-v", action="store_true")
    a.add_argument("--before", action="store_true", help="with --stored: PACKAGE is as 0.2.7, to check the model of this test")
    a.add_argument("--stored", metavar="OLDPACKAGE", help="a service of OLDPACKAGE stores right and wrong values, one of PACKAGE goes on with its folder")
    o = a.parse_args(); ways = o.ways.split(",")
    if o.show is not None: z, docs, types = program(o.show, ways, o.tuples); print(z); [print("#", w, i, "right" if g else "WRONG", json.dumps(v, ensure_ascii=False)) for w, i, v, g, p in docs]; return 0
    work = o.work or tempfile.mkdtemp(); os.makedirs(work, exist_ok=True); count = collections.Counter(); shown = collections.Counter()
    def tell(kind, seed, text):
        count[kind] += 1; shown[kind] += 1
        if shown[kind] <= (40 if o.v else 4): print(f"  {kind} seed {seed}: {text}"[:600], flush=True)
    for seed in range(o.seed, o.seed + o.n):
        if o.stored: old_rows(o, seed, work, tell, count); continue
        z, docs, types = program(seed, ways, o.tuples); src, exe = f"{work}/r{seed}.zepto", f"{work}/r{seed}"
        with open(src, "w") as f: f.write(z)
        b = subprocess.run([os.path.abspath(o.package) + "/bin/zepto", "build"] + ["--release"] * o.release + [src, "-o", exe], capture_output=True, text=True)
        if b.returncode: tell("BUILD", seed, (b.stdout + b.stderr).strip()[-500:]); continue
        cli = [d for d in docs if d[0] in CLI]; lines = "".join(f"{w}{i}\t{json.dumps(v, ensure_ascii=False)}\n" for w, i, v, g, p in cli)
        r = subprocess.run([exe], input=lines.encode(), capture_output=True, timeout=60); out = r.stdout.decode().split("\n")
        if r.returncode or len(out) != len(cli) + 1: tell("EXIT", seed, f"{r.returncode} {r.stderr.decode()[-300:]}"); continue
        bad = 0
        for (w, i, v, g, p), line in zip(cli, out):
            s = judge(g, line[4:] if line[:4] == "yes " else None, p, w); count["values"] += 1
            if s == "STRICT" and v is None: count["null refused as a whole value (0.2.7 too)"] += 1; continue
            if s: bad += 1; tell(f"{s} {w}", seed, f"{types[i].z}: {json.dumps(v, ensure_ascii=False)} -> {line[:160]}")
        rest = [d for d in docs if d[0] in WEB]
        if rest:
            port = free(); service = subprocess.Popen([exe], env=dict(os.environ, PORT=str(port), DATA=f"{work}/data{seed}"), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, cwd=work)
            try:
                for _ in range(200):
                    try: socket.create_connection(("127.0.0.1", port), 1).close(); break
                    except OSError: time.sleep(.02)
                for w, i, v, g, p in rest:
                    url = f"http://127.0.0.1:{port}/{w}{i}"; count["values"] += 1
                    q = urllib.request.Request(url + "?" + urllib.parse.urlencode({"f": v})) if w == "query" else urllib.request.Request(url, json.dumps(v).encode(), {"Content-Type": "application/json"}, method="POST")
                    try:
                        with urllib.request.urlopen(q, timeout=10) as x: code, text = x.status, x.read().decode()
                    except urllib.error.HTTPError as e: code, text = e.code, e.read().decode()
                    except OSError as e: tell("EXIT", seed, f"{w}{i} {e}"); break
                    if code == 200 and types[i].k == "str" and w != "partial": text = json.dumps(text)
                    if code == 204 or code == 200 and text == "" : text = "null"
                    s = f"STATUS {code}" if code not in (200, 204, 400) else judge(g, None if code == 400 else text, p, w)
                    if s: bad += 1; tell(f"{s} {w}", seed, f"{types[i].z}: {json.dumps(v, ensure_ascii=False)} -> {code} {text[:160]}")
            finally: service.kill(); service.wait()
        count["programs right" if not bad else "programs with a fault"] += 1; os.remove(exe)
        if not bad: os.remove(src)
    print(f"{os.path.basename(os.path.normpath(o.package))} seeds {o.seed}..{o.seed + o.n - 1}: " + ", ".join(f"{v} {k}" for k, v in sorted(count.items(), key=lambda x: -x[1])))
    return 1 if set(count) - {"values", "programs right", "null refused as a whole value (0.2.7 too)", "not for tables", "services right", "rows that break a rule, stored by the old version", "services through", "changes and new rows", "starts with a wrong row", "starts without a wrong row"} else 0
if __name__ == "__main__": sys.exit(main())
