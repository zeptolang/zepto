#!/usr/bin/env python3
"""Renames things in Zepto programs and expects the same output.

A program must not care what its own structs, enums, variants, functions, methods, fields, variables, parameters, tables and
routes are called. Each trial takes one program and gives many of its names other ones, twice:
    A  names that mean nothing (letters that occur nowhere else)
    B  names out of names.py, which mean something inside the compiler, its hidden code or the runtime; and names that meet when
       two of them are joined with "_", or that look like the symbols the compiler makes
A name and its partner have the same length, so what B prints, writes and answers must be what A does with the names put in.
Where the checker refuses a name, that is fine, and noted; a crash, an internal error or another result is a find, and is
reduced to as few new names as possible.

usage: rename.py PACKAGE WORKDIR [--seed N] [--minutes M] [--sets tests,own,models,services,visible] [--only WORD] [--part I/N]
                 [--names NAME,NAME] [--release] [--trials N] [--join 0.6] [--known FINDS.json,...] [--off ROLE:NAME,...]
       rename.py PACKAGE WORKDIR --show PROGRAM OLD=NEW [OLD=NEW...]     one trial by hand: writes both programs, prints both results
PACKAGE is an unpacked Zepto (bin/zepto, lib/zepto). Works on Linux (in the container) and on a Mac. The last line is RENAME OK or
RENAME DIFFERENCES; WORKDIR/finds.json holds every find with a program that shows it, WORKDIR/stats.json what was tried."""
import collections, glob, json, os, random, re, shutil, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT = os.path.dirname(os.path.dirname(HERE)); WT = os.path.dirname(ROOT)
import names
WORD = re.compile(rb"\\x[0-9a-fA-F]{2}|\\u\{[^}]*\}|\\.|[A-Za-z_][A-Za-z0-9_]*")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
MEMBERS = set("""split strip lstrip rstrip splitlines join replace find rfind count startswith endswith removeprefix removesuffix upper
 lower isdigit isalpha isalnum isspace isupper islower ljust rjust center zfill append extend insert pop remove index sort reverse
 copy clear get keys values items setdefault update add discard bytes id delete all has apply header bearer text url cookie headers
 query path method body status type data filename set_cookie str union title capitalize partition""".split())
CONTEXT = set("table route every migrate drop test assert unique cascade was partial type html f GET POST PUT PATCH DELETE HEAD date datetime self main _".split())
PLAIN = {"fn", "localfn", "struct", "enum", "variant", "table", "alias", "param", "rparam", "mparam", "lparam", "global", "local", "loop", "comp", "catch", "bind"}
TYPE = {"struct", "enum", "table", "alias"}
WIRE = {"field", "column", "payload", "rparam", "variant", "table"}
ODD = [b"internal error", b"internal compiler", b"not supported", b"native:", b"self:", b"panic", b"Traceback", b"LLVM", b"clang", b"undefined", b"redefinition", b"index out of", b"is not in the map"]


class Program:
    def __init__(self, name, kind, files, inputs=(), scenario=None):
        self.name, self.kind, self.files, self.inputs, self.scenario = name, kind, files, list(inputs), scenario
        self.roles = collections.defaultdict(set)   # own name -> the kinds of things that have it
        self.plain, self.types, self.member, self.named, self.words = set(), set(), set(), set(), set()
        self.owners = collections.defaultdict(set)  # struct or enum -> its methods, fields and variants
        self.slots = {}
        self.wire = kind != "run" or any(re.search(rb"\b(parse_json|to_json|table|route)\b", t) for t in files.values())

    def scan(self, zc, tmp):
        for rel, text in self.files.items():
            p = tmp + "/scan.zepto"; open(p, "wb").write(text)
            self.scan_ast(subprocess.run([zc, "ast", p], capture_output=True, timeout=60).stdout.decode())
            self.slots[rel] = self.scan_tokens(text, subprocess.run([zc, "tokens", p], capture_output=True, timeout=60).stdout.decode())
        own = set(self.roles)
        taken = MEMBERS | CONTEXT | set(names.hidden_plain())
        self.free = sorted(t for t in own if t not in taken and not t.startswith("__") and not (len(t) < 2 and self.wire and self.roles[t] & WIRE))

    def scan_ast(self, dump):
        stack = []  # (depth, first word, its name)
        for l in dump.split("\n"):
            if not l.strip(): continue
            depth = (len(l) - len(l.lstrip(" "))) // 2; w = l.split(); k = w[0]
            if k == "error": raise ValueError("not parsed: " + l)
            while stack and stack[-1][0] >= depth: stack.pop()
            up = stack[-1] if stack else (-1, "", "")
            name = ""
            if k == "struct": name = w[2]; self.role(name, "table" if w[3] == "table=1" else "struct")
            elif k == "enum": name = w[2]; self.role(name, "enum")
            elif k == "variant": name = w[2]; self.role(name, "variant"); self.owners[up[2]].add(name)
            elif k == "type": name = w[2]; self.role(name, "alias")
            elif k == "fn":
                name = w[2]
                if up[1] in ("struct", "enum"): self.role(name, "method"); self.owners[up[2]].add(name)
                else: self.role(name, "localfn" if up[1] == "local" else "fn")
            elif k == "param":
                name = w[2].strip('"')
                r = {"struct": "field", "variant": "payload", "fn": "param", "lambda": "lparam", "route": "rparam", "migrate": "mparam"}[up[1]]
                if up[1] == "struct" and up[3]: r = "column"
                self.role(name, r)
                if r in ("field", "column"): self.owners[up[2]].add(name)
                was = re.search(r'was="([^"]+)"', l)
                if was: self.words.add(was[1]); self.plain.add(was[1]); self.types.add(was[1])
            elif k == "letpat":
                name = w[2].strip('"')
                if name:
                    top = next((s for s in reversed(stack) if s[1] != "letpat"), None)
                    self.role(name, {"let": "global" if top[0] == 0 else "local", "for": "loop", "clause": "comp"}.get(top[1], "local"))
            elif k == "try":
                name = w[2].strip('"')
                if name: self.role(name, "catch")
            elif k == "pat":
                if w[2] == "bind": self.role(w[3].strip('"'), "bind")
                elif w[2] == "variant": self.plain.add(w[3].strip('"')); self.types.add(w[4].strip('"'))
            elif k == "name": self.plain.add(w[2])
            elif k == "tname": self.types.update(w[2].split(".")); 
            elif k == "field": self.member.add(w[2])
            elif k == "named": self.named.add(w[2])
            stack.append((depth, k, name, k == "struct" and "table=1" in l))

    def role(self, n, r):
        if n and n != "_": self.roles[n].add(r)

    def scan_tokens(self, text, dump):
        lines = [0]
        for m in re.finditer(b"\n", text): lines.append(m.end())
        at = lambda p: lines[int(p.split(":")[0]) - 1] + int(p.split(":")[1]) - 1
        code, strs, skip, found = {}, [], [], []
        for l in dump.split("\n"):
            w = l.split(None, 6)
            if not w or l.startswith("comment"): continue
            top = not l.startswith(" ")
            if w[0] == "error": raise ValueError(l)
            if w[0] == "ident": code[at(w[1])] = w[5].strip('"'); self.words.add(w[5].strip('"'))
            elif w[0] in ("str", "fstr"):
                a = at(w[1]); strs.append((a, a + int(w[4]) - int(w[3])))
            elif w[0] == "eof" and not top: skip.append(at(w[1]))  # what follows, up to the brace, is a format
        def in_skip(o): return any(a <= o and b"}" not in text[a:o] and b"{" not in text[a:o] for a in skip)
        for a, b in strs:
            for m in WORD.finditer(text, a, b):
                o, t = m.start(), m[0]
                if t[:1] == b"\\" or o in code or (o == a and text[o + len(t):o + len(t) + 1] in b"\"'"): continue
                before, after = text[max(a, o - 2):o], text[m.end():m.end() + 1]
                if before.endswith(b"<") or before.endswith(b"</") or before.endswith(b"$") or after == b"=" and text[o - 1:o] == b" " or in_skip(o): continue
                if before[-1:].isdigit(): continue
                found.append((o, t.decode(), "text")); self.words.add(t.decode())
        got = sorted(set(found) | {(o, n, "code") for o, n in code.items() if n})
        for o, n, _ in got: assert text[o:o + len(n)] == n.encode(), (self.name, o, n, text[o:o + 20])
        return got

    def with_names(self, to):
        out = {}
        for rel, text in self.files.items():
            b, last = [], 0
            for o, n, kind in self.slots[rel]:
                if n in to and (kind == "code" or self.on_wire(n)): b += [text[last:o], to[n].encode()]; last = o + len(n)
            out[rel] = b"".join(b) + text[last:]
        return out

    def on_wire(self, n): return self.wire and bool(self.roles[n] & WIRE)

    def data_with(self, data, to):  # the same names in an input or a request
        if not self.wire: return data
        return WORD.sub(lambda m: to[m[0].decode()].encode() if m[0][:1] != b"\\" and m[0].decode() in to and self.on_wire(m[0].decode()) else m[0], data)

    def scenario_with(self, to):
        word = re.compile(r"\$\{[^}]*\}|[A-Za-z_][A-Za-z0-9_]*")
        def t(s): return word.sub(lambda m: to[m[0]] if m[0] in to and self.on_wire(m[0]) else m[0], s)
        def deep(x):
            if isinstance(x, str): return t(x)
            if isinstance(x, list): return [deep(y) for y in x]
            if isinstance(x, dict): return {t(k): deep(v) for k, v in x.items()}
            return x
        s = json.loads(self.scenario)
        for l in ("setup", "requests", "correctness_extra"):
            for r in s.get(l, []):
                for k in ("path", "json", "form", "body"):
                    if k in r: r[k] = deep(r[k])
                for k in ("json_items", "json_batch", "csv_batch"):
                    if k in r:
                        for q in ("key", "template", "header", "row"):
                            if q in r[k]: r[k][q] = deep(r[k][q])
                if "multipart" in r:
                    r["multipart"]["fields"] = deep(r["multipart"].get("fields", {}))
                    for f in r["multipart"].get("files", []): f["field"] = t(f["field"])
                if "save_json" in r: r["save_json"] = {k: t(v) for k, v in r["save_json"].items()}
        s["ignore_json_fields"] = deep(s.get("ignore_json_fields", [])); s["ignore_regex"] = [t(x) for x in s.get("ignore_regex", [])]
        s["health"] = t(s["health"])
        return s


# ---- the programs

def programs(sets):
    out = []; bench = os.path.dirname(WT)
    def folder(d): return {os.path.relpath(f, d): open(f, "rb").read() for f in sorted(glob.glob(d + "/**/*.zepto", recursive=True))}
    def single(name, kind, f, inputs=()): out.append(Program(name, kind, {"main.zepto": open(f, "rb").read()}, inputs))
    if "own" in sets:
        for f in sorted(glob.glob(HERE + "/programs/*.zepto")): single("own/" + os.path.basename(f)[:-6], "test" if re.search(rb"(?m)^test ", open(f, "rb").read()) else "run", f)
    if "tests" in sets:
        for p in ("tests", "tests/native", "examples"):
            for f in sorted(glob.glob(f"{ROOT}/{p}/*.zepto")):
                src = open(f, "rb").read(); i = f[:-6] + ".in"
                kind = "test" if re.search(rb"(?m)^test ", src) else "run"
                if b"serve(" in src and kind == "run": continue
                single(p + "/" + os.path.basename(f)[:-6], kind, f, [open(i, "rb").read()] if os.path.exists(i) else [])
        for d in sorted(glob.glob(ROOT + "/tests/testing/*/")): out.append(Program("testing/" + d.split("/")[-2], "test", folder(d)))
        for d in sorted(glob.glob(ROOT + "/examples/*/")):
            fs = folder(d)
            if any(re.search(rb"(?m)^test ", t) for t in fs.values()): out.append(Program("examples/" + d.split("/")[-2], "test", fs))
    if "models" in sets:
        for f in sorted(glob.glob(f"{bench}/zepto-bench/results/*-main-0.2.1/code/*/zepto/claude-*/s*/a1/main.zepto")):
            task = f.split("/code/")[1].split("/")[0]
            ins = sorted(glob.glob(f"{bench}/langbench/tasks/{task}/tests/*.in"), key=os.path.getsize)[-3:]
            single("models/" + task + "-" + "-".join(f.split("/")[-4:-2]), "run", f, [open(i, "rb").read() for i in ins])
    if "visible" in sets:
        for f in sorted(glob.glob(os.environ.get("VISIBLE", "/nowhere") + "/*.zepto")):
            i = f[:-6] + ".in"
            single("visible/" + os.path.basename(f)[:-6], "run", f, [open(i, "rb").read()] if os.path.exists(i) else [])
    if "services" in sets:
        for d in sorted(glob.glob(os.environ.get("SERVICES", WT + "/bench/bench/services") + "/*/")):
            out.append(Program("services/" + d.split("/")[-2], "service", folder(d + "src"), scenario=open(d + "scenario.json").read()))
    return out


# ---- building and running

class Runner:
    def __init__(self, package, work, release=False):
        lib = os.path.abspath(package) + "/lib/zepto"; m = os.uname()
        self.driver, self.release = os.path.abspath(package) + "/bin/zepto", release
        self.zc, self.work = lib + "/zc", os.path.abspath(work)
        arch = "arm64" if m.machine in ("arm64", "aarch64") else "amd64"
        self.env = dict(os.environ, ZEPTO_RT=f"{lib}/rt_{arch}.elf", TZ="UTC"); self.env.pop("RT", None)
        shutil.rmtree(self.work + "/tmp", ignore_errors=True); os.makedirs(self.work + "/tmp"); self.n = 0

    def put(self, files, tag):
        d = f"{self.work}/tmp/{tag}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/src")
        for rel, t in files.items():
            os.makedirs(os.path.dirname(f"{d}/src/{rel}"), exist_ok=True); open(f"{d}/src/{rel}", "wb").write(t)
        return d

    def check(self, d):  # None if accepted, else the errors
        p = subprocess.run([self.zc, "check", "--json", "src" if len(os.listdir(d + "/src")) != 1 or not os.path.exists(d + "/src/main.zepto") else "src/main.zepto"], cwd=d, env=self.env, capture_output=True, timeout=60)
        if p.returncode == 0: return None
        try: return [e for e in json.loads(p.stdout) if e["severity"] == "error"] or [{"message": f"exit {p.returncode}", "line": -1, "help": ""}]
        except ValueError: return [{"message": f"CRASH exit {p.returncode}: " + (p.stdout + p.stderr)[-300:].decode(errors="replace"), "line": -1, "help": ""}]

    def build(self, prog, d):
        src = "src/main.zepto" if list(prog.files) == ["main.zepto"] else "src"
        verb = "test" if prog.kind == "test" else "build"
        c = [self.driver, verb, "--release", src, "-o", "prog"] if self.release else [self.zc, verb, src, "-o", "prog"]
        env = {k: v for k, v in self.env.items() if k != "ZEPTO_RT"} if self.release else self.env
        try: p = subprocess.run(c, cwd=d, env=env, capture_output=True, timeout=240)
        except subprocess.TimeoutExpired: return "BUILD timeout"
        if p.returncode == 0 and os.path.exists(d + "/prog"): return None
        return f"BUILD exit {p.returncode}: " + (p.stdout + p.stderr)[:600].decode(errors="replace")

    def run(self, prog, d, to, seconds=20):
        if prog.kind == "service": return self.serve(prog, d, to)
        out = []
        for i, inp in enumerate(prog.inputs or [b""]):
            c = f"{d}/run{i}"; os.makedirs(c, exist_ok=True)
            try: p = subprocess.run(["../prog"], cwd=c, input=prog.data_with(inp, to), capture_output=True, env=self.env, timeout=seconds)
            except subprocess.TimeoutExpired: out.append("timeout"); break
            left = {os.path.relpath(os.path.join(a, f), c): open(os.path.join(a, f), "rb").read().decode("latin-1") for a, _, fs in os.walk(c) for f in fs}
            out.append((p.returncode, p.stdout.decode("latin-1"), p.stderr.decode("latin-1"), left))
        return out

    def serve(self, prog, d, to):
        run = driver()
        sc = prog.scenario_with(to); mock = up = None; proc = None
        for r in sc.get("setup", []):
            if r.get("repeat") == "rows": r["correctness_repeat"] = min(4, r.get("correctness_repeat", 4))
        try:
            if sc.get("mock_server"): mock, up = run.start_mock_server(sc["mock_server"])
            port = run.pick_free_port(); proc, _ = run.start_server(d + "/prog", port, d + "/data", sc, 6, up)
            try: got = run.run_correctness_sequence(port, sc, rows=4)
            finally: run.stop_server_and_rusage(proc)
            got = [(l, json.dumps(v)) for l, v in got]
        except Exception as e:
            got = ["failed: " + re.sub(r"(rc|pid|port)=?:? ?-?\d+", "", str(e))]
        finally:
            if mock: run.stop_mock_server(mock)
        files = {os.path.relpath(os.path.join(a, f), d + "/data"): plain(open(os.path.join(a, f), "rb").read().decode("latin-1")) for a, _, fs in os.walk(d + "/data") for f in fs}
        err = open(d + "/data.stderr").read() if os.path.exists(d + "/data.stderr") else ""
        return [got, files, plain(re.sub(r"127\.0\.0\.1:\d+", "HOST", err))]


def driver():  # the service driver of the benchmark, but the keys of an answer stay in their order: sorted, they would show the names
    if "bench_run" not in sys.modules:
        import types
        f = os.environ.get("BENCH_RUN", WT + "/bench/bench/run.py"); src = open(f).read(); assert src.count("sort_keys=True, ") >= 1, f
        m = sys.modules["bench_run"] = types.ModuleType("bench_run"); m.__file__ = f; exec(compile(src.replace("sort_keys=True, ", ""), f, "exec"), m.__dict__)
    return sys.modules["bench_run"]


def plain(b):  # times, random keys and salts are not the same twice (as in svcgate.py)
    b = re.sub(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d+)?Z?", "<time>", b)
    b = re.sub(r"(?<![\d.])1[789]\d{8}(\d{3})?(?!\d)", "<time>", b)
    b = re.sub(r'"file": "[0-9a-f]{16}"', "<file>", b); b = re.sub(r'"code": "[0-9A-Za-z]{10}"', "<code>", b)
    return re.sub(r"(?<![0-9A-Za-z+/_-])[0-9A-Za-z+/_-]{20,}={0,2}(?![0-9A-Za-z+/_-])", "<random>", b)


def put_in(x, back):  # A's result with B's names
    if isinstance(x, str): return back(x)
    if isinstance(x, (list, tuple)): return [put_in(y, back) for y in x]
    if isinstance(x, dict): return {put_in(k, back): put_in(v, back) for k, v in x.items()}
    return x


# ---- the trials

class Trials:
    def __init__(self, r, seed, off):
        self.r, self.rand = r, random.Random(seed)
        self.off = set(off); self.joins = 0.6
        self.hot, self.cold = names.hot(), names.cold()
        self.tried = collections.Counter(); self.refused = {}; self.finds = {}; self.count = collections.Counter(); self.per = collections.Counter()

    def allowed(self, prog, old, new, used):
        roles = prog.roles[old]
        if new in used or new in prog.roles or not IDENT.match(new) or new in names.KEYWORDS or new == "main": return False
        if roles & PLAIN and (new in prog.plain): return False
        if roles & TYPE and new in prog.types: return False
        if "method" in roles and new == "str": return False  # how a value is printed
        if new in ("body",) and roles & {"rparam", "param", "fn"}: return False  # `= body` in a route
        if new in ("test",) and False: return False
        if any((r, new) in self.refused or f"{r}:{new}" in self.off for r in roles): return False
        return True

    def choose(self, prog, pool):
        """new names for the program's names: most of them from the pool, those first that were tried least in this role"""
        to, used = {}, set(); free = prog.free[:]; self.rand.shuffle(free)
        if self.rand.random() < self.joins: self.join(prog, to, used)
        share = self.rand.choice([1.0, 1.0, 0.7, 0.4])
        for old in free:
            if old in to or self.rand.random() > share: continue
            role = min(prog.roles[old]); best = None
            for new in self.rand.sample(pool, min(24, len(pool))):
                if best is not None and self.tried[role, new] >= self.tried[role, best]: continue
                if self.allowed(prog, old, new, used): best = new
            if best: to[old] = best; used.add(best)
        return to

    def join(self, prog, to, used):
        """names that meet when they are joined: Type_method, enum_variant, f_name, two owners A_b.c and A.b_c"""
        R = self.rand; owners = [o for o in prog.owners if o in prog.free]; fns = [f for f in prog.free if "fn" in prog.roles[f]]
        words = ["a", "b", "c", "A", "B", "x", "int", "str", "f", "m", "v", "desc", "get", "add", "T", "rt", "fn", "value", "default", "check"]
        def give(old, new):
            if old in to or not self.allowed(prog, old, new, used): return False
            to[old] = new; used.add(new); return True
        for _ in range(R.randint(1, 4)):
            a, b, c = R.sample(words, 3)
            way = R.randint(0, 6)
            if way <= 2 and len(owners) >= 2:
                s, t = R.sample(owners, 2); ms, ts = [m for m in prog.owners[s] if m in prog.free], [m for m in prog.owners[t] if m in prog.free]
                same = lambda k: [m for m in k if prog.roles[m] & ({"method"} if way else {"method", "variant", "field", "column"})]
                ms, ts = same(ms), same(ts)
                if ms and ts:
                    m, k = R.choice(ms), R.choice(ts)
                    if m != k and all(x not in to for x in (s, t, m, k)) and all(self.allowed(prog, o, n, used) for o, n in ((s, f"{a}_{b}"), (m, c), (t, a), (k, f"{b}_{c}"))):
                        give(s, f"{a}_{b}"); give(m, c); give(t, a); give(k, f"{b}_{c}")
            elif way == 3 and owners and fns:
                s = R.choice(owners); ms = [m for m in prog.owners[s] if m in prog.free]
                if ms and give(s, a) and give(R.choice(ms), b): give(R.choice(fns), R.choice([f"{a}_{b}", f"m_{a}_{b}", f"v_{a}_{b}", f"{a}__{b}"]))
            elif way == 4 and len(fns) >= 2:
                f, g = R.sample(fns, 2)
                if give(f, a): give(g, R.choice([f"f_{a}", f"{a}_{b}", f"{a}_1", f"{a}_value", f"_{a}", f"{a}_"]))
            elif prog.free:
                old = R.choice(prog.free); give(old, R.choice(["f_", "m_", "v_", "g_", "t_", "s_", "e_", "k_", "rt_", "desc_", "L", "str_", "adapter_", "fn_", "type_", "sym_"]) + R.choice(prog.free + words))

    def quiet(self, prog, to):
        """the partner of every new name: as long, and in no program"""
        out, used = {}, set(prog.words) | set(to.values()); R = self.rand
        for old, new in to.items():
            for turn in range(400):
                q = "".join(R.choice("QZXJVK") if ch.isupper() else R.choice("qzxjvk" if turn < 60 else "qzxjvkwyuo") if ch != "_" and not ch.isdigit() else R.choice("zqxjk") for ch in new)
                if q not in used: break
            else: return None
            used.add(q); out[old] = q
        return out

    def trial(self, prog, to, neutral=None, tag="t"):
        """None if all is well, else what went wrong: (kind, text)"""
        r = self.r; neutral = neutral or self.quiet(prog, to)
        if neutral is None: return ("skip", "no quiet names")
        neutral = {o: neutral[o] for o in to}
        b = r.put(prog.with_names(to), tag + "b"); e = r.check(b)
        a = r.put(prog.with_names(neutral), tag + "a"); f = r.check(a)
        if f is not None:
            return ("skip", f[0]["message"][:150]) if e is not None else ("odd", "refused with quiet names only: " + f[0]["message"][:200])
        if e is not None:
            m = e[0]["message"]
            if "CRASH" in m or any(w.decode() in m for w in ODD): return ("crash", m[:300])
            return ("refused", json.dumps(e[0])[:600])
        x, y = r.build(prog, b), r.build(prog, a)
        if y: return ("skip", y[:200])
        if x: return ("build", x)
        pairs = sorted(((neutral[o], to[o]) for o in to), key=lambda p: -len(p[0])); table = dict(pairs)
        ra, rb = r.run(prog, a, neutral), r.run(prog, b, to)
        for edge in ("A-Za-z0-9", "A-Za-z0-9_"):  # "at file:line in Type_method" joins names; a short name may also stand beside "_" in the data
            rx = re.compile(f"(?<![{edge}])(?:" + "|".join(re.escape(q) for q, _ in pairs) + f")(?![{edge}])") if pairs else re.compile("(?!)")
            back = lambda s: rx.sub(lambda m: table[m[0]], s)
            want, got = (json.dumps(put_in(x, back), sort_keys=True) for x in (ra, rb))  # both, since a quiet name may stand in the data too
            if want == got or want.replace("_", " ") == got.replace("_", " "): return None  # some messages write first_day as "first day"
        if "timeout" in want and want != got: return ("skip", "timeout")
        k = next((i for i in range(min(len(want), len(got))) if want[i] != got[i]), min(len(want), len(got)))
        return ("differs", f"quiet: ...{want[max(0, k - 80):k + 200]}\n    named: ...{got[max(0, k - 80):k + 200]}")

    def reduce(self, prog, to, neutral, kind):
        """as few new names as possible that still go wrong in the same way"""
        keep = dict(to); n = 2; t0 = time.time()
        def bad(sub):
            if kind == "refused":
                r = self.r; b = r.put(prog.with_names(sub), "tb"); return r.check(b) is not None
            for _ in range(1 if kind != "differs" else 2):
                q = self.trial(prog, sub, neutral)
                if q is None or q[0] != kind: return False
            return True
        items = list(keep)
        while len(items) >= 2 and time.time() - t0 < 60:
            size = max(1, len(items) // n); parts = [items[i:i + size] for i in range(0, len(items), size)]; done = False
            for part in parts:
                if len(part) < len(items) and bad({o: to[o] for o in part}): items, n, done = part, 2, True; break
            if not done:
                for part in parts:
                    rest = [o for o in items if o not in part]
                    if rest and bad({o: to[o] for o in rest}): items, n, done = rest, max(n - 1, 2), True; break
            if not done:
                if n >= len(items): break
                n = min(len(items), n * 2)
        return {o: to[o] for o in items}

    def one(self, prog, pool):
        to = self.choose(prog, pool)
        for turn in range(12):  # until the checker takes the names that are left
            if not to: self.count["nothing to rename"] += 1; return
            neutral = self.quiet(prog, to); res = self.trial(prog, to, neutral)
            if res is None or res[0] != "refused": break
            small = self.reduce(prog, to, neutral, "refused"); self.count["refusals"] += 1
            if len(small) == 1:
                (o, n), = small.items()
                for role in ([min(prog.roles[o])] if len(prog.roles[o]) > 1 else prog.roles[o]): self.refused.setdefault((role, n), (prog.name, o, res[1]))
            b = self.r.put(prog.with_names(small), "tb"); e = self.r.check(b)
            if e:
                text = json.dumps(e[0])
                if not any(n in text for n in small.values()) or e[0].get("line", 1) <= 0:
                    self.refused[("message does not name it", "+".join(small.values()))] = (prog.name, "+".join(f"{o}({'/'.join(sorted(prog.roles[o]))})={n}" for o, n in small.items()), text[:500])
            for o in small: to.pop(o)
        else: self.count["given up"] += 1; return
        self.count["trials"] += 1; self.per[prog.name] += 1
        if res is None:
            self.count["same"] += 1; self.count["names"] += len(to)
            for o, n in to.items():
                for role in prog.roles[o]: self.tried[role, n] += 1
            return
        if res[0] == "skip": self.count["skipped"] += 1; self.per["skipped " + prog.name + ": " + res[1][:100]] += 1; return
        again = self.trial(prog, to, neutral)
        if again is None or again[0] != res[0]: self.count["not twice"] += 1; return
        small = self.reduce(prog, to, neutral, res[0]); last = self.trial(prog, small, neutral) or res
        key = res[0] + " " + " + ".join(sorted("/".join(sorted(prog.roles[o])) + ":" + n for o, n in small.items()))
        self.count["finds"] += 1
        if key in self.finds: self.finds[key]["times"] += 1
        else:
            self.finds[key] = {"times": 1, "program": prog.name, "names": small, "quiet": {o: neutral[o] for o in small}, "what": last[1][:1500]}
            print(f"FIND {key}\n    {prog.name}: {small}\n    {last[1][:700]}", flush=True)
        if len(small) == 1 and self.finds[key]["times"] >= 1:  # do not trip over it again
            (o, n), = small.items(); self.off.update(f"{role}:{n}" for role in prog.roles[o])

    def save(self, work):
        json.dump(self.finds, open(work + "/finds.json", "w"), indent=1)
        json.dump({"count": self.count, "tried": {f"{r}:{n}": c for (r, n), c in self.tried.items()}, "per": self.per,
                   "refused": {f"{r}:{n}": v for (r, n), v in self.refused.items()}}, open(work + "/stats.json", "w"), indent=1)


def main():
    a = sys.argv[1:]
    def opt(n, d):
        if n in a: i = a.index(n); v = a[i + 1]; del a[i:i + 2]; return v
        return d
    def flag(n):
        if n in a: a.remove(n); return True
        return False
    seed, minutes, trials = int(opt("--seed", "1")), float(opt("--minutes", "5")), int(opt("--trials", "1000000000"))
    sets, only, part = opt("--sets", "own,tests,models,services").split(","), opt("--only", ""), opt("--part", "0/1")
    pool, off, release, show = opt("--names", ""), opt("--off", ""), flag("--release"), flag("--show"); join = float(opt("--join", "0.6")); known = opt("--known", "")
    if len(a) < 2: sys.exit(__doc__)
    work = os.path.abspath(a[1]); os.makedirs(work, exist_ok=True); r = Runner(a[0], work, release)
    if show: only = a[2]; sets = "own,tests,models,services,visible".split(",")
    ps = [p for p in programs(sets) if only in p.name]; i, n = (int(x) for x in part.split("/")); ps = ps if show else ps[i::n]
    scanner = os.environ.get("SCANNER", r.zc); good = []; T = Trials(r, seed, [x for x in off.split(",") if x]); T.joins = join; t0 = time.time()
    if release: r.env.pop("ZEPTO_RT", None)
    for p in ps:
        try: p.scan(scanner, r.work + "/tmp")
        except (ValueError, AssertionError, KeyError) as e: print(f"left out {p.name}: {str(e)[:150]}"); continue
        if show: good.append(p); break
        d = r.put(p.files, "base"); t = time.time()
        e = r.check(d); why = f"refused: {e[0]['message']}"[:120] if e else r.build(p, d)
        if not why:
            x, y = r.run(p, d, {}, 4), None
            if "timeout" in x: why = "slower than 4 s"
            else:
                shutil.rmtree(d + "/data", ignore_errors=True); [shutil.rmtree(q) for q in glob.glob(d + "/run*")]
                if json.dumps(x) != json.dumps(r.run(p, d, {}, 8)): why = "not the same twice"
                elif p.kind == "service" and isinstance(x[0][0], str): why = "the scenario does not run: " + x[0][0][:200]
        if why: print(f"left out {p.name}: {why[:160]}"); continue
        p.seconds = time.time() - t; good.append(p)
    if show:
        to = dict(x.split("=") for x in a[3:]); p = good[0]; q = T.quiet(p, to)
        for o in to: print(o, "/".join(sorted(p.roles[o])), "=", to[o], "quiet:", q[o])
        res = T.trial(p, to, q); print("the same" if res is None else f"{res[0]}: {res[1]}"); print("programs:", r.work + "/tmp/ta/src", r.work + "/tmp/tb/src"); return
    print(f"{len(good)} programs ({sum(len(p.free) for p in good)} names of their own), {len(T.hot)} hot and {len(T.cold)} cold names, {time.time() - t0:.0f} s to start", flush=True)
    hot, cold = list(T.hot), list(T.cold); weight = [1 / (0.15 + p.seconds) for p in good]; t0 = saved = time.time()
    for f in known.split(","):  # finds of an earlier run: do not trip over them again
        for v in json.load(open(f)).values() if f else []:
            if len(v["names"]) == 1: T.off.update(f"{role}:{n}" for p in good if p.name == v["program"] for o, n in v["names"].items() for role in p.roles[o])
    if pool: hot = cold = pool.split(",")
    while time.time() - t0 < minutes * 60 and T.count["trials"] + T.count["nothing to rename"] < trials:
        T.one(T.rand.choices(good, weight)[0], hot if T.rand.random() < 0.7 else cold)
        if time.time() - saved > 30: T.save(work); saved = time.time(); print(f"  {(saved - t0) / 60:.1f} min {dict(T.count)}", flush=True)
    T.save(work)
    print(json.dumps(T.count)); print("RENAME OK" if not T.finds else f"RENAME DIFFERENCES: {len(T.finds)} kinds"); sys.exit(1 if T.finds else 0)


if __name__ == "__main__": main()
