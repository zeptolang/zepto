#!/usr/bin/env python3
"""Fuzzing of the Zepto compiler: it must never crash, hang or write Go that does not build, `zepto fmt`
must be stable and keep the meaning, and expressions must print what Python prints. See README.md.

    python3 tests/fuzz/zfuzz.py build/zepto --quick             # about 30 s; what tests/run.sh runs
    python3 tests/fuzz/zfuzz.py build/zepto --long --seconds 1800  # rounds with seeds 1000, 1001, ...
    python3 tests/fuzz/zfuzz.py build/zepto --seed 7 --only pydiff --exprs 5000

Everything depends only on the seed. Findings are written to --out (default build/fuzz-out/). The exit
status is 1 when something was found that tests/fuzz/known.txt does not list.
"""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))
import exprgen  # noqa: E402
import mutate  # noqa: E402
import progen  # noqa: E402
import stmtgen  # noqa: E402
import gocalls  # noqa: E402

DIAG = re.compile(r"^\S+?:\d+:\d+: error: ", re.M)


class Ctx:
    def __init__(self, a):
        self.zepto = str(Path(a.zepto).resolve())
        self.a = a
        self.tmp = Path(tempfile.mkdtemp(prefix="zfuzz-"))
        self.out = Path(a.out).resolve()
        self.stats = collections.Counter()
        self.found = {}  # signature -> (kind, file, info)
        self.known = load_known()
        self.n = 0
        self.lock = threading.Lock()
        self.gocheck = None
        # programs are not built with the shared Go cache (each different program leaves several MB there). The
        # quick run keeps a cache in build/ of the working copy (the standard library is not built again each time),
        # emptied when it is over 300 MB; a long run has one in its temporary folder, emptied after each round.
        if a.long:
            cache = self.tmp / "gocache"
        else:
            cache = REPO / "build" / "fuzz-gocache"
            if cache.is_dir() and sum(f.stat().st_size for f in cache.rglob("*") if f.is_file()) > 300 << 20:
                shutil.rmtree(cache, ignore_errors=True)
        self.env = dict(os.environ, GOCACHE=str(cache))

    def file(self, data, ext=".zepto"):
        with self.lock:
            self.n += 1
            d = self.tmp / f"f{self.n}"
        d.mkdir()
        p = d / ("m" + ext)
        p.write_bytes(data if isinstance(data, bytes) else data.encode())
        return p

    def run(self, *args, timeout=20, stdin=None):
        try:
            r = subprocess.run([self.zepto, *map(str, args)], capture_output=True, timeout=timeout,
                               stdin=stdin or subprocess.DEVNULL, env=self.env)
            return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            return None, "", "TIMEOUT"

    def report(self, kind, sig, src, info):
        """A finding: kind is crash, hang, ice, fmt, message, pydiff, runtime."""
        self.stats["finding " + kind] += 1
        key = kind + ": " + sig
        if key in self.found:
            return
        known = next((k for k in self.known if re.search(k[1], key)), None)
        d = self.out / kind
        d.mkdir(parents=True, exist_ok=True)
        name = hashlib.sha1(src if isinstance(src, bytes) else src.encode()).hexdigest()[:10]
        f = d / (name + ".zepto")
        f.write_bytes(src if isinstance(src, bytes) else src.encode())
        (d / (name + ".txt")).write_text(f"{key}\n\n{info}\n")
        self.found[key] = (kind, f, info, known[0] if known else None)

    def cleanup(self):
        shutil.rmtree(self.tmp, ignore_errors=True)


def load_known():
    out = []
    p = HERE / "known.txt"
    if p.exists():
        for line in p.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                card, rx = line.split(None, 1)
                out.append((card, rx))
    return out


def norm(msg, go=False):
    """A signature: the message without numbers, names and file positions."""
    m = msg.strip().split("\n")[0]
    m = re.sub(r"^\S+?:\d+(:\d+)?: ", "", m)
    m = re.sub(r"`[^`]*`", "`X`", m)
    m = re.sub(r"\"[^\"]*\"", '"X"', m)
    m = re.sub(r"\b[A-Za-z_]\w*\d+\b", "NAME", m)
    m = re.sub(r"0x[0-9a-f]+|\d+(\.\d+)?(e[+-]?\d+)?", "N", m)
    if go:  # Go messages quote generated code: keep only the words
        m = re.sub(r"\S*[()\[\].*&^]\S*", "E", m)
        m = re.sub(r"E( E)+", "E", m)
    return m[:160]


# --- compiling: crashes, hangs, messages and Go that does not build ---

def classify(ctx, src, code, err, origin):
    """Look at the result of `zepto emit`/`check`; report crashes, hangs and odd messages."""
    if code is None:
        ctx.report("hang", origin, src, "zepto emit did not finish in time")
        return False
    if "panic:" in err or "goroutine " in err or code not in (0, 1):
        if code == 3 or "internal compiler error" in err:
            ctx.report("ice", norm(err.split("\n", 2)[-1] if "# prog" in err else err, True), src, err[:3000])
        else:
            first = next((l for l in err.split("\n") if l.startswith("panic:") or "error" in l), err[:200])
            top = re.findall(r"(?m)^main\.(\S+?)\(", err)[:2]  # the function that crashed and its caller
            ctx.report("crash", norm(first) + (" in " + " < ".join(top) if top else ""), src, f"exit status {code}\n{err[:3000]}")
        return False
    if code == 1:
        if not err.strip():
            ctx.report("message", "an error without a message", src, "exit status 1, empty stderr")
        elif not DIAG.match(err):
            ctx.report("message", "odd message: " + norm(err), src, err[:2000])
    return True


def emit_many(ctx, items, jobs):
    """items: (origin, bytes). Returns [(origin, src, code, go)] and reports what is wrong."""
    def one(it):
        origin, src = it
        f = ctx.file(src)
        t = time.time()
        code, out, err = ctx.run("emit", f, timeout=10)
        if code is None:  # once more with more time: the machine may be busy
            code, out, err = ctx.run("emit", f, timeout=60)
        ctx.stats["emit seconds"] += time.time() - t
        return origin, src, f, code, out, err
    res = []
    with cf.ThreadPoolExecutor(jobs) as ex:
        for origin, src, f, code, out, err in ex.map(one, items):
            ctx.stats["compiled"] += 1
            ctx.stats[f"exit {code}"] += 1
            if classify(ctx, src, code, err, origin) and code == 0:
                res.append((origin, src, f, out))
    return res


def build_gocheck(ctx):
    if ctx.gocheck is None:
        ctx.gocheck = ctx.tmp / "gocheck"
        r = subprocess.run(["go", "build", "-o", str(ctx.gocheck), "./tests/fuzz/gocheck"], cwd=REPO, capture_output=True,
                           text=True, env=ctx.env)
        if r.returncode:
            sys.exit("cannot build tests/fuzz/gocheck:\n" + r.stderr)
    return ctx.gocheck


def gocheck(ctx, emitted):
    """emitted: [(origin, src, file, go)]. Type-check all Go at once; confirm failures with `zepto build`."""
    seen, files = set(), {}
    for origin, src, f, go in emitted:
        h = hashlib.sha1(re.sub(r"(?m)^//line .*\n", "", go).encode()).hexdigest()
        if h in seen:
            continue
        seen.add(h)
        g = f.with_suffix(".go")
        g.write_text(go)
        files[str(g)] = (origin, src, f)
    ctx.stats["go programs checked"] += len(files)
    bad = {}
    names = list(files)
    for i in range(0, len(names), 200):
        r = subprocess.run([str(build_gocheck(ctx)), str(REPO / ctx.a.runtime), *names[i:i + 200]], capture_output=True, text=True)
        if r.returncode not in (0, 1):
            sys.exit("gocheck failed:\n" + r.stderr)
        for line in r.stdout.splitlines():
            m = re.match(r"FAIL (\S+): (.*)", line)
            if m:
                bad.setdefault(m.group(1), []).append(m.group(2))
    for g, errs in bad.items():
        origin, src, f = files[g]
        code, out, err = ctx.run("build", f, "-o", f.with_suffix(".bin"), timeout=300)
        if code == 3:
            ctx.report("ice", norm(err.split("\n", 2)[-1], True), src, err[:3000])
        elif code == 0:
            ctx.stats["gocheck false alarm"] += 1
            print("note: gocheck reported", errs[0], "but go build passes", file=sys.stderr)
        else:
            classify(ctx, src, code, err, origin)
    return set(bad)


def run_programs(ctx, progs, n):
    """Build and run n of the generated programs: a Zepto runtime error is fine, a Go panic is not."""
    for origin, src, f, go in progs[:n]:
        exe = f.with_suffix(".bin")
        code, out, err = ctx.run("build", f, "-o", exe, timeout=300)
        if code != 0:
            classify(ctx, src, code, err, origin)
            continue
        try:
            r = subprocess.run([str(exe)], capture_output=True, timeout=20, stdin=subprocess.DEVNULL)
            code, err = r.returncode, r.stderr.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            code, err = None, "TIMEOUT"
        exe.unlink(missing_ok=True)  # programs are ~8 MB each
        ctx.stats["programs run"] += 1
        if code is None:
            ctx.report("runtime", "hang: " + origin, src, "the program did not finish in 20 s")
        elif code not in (0, 1) or "goroutine " in err or "panic:" in err or "fatal error" in err:
            first = next((l for l in err.split("\n") if l.strip()), "")
            ctx.report("runtime", norm(first), src, f"exit status {code}\n{err[:3000]}")
        elif code == 1 and not err.startswith("runtime error") and "error" not in err and not err.strip():
            ctx.report("runtime", "exit 1 without a message", src, err[:2000])


# --- zepto fmt ---

def comments(s):  # `#` comments, and `//` comments at the start of a line (fmt makes them `#` comments)
    out = [t.strip().strip("#").strip() for k, t in mutate.tokens(s) if k == "com"]
    out += [m.strip().strip("/ ") for m in re.findall(r"(?m)^\s*//.*$", s)]
    return sorted(out)


def strip_lines(go):
    # positions that the generated code carries (tables: at: "m.zepto:6", line: 6; tests: "m.zepto:14") move with fmt
    go = re.sub(r"\.zepto:\d+", ".zepto:N", re.sub(r"\bline: \d+", "line: N", go))
    return [l for l in go.split("\n") if not l.startswith("//line")]


def fmt_check(ctx, items, jobs):
    """zepto fmt must not crash, must be stable, and must not change the generated Go or the comments."""
    def one(it):
        origin, src = it
        f = ctx.file(src)
        code0, go0, err0 = ctx.run("emit", f, timeout=60)
        code, out, err = ctx.run("fmt", f, timeout=60)
        ctx.stats["formatted"] += 1
        if code is None:
            return ("hang", "fmt: " + origin, src, "zepto fmt did not finish")
        if "not stable" in err:
            # compiler-31: `- -x` and `+ +x`. Known only if the file is stable without the second sign
            g = ctx.file(re.sub(rb"([-+])(\s*)\1", rb"\1\2", src))
            sig = "formatting is not stable"
            if ctx.run("fmt", g, timeout=60)[0] == 0:
                sig += " (- - or + +)"
            return ("fmt", sig, src, f"exit {code}\n{err[:3000]}")
        if code == 3 or (code not in (0, 1)) or "panic:" in err:
            return ("fmt", norm(err), src, f"exit {code}\n{err[:3000]}")
        if code == 1:
            if code0 == 0:
                return ("fmt", "fmt refuses a program that compiles", src, err[:2000])
            return None
        text = f.read_bytes().decode("utf-8", "surrogateescape")  # no newline translation: \r matters
        code1, go1, err1 = ctx.run("emit", f, timeout=60)
        if code0 in (0, 1) and (code1 != code0 or (code0 == 0 and strip_lines(go1) != strip_lines(go0))):
            if code0 == 1 and code1 == 1 and DIAG.sub("", err0) == DIAG.sub("", err1):
                return None
            if code0 == 1 and code1 == 1:
                m0 = [norm(l) for l in err0.split("\n") if DIAG.match(l)]
                m1 = [norm(l) for l in err1.split("\n") if DIAG.match(l)]
                if m0 == m1:
                    return None
            return ("fmt", f"fmt changes the meaning (exit {code0} -> {code1})", src, f"before: exit {code0}\n{err0[:500]}\nafter: exit {code1}\n{err1[:500]}\n--- formatted:\n{text[:3000]}")
        c0, c1 = comments(src.decode("utf-8", "surrogateescape")), comments(text)
        if code0 == 0 and c0 != c1 and not any('"' in c or "'" in c for c in c0 + c1):
            return ("fmt", "fmt changes comments", src, f"{sorted(set(c0) ^ set(c1))[:5]}")
        g = ctx.file(text.encode("utf-8", "surrogateescape"))
        code2, _, err2 = ctx.run("fmt", g, timeout=60)
        if code2 != 0 or g.read_bytes().decode("utf-8", "surrogateescape") != text:
            return ("fmt", "fmt is not idempotent", src, f"exit {code2}\n{err2[:1000]}")
        return None
    with cf.ThreadPoolExecutor(jobs) as ex:
        for res in ex.map(one, items):
            if res:
                ctx.report(*res)


# --- Python ---

def pydiff(ctx, seed, n):
    """n random expressions: Zepto must print what Python prints (see exprgen.py)."""
    r = random.Random(f"pydiff-{seed}")
    items, bugs = [], collections.Counter()
    while len(items) < n:
        z, p, t = exprgen.one(r)
        ctx.stats["exprs generated"] += 1
        try:
            signal.setitimer(signal.ITIMER_REAL, 2)
            want = exprgen.expected(p)
        except (TypeError, NameError, AttributeError, SyntaxError, MemoryError, TimeoutError) as e:
            bugs[f"{type(e).__name__}: {e}"[:100]] += 1
            want = None
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        if want is None:
            ctx.stats["exprs left out"] += 1
            continue
        items.append((z, p, want))
    for b, k in bugs.most_common(5):
        print(f"  generator: {k} x {b}", file=sys.stderr)
    ctx.stats["exprs generator bugs"] += sum(bugs.values())

    def program(alive):
        lines, where = [], {}
        for j in range(0, len(alive), 150):
            lines.append(f"fn part{j}() {{")
            for i in alive[j:j + 150]:
                where[len(lines) + 1] = i
                lines.append(f'    try {{ print({items[i][0]}, end="\\x01\\n") }} catch e {{ print("ERR", end="\\x01\\n") }}')
            lines.append("}")
        lines.append("fn main() {")
        lines += [f"    part{j}()" for j in range(0, len(alive), 150)]
        lines.append("}")
        return "\n".join(lines) + "\n", where

    alive = list(range(len(items)))
    rejected = collections.Counter()
    # 1. drop what the checker refuses (and remember why)
    for _ in range(400):
        src, where = program(alive)
        f = ctx.file(src)
        code, out, err = ctx.run("check", f, timeout=120)
        if code == 0:
            break
        if not classify(ctx, src, code, err, "pydiff"):
            idx = bisect(alive, lambda sub: ctx.run("check", ctx.file(program(sub)[0]), timeout=120)[0] in (0, 1))
            alive = [i for i in alive if i not in idx]
            continue
        lines = {int(m.group(1)): m.group(2) for m in re.finditer(r"(?m)^\S+?:(\d+):\d+: error: (.*)$", err)}
        idx = {where[l]: msg for l, msg in lines.items() if l in where}
        if not idx:
            print("  cannot place the error:", err[:300], file=sys.stderr)
            idx = {i: "?" for i in bisect(alive, lambda sub: ctx.run("check", ctx.file(program(sub)[0]))[0] == 0)}
        for i, msg in idx.items():
            rejected[norm(msg)] += 1
            ctx.stats["exprs refused by zepto check"] += 1
            with open(ctx.out / "refused.txt", "a") as fh:
                fh.write(f"{items[i][0]}\n    {msg}\n")
        alive = [i for i in alive if i not in idx]
    # 2. drop what makes Go that does not build: each is a finding
    for _ in range(50):
        src, where = program(alive)
        f = ctx.file(src)
        code, go, err = ctx.run("emit", f, timeout=120)
        if not classify(ctx, src, code, err, "pydiff") or code != 0:
            break
        g = f.with_suffix(".go")
        g.write_text(go)
        r2 = subprocess.run([str(build_gocheck(ctx)), str(REPO / ctx.a.runtime), str(g)], capture_output=True, text=True)
        if r2.returncode == 0:
            break
        lines = {}
        for m in re.finditer(r"\.zepto:(\d+)(?::\d+)?: (.*)", r2.stdout):
            lines.setdefault(int(m.group(1)), m.group(2))
        idx = {where[l]: msg for l, msg in lines.items() if l in where}
        idx = {i: m for i, m in idx.items() if bad_go(ctx, [items[i][0]])}
        if not idx:  # the //line positions were not exact: halve
            idx = {i: "" for i in bisect(alive, lambda sub: not bad_go(ctx, [items[i][0] for i in sub]))}
        for i, msg in idx.items():
            z = items[i][0]
            one = f'fn main() {{\n    try {{ print({z}) }} catch e {{ print("ERR") }}\n}}\n'
            msg = msg or bad_go(ctx, [z])
            ctx.report("ice", norm(msg, True), one, f"generated Go does not build: {msg}\nexpression: {z}")
            ctx.stats["exprs making bad Go"] += 1
        alive = [i for i in alive if i not in idx]
    # 3. build, run, compare
    for _ in range(10):
        src, where = program(alive)
        f = ctx.file(src)
        exe = f.with_suffix(".bin")
        t = time.time()
        code, out, err = ctx.run("build", f, "-o", exe, timeout=600)
        ctx.stats["pydiff build seconds"] += time.time() - t
        if code == 3:  # gocheck missed it
            lines = {int(m.group(1)) for m in re.finditer(r"\.zepto:(\d+)", err)}
            idx = [where[l] for l in lines if l in where]
            for i in idx:
                ctx.report("ice", norm(err.split("\n", 2)[-1], True), f'fn main() {{\n    try {{ print({items[i][0]}) }} catch e {{ print("ERR") }}\n}}\n', err[:2000])
            if idx:
                alive = [i for i in alive if i not in idx]
                continue
        if code != 0:
            classify(ctx, src, code, err, "pydiff")
            print("  the expression program does not build:", err[:500], file=sys.stderr)
            return
        try:
            r3 = subprocess.run([str(exe)], capture_output=True, timeout=300, stdin=subprocess.DEVNULL)
            exe.unlink(missing_ok=True)
            got, code, err = r3.stdout.decode("utf-8", "surrogateescape").split("\x01\n"), r3.returncode, r3.stderr.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            print("  the expression program hangs", file=sys.stderr)
            return
        got = got[:-1] if got and got[-1] == "" else got
        for k, i in enumerate(alive[:len(got)]):
            z, p, want = items[i]
            ctx.stats["exprs compared"] += 1
            if got[k] != want:
                ctx.stats["exprs differ"] += 1
                with open(ctx.out / "pydiff.txt", "a") as fh:
                    fh.write(f"zepto:  {z}\npython: {p}\nwant:   {want!r}\ngot:    {got[k]!r}\n\n")
                ctx.report("pydiff", z[:120], f"fn main() {{\n    print({z})\n}}\n", f"python: {p}\nwant: {want!r}\ngot:  {got[k]!r}")
        if code == 0 and len(got) >= len(alive):
            return
        i = alive[len(got)] if len(got) < len(alive) else None
        z = items[i][0] if i is not None else "?"
        ctx.report("runtime", norm(err.strip().split("\n")[0] if err.strip() else f"exit {code}"),
                   f'fn main() {{\n    try {{ print({z}) }} catch e {{ print("ERR") }}\n}}\n', f"exit {code}\n{err[:2000]}")
        alive = alive[len(got) + 1:]


def pyprog(ctx, seed, n):
    """n short programs with statements: Zepto must print what Python prints."""
    import contextlib
    import io
    r = random.Random(f"pyprog-{seed}")
    progs = []
    for _ in range(n):
        k = len(progs)
        z, p = stmtgen.program(r, f"sp{k}")
        env = dict(exprgen.ENV)
        buf = io.StringIO()
        try:
            exec(p, env)
            signal.setitimer(signal.ITIMER_REAL, 2)
            with contextlib.redirect_stdout(buf):
                try:
                    env[f"sp{k}"]()
                except exprgen.ERRORS:
                    print("ERR")
        except exprgen.Skip:
            ctx.stats["programs left out"] += 1
            continue
        except Exception as e:  # noqa: BLE001  a bug of the generator: leave it out
            ctx.stats["programs generator bugs"] += 1
            if ctx.stats["programs generator bugs"] < 4:
                print(f"  stmtgen: {type(e).__name__}: {e}", file=sys.stderr)
            continue
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        want = buf.getvalue()
        if len(want) > 20000 or "\x01" in want or "\r" in want:
            continue
        progs.append((z, p, want))
    ctx.stats["short programs generated"] += len(progs)

    def program(alive):
        lines, where = [], {}
        for i in alive:
            for l in progs[i][0].split("\n"):
                lines.append(l)
                where[len(lines)] = i
        lines.append("fn main() {")
        for i in alive:
            lines.append(f'    print("\\x01{i}")')
            lines.append(f'    try {{ sp{i}() }} catch e {{ print("ERR") }}')
        lines.append("}")
        return "\n".join(lines) + "\n", where

    alive = list(range(len(progs)))
    for _ in range(300):
        src, where = program(alive)
        code, out, err = ctx.run("check", ctx.file(src), timeout=120)
        if code == 0 or not alive:
            break
        if not classify(ctx, src, code, err, "pyprog"):
            return
        bad = {where[int(m.group(1))]: m.group(2) for m in re.finditer(r"(?m)^\S+?:(\d+):\d+: error: (.*)$", err)
               if int(m.group(1)) in where}
        if not bad:
            print("  pyprog: cannot place", err[:300], file=sys.stderr)
            return
        for i, msg in bad.items():
            ctx.stats["short programs refused by zepto check"] += 1
            with open(ctx.out / "refused.txt", "a") as fh:
                fh.write(f"{progs[i][0]}\n    {msg}\n")
        alive = [i for i in alive if i not in bad]
    for _ in range(20):
        src, where = program(alive)
        f = ctx.file(src)
        exe = f.with_suffix(".bin")
        code, out, err = ctx.run("build", f, "-o", exe, timeout=600)
        if code == 0:
            break
        lines = {int(m.group(1)) for m in re.finditer(r"\.zepto:(\d+)", err)}
        bad = {where[l] for l in lines if l in where}
        if code != 3 or not bad:
            classify(ctx, src, code, err, "pyprog")
            return
        for i in bad:
            ctx.report("ice", norm(err.split("\n", 2)[-1], True), progs[i][0] + "\nfn main() {\n    sp%d()\n}\n" % i, err[:2000])
        alive = [i for i in alive if i not in bad]
    try:
        r3 = subprocess.run([str(exe)], capture_output=True, timeout=300, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        print("  the short programs hang", file=sys.stderr)
        return
    finally:
        exe.unlink(missing_ok=True)
    got = r3.stdout.decode("utf-8", "surrogateescape")
    parts = re.split(r"\x01(\d+)\n", got)
    res = {int(parts[j]): parts[j + 1] for j in range(1, len(parts) - 1, 2)}
    for i in alive:
        z, p, want = progs[i]
        if i not in res:
            break
        ctx.stats["short programs compared"] += 1
        if res[i] != want:
            ctx.stats["short programs differ"] += 1
            with open(ctx.out / "pyprog.txt", "a") as fh:
                fh.write(f"{z}\n--- python:\n{p}\n--- want:\n{want}--- got:\n{res[i]}\n\n")
            ctx.report("pyprog", hashlib.sha1(z.encode()).hexdigest()[:8], z + "\nfn main() {\n    sp%d()\n}\n" % i,
                       f"python:\n{p}\nwant:\n{want}\ngot:\n{res[i]}")
    if r3.returncode not in (0, 1) or "panic:" in r3.stderr.decode(errors="replace"):
        ctx.report("runtime", norm(r3.stderr.decode(errors="replace")), src, r3.stderr.decode(errors="replace")[:2000])


def gocalls_part(ctx):
    """Every function of some Go packages, called with arguments made from its signature: only compiled."""
    progs = gocalls.programs(lambda src: ctx.run("check", ctx.file(src), timeout=120)[2])

    def program(pkg, calls, alive):
        # a call marked with # returns nothing: a statement, not a value
        body = "".join(f"    try {{\n        {calls[i][1:] if calls[i][0] == '#' else f'let r{i} = ' + calls[i]}\n"
                       f"    }} catch e {{\n        print(e)\n    }}\n" for i in alive)
        return f'import go "{pkg}"\nfn main() {{\n{body}}}\n'

    for pkg, _, calls in progs:
        alive = list(range(len(calls)))
        for _ in range(100):
            src = program(pkg, calls, alive)
            code, out, err = ctx.run("check", ctx.file(src), timeout=120)
            if code == 0 or not alive or not classify(ctx, src, code, err, "gocalls " + pkg):
                break
            bad = {alive[(int(m.group(1)) - 3) // 5]: m.group(2) for m in re.finditer(r"(?m)^\S+?:(\d+):\d+: error: (.*)$", err)
                   if 0 <= (int(m.group(1)) - 3) // 5 < len(alive)}
            if not bad:
                break
            with open(ctx.out / "gocalls-refused.txt", "a") as fh:
                fh.writelines(f"{calls[i]}\n    {msg}\n" for i, msg in bad.items())
            ctx.stats["go calls refused by zepto check"] += len(bad)
            alive = [i for i in alive if i not in bad]
        for _ in range(50):
            src = program(pkg, calls, alive)
            f = ctx.file(src)
            code, go, err = ctx.run("emit", f, timeout=120)
            if code != 0 or not classify(ctx, src, code, err, "gocalls " + pkg):
                break
            g = f.with_suffix(".go")
            g.write_text(go)
            r = subprocess.run([str(build_gocheck(ctx)), str(REPO / ctx.a.runtime), str(g)], capture_output=True, text=True)
            if r.returncode == 0:
                ctx.stats["go calls compiled"] += len(alive)
                break
            lines = {int(m.group(1)): m.group(2) for m in re.finditer(r"\.zepto:(\d+)(?::\d+)?: (.*)", r.stdout)}
            bad = {alive[(l - 3) // 5]: msg for l, msg in lines.items() if 0 <= (l - 3) // 5 < len(alive)}
            if not bad:
                ctx.report("ice", norm(r.stdout.split(": ", 2)[-1], True), src, r.stdout[:3000])
                break
            for i, msg in bad.items():
                one = program(pkg, calls, [i])
                ctx.report("ice", "go call: " + norm(msg, True), one, f"{calls[i]}\n{msg}")
            alive = [i for i in alive if i not in bad]


def bad_go(ctx, exprs):
    """The first Go error for a program that prints exprs, or ""."""
    src = "fn main() {\n" + "".join(f'    try {{ print({z}) }} catch e {{ print("ERR") }}\n' for z in exprs) + "}\n"
    f = ctx.file(src)
    code, go, err = ctx.run("emit", f, timeout=120)
    if code != 0:
        return ""
    g = f.with_suffix(".go")
    g.write_text(go)
    r = subprocess.run([str(build_gocheck(ctx)), str(REPO / ctx.a.runtime), str(g)], capture_output=True, text=True)
    m = re.search(r"FAIL \S+: (.*)", r.stdout)
    return m.group(1) if m else ""


def bisect(alive, ok):
    """The items in alive that make ok() false, by halving."""
    if ok(alive):
        return []
    if len(alive) == 1:
        return list(alive)
    h = len(alive) // 2
    return bisect(alive[:h], ok) + bisect(alive[h:], ok)


# --- the corpus ---

def corpus(ctx):
    if ctx.a.quick:  # a fixed copy: new tests and a missing zepto-bench must not change the quick run
        files = sorted((HERE / "corpus").glob("*.zepto"))
        return [f.read_text() for f in files]
    files = [p for p in sorted(REPO.glob("tests/**/*.zepto")) if "fuzz" not in p.parts]  # not the findings
    files += sorted(REPO.glob("examples/*.zepto")) + [REPO / "tests/fmt/messy.txt"]
    bench = ctx.a.bench or os.environ.get("ZEPTO_BENCH")
    if not bench:
        for c in (REPO.parent / "zepto-bench/results", REPO.parent.parent / "zepto-bench/results"):
            if c.is_dir():
                bench = c
                break
    if bench and Path(bench).is_dir():
        files += sorted(p for p in Path(bench).rglob("*") if p.suffix in (".pith", ".zepto"))
    seen, out = set(), []
    for f in files:
        try:
            t = f.read_text()
        except (UnicodeDecodeError, OSError):
            continue
        if t not in seen and len(t) < 40000:
            seen.add(t)
            out.append(t)
    return out


def messy(src, r):
    """The same program with random indentation, spaces at the ends of lines, and comments."""
    out = []
    for i, line in enumerate(src.decode().split("\n")):
        if r.random() < 0.08:
            out.append(r.choice(["", "  "]) + f"# comment {i}")
        end = f"  # note {i}" if r.random() < 0.08 and line.strip() else ""
        out.append(r.choice(["", "\t", "   ", " " * 9]) + line.strip() + end + r.choice(["", "  ", "\t"]))
    return "\n".join(out).encode()


def round_(ctx, seed, sizes, only, jobs):
    t0 = time.time()
    if "mutate" in only or "fmt" in only:
        texts = ctx.corpus
        r = random.Random(f"mutate-{seed}")
        muts = [(f"mutant {seed}/{i}", mutate.mutate(r, r.choice(texts), texts)) for i in range(sizes["mutants"])]
    emitted = []
    if "mutate" in only:
        emitted += emit_many(ctx, muts, jobs)
    if "gen" in only:
        r = random.Random(f"gen-{seed}")
        progs = [(f"program {seed}/{i}", progen.program(r).encode()) for i in range(sizes["programs"])]
        ok = emit_many(ctx, progs, jobs)
        ctx.stats["generated programs"] += len(progs)
        ctx.stats["generated programs accepted"] += len(ok)
        accepted = {o for o, *_ in ok}
        for o, src in progs:
            if o not in accepted:
                code, _, err = ctx.run("check", ctx.file(src), timeout=60)
                if code == 1:
                    with open(ctx.out / "gen-refused.txt", "a") as fh:
                        fh.write(f"== {o}: {norm(err)}\n{err[:600]}\n")
        emitted += ok
    if emitted:
        bad = gocheck(ctx, emitted)
        if "gen" in only:
            run_programs(ctx, [e for e in ok if str(e[2].with_suffix(".go")) not in bad], sizes["runs"])
    if "fmt" in only:
        items = muts[:sizes["fmt"]]
        if "gen" in only:
            items += progs[:sizes["fmt"] // 4]
            r = random.Random(f"messy-{seed}")
            items += [(o + " re-indented", messy(src, r)) for o, src in progs[:sizes["fmt"] // 4]]
        fmt_check(ctx, items, jobs)
    if "pydiff" in only:
        pydiff(ctx, seed, sizes["exprs"])
    if "pyprog" in only:
        pyprog(ctx, seed, sizes["shorts"])
    if "gocalls" in only and not ctx.stats["rounds"]:  # the same every round
        gocalls_part(ctx)
    ctx.stats["rounds"] += 1
    if ctx.a.long:  # keep the disk use of a long run to one round's worth (~600 MB)
        shutil.rmtree(ctx.env["GOCACHE"], ignore_errors=True)
        for d in ctx.tmp.glob("f*"):
            shutil.rmtree(d, ignore_errors=True)
    print(f"round {seed}: {time.time() - t0:.1f} s", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("zepto")
    ap.add_argument("--quick", action="store_true", help="one small round, seed 1 (tests/run.sh)")
    ap.add_argument("--long", action="store_true", help="large rounds until --seconds are over")
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--rounds", type=int, default=None)
    ap.add_argument("--seconds", type=int, default=1800)
    ap.add_argument("--only", default="mutate,gen,fmt,pydiff,pyprog", help="also: gocalls (Go packages, slow)")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--mutants", type=int)
    ap.add_argument("--programs", type=int)
    ap.add_argument("--runs", type=int)
    ap.add_argument("--fmt", type=int)
    ap.add_argument("--exprs", type=int)
    ap.add_argument("--shorts", type=int, help="short programs compared with Python")
    ap.add_argument("--out", default=str(REPO / "build/fuzz-out"))
    ap.add_argument("--bench", help="folder with more programs to mutate (default: ../zepto-bench/results)")
    ap.add_argument("--runtime", default="runtime", help="runtime folder of the compiler, relative to the repository")
    ap.add_argument("--all-known", action="store_true", help="also generate what known findings are about")
    a = ap.parse_args()
    if a.all_known:
        exprgen.KNOWN_ON.update(exprgen.KNOWN)
    if a.quick:
        sizes = dict(mutants=500, programs=120, runs=4, fmt=250, exprs=2000, shorts=150)
        seed, rounds = 1 if a.seed is None else a.seed, a.rounds or 1
    elif a.long:
        sizes = dict(mutants=4000, programs=600, runs=20, fmt=1500, exprs=6000, shorts=600)
        seed, rounds = 1000 if a.seed is None else a.seed, a.rounds or 10**9
    else:
        sizes = dict(mutants=1000, programs=200, runs=6, fmt=400, exprs=3000, shorts=300)
        seed, rounds = 1 if a.seed is None else a.seed, a.rounds or 1
    for k in sizes:
        if getattr(a, k) is not None:
            sizes[k] = getattr(a, k)
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
    ctx = Ctx(a)
    ctx.out.mkdir(parents=True, exist_ok=True)
    only = set(a.only.split(","))
    if a.long and a.only == ap.get_default("only"):
        only.add("gocalls")
    ctx.corpus = corpus(ctx) if only & {"mutate", "fmt"} else []
    ctx.stats["corpus programs"] = len(ctx.corpus)
    t0 = time.time()
    try:
        for s in range(seed, seed + rounds):
            round_(ctx, s, sizes, only, a.jobs)
            if a.long and time.time() - t0 > a.seconds:
                break
    finally:
        ctx.cleanup()
    print(f"seeds {seed}..{seed + ctx.stats['rounds'] - 1}, {time.time() - t0:.0f} s")
    for k, v in sorted(ctx.stats.items()):
        print(f"  {k}: {round(v, 1) if isinstance(v, float) else v}")
    new = 0
    for key, (kind, f, info, known) in sorted(ctx.found.items()):
        print(f"{'known ' + known if known else 'NEW'}: {key}\n    {f}")
        new += known is None
    print(f"{len(ctx.found)} different findings, {new} not in tests/fuzz/known.txt")
    sys.exit(1 if new else 0)


if __name__ == "__main__":
    main()
