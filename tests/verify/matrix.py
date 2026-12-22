#!/usr/bin/env python3
"""Every operator, built-in, method and format with every type, literal and variable, compared between the builds.
usage: matrix.py ZC REF WORKDIR [ops|chain|calls|calls2|index|methods|formats|forms|aug, or one part: ops:19]
The expressions that both checkers accept (REF: zepto-026, in the container; the two must refuse the same ones with the same
words) are put into programs of 400 lines each, every line in its own try. Then own, ll, lto and REF run them."""
import cap  # first: the memory limit on a Mac
import concurrent.futures as cf, itertools, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT = os.path.dirname(os.path.dirname(HERE)); DX = os.path.dirname(ROOT) + "/bin/dx"
PRE = '''enum Color { Red, Green }
enum Shape { Dot, Circ(r: float), Pair(a: int, b: str) }
struct P { x: int = 1, s: str = "p" }
fn twice(x: int) -> int { return x * 2 }
'''
VARS = '''    let i = 7; let n = -3; let g = big(9); let f = 2.5; let b = true; let s = "ab"; let e = ""; let xs = [3, 1, 2]; let ss = ["b", "a"]; let fs = [1.5, 0.5]; let m = {"a": 1, "b": 2}; let mi = {1: "x"}
    let st = {1, 2}; let t = (1, "a"); let oi: int? = 4; let on: int? = none; let os: str? = "q"; let c = Red; let sh = Circ(1.5); let p = P(); let fn1 = twice; let h = html"<b>{s}</b>"; let em: [int] = []; let xx = [[1], [2, 3]]; let bs = [true, false]; let gs = [big(3), big(1)]
    if i > 100 { oi = none; on = 1; os = none; i = 0; n = 0; g = big(0); f = 0.0; b = false; s = "?"; c = Green; sh = Dot; h = html"" }
'''
VS = "i n g f b s e xs ss fs m mi st t oi on os c sh p fn1 h em xx bs gs".split()
LIT = ["7", "0", "-3", "2", "big(9)", "2.5", "true", '"ab"', '""', "[3, 1, 2]", '["b", "a"]', '{"a": 1}', "{1, 2}", '(1, "a")', "none", "Red", "Circ(1.5)", 'html"<i>"', "twice", "x => x"]
SMALL = ["i", "n", "g", "f", "b", "s", "xs", "ss", "m", "st", "t", "on", "c", "h", "2", '"a"', "2.5", "[1]"]
BIN = "+ - * / // % ** == != < <= > >= and or in % & | ^ << >> ??".split() + ["not in"]
AUG = "+= -= *= /= //= %= **= &= |= ^= <<= >>=".split()
ONE = "len range enumerate sorted reversed min max sum any all abs round ord chr list set str int float big bool parse_int parse_float sqrt floor ceil sin cos exp log isqrt wrap64 to_json bytes zip print".split()
TWO = "min max divmod pow gcd trunc_div trunc_mod atan2 zip range round int".split()
METH0 = "split strip lstrip rstrip splitlines upper lower isdigit isalpha isalnum isspace isupper islower capitalize title bytes pop reverse copy clear sort keys values items len".split()
METH1 = "split strip join find rfind count startswith endswith removeprefix removesuffix ljust rjust center zfill append extend pop remove index get setdefault update add discard insert partition".split()
SPECS = ["", "d", ">8", "<8", "^8", "05", "05d", "+", "+d", ",", "x", "X", "b", "o", "c", "s", ".2f", ".0f", ".3", "e", ".2e", "g", "%", ".1%", "*^9", "08.2f", "_", " d", "10s", ".1s", ",.2f", "#x", "=+6", "n"]


def exprs(kind):
    A = VS + LIT
    if kind == "ops": yield from (f"{a} {o} {b}" for a in A for b in A for o in BIN)
    if kind == "chain": yield from (f"{a} {o} {b} {q} {c}" for a in SMALL for b in SMALL for c in ("i", "2", "f", "s", "xs", '"a"') for o, q in (("+", "+"), ("*", "*"), ("+", "*"), ("*", "+"), ("<", "<="), ("//", "%"), ("-", "//"), ("==", "=="), ("and", "or")))
    if kind == "calls": yield from (f"{f}({a})" for f in ONE for a in A); yield from (f"{o}({a})" for o in ("-", "not ", "~", "+") for a in A); yield from (f"{a}!" for a in VS); yield from (f"[x for x in {a}]" for a in A); yield from (f"{f}({a}, {k})" for f in ("sorted", "min", "max") for a in A for k in ("key=x => x", "key=x => -x", "key=x => str(x)", "reverse=true", "key=len", "key=twice")); yield from (f"map({a}, {b})" for a in ("twice", "str", "len", "x => x") for b in A)
    if kind == "calls2": yield from (f"{f}({a}, {b})" for f in TWO for a in A for b in A)
    if kind == "index": yield from (x for a in VS for b in SMALL + ["0", "-1", "5", "-9"] for x in (f"{a}[{b}]", f"{a}[{b}:]", f"{a}[:{b}]", f"{a}[{b}:2]", f"{a}[::{b}]", f"({a})[{b}] == s[0]")); yield from (f"{l}[{b}]" for l in LIT for b in ("0", "i", "-1", '"a"'))
    if kind == "methods": yield from (f"{a}.{m}()" for a in VS + LIT[7:14] for m in METH0); yield from (f"{a}.{m}({b})" for a in VS for m in METH1 for b in SMALL); yield from (f"s.replace({a}, {b})" for a in SMALL for b in SMALL); yield from (f"{a}.{m}({b}, {c})" for a in ("s", "xs", "ss", "m", "mi") for m in ("find", "get", "pop", "insert", "setdefault", "ljust", "count") for b in SMALL for c in ("i", "2", '"a"', "0"))
    if kind == "formats": yield from (f'f"{{{a}:{q}}}"' for a in VS + ["0", "-0.0", "123456789", "inf", "1e300", "big(2) ** 90", "chr(233)"] for q in SPECS); yield from (f'f"{{{a}}}" + str({a})' for a in VS)
    if kind == "forms": yield from (x for a in A for b in SMALL for x in (f"if b {{ {a} }} else {{ {b} }}", f"[{a}, {b}]", f"{{{a}: {b}}}", f"({a}, {b}) == ({b}, {a})", f"({a}, {b}) < ({a}, {b})", f"[{a}] + [{b}]", f"{{{a}, {b}}}", f"{a} in [{b}]", f"{a} ?? {b}", f"match {a} {{ {b} => 1, _ => 2 }}", f"[{a}] * {b}", f"{b} * [{a}]"))
    if kind == "aug": yield from (f"{a} {o} {b}" for a in VS + ["xs[0]", "fs[0]", "ss[0]", 'm["a"]', "mi[1]", "p.x", "p.s", "xx[0]", "gs[0]"] for o in AUG + ["="] for b in A)


KINDS = "ops chain calls calls2 index methods formats forms aug".split()


def main():
    zc, ref, work = (os.path.abspath(x) for x in sys.argv[1:4]); kinds = sys.argv[4:] or KINDS
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ, ZEPTO_RT=ROOT + "/native/rt/rt_arm64.elf")
    total = bad = 0

    def write(path, es, aug):
        lines = [PRE.rstrip("\n")]; where = {}
        for k in range(0, len(es), 60):
            lines.append(f"fn t{k // 60}(only: int) {{"); 
            for j, e in enumerate(es[k:k + 60]):
                lines.append(f"    if only == {k + j} or only < 0 {{"); lines += VARS.rstrip("\n").split("\n")
                lines.append(f'        try {{ {e}; print({k + j}, {e.split(" ")[0]}) }} catch er {{ print({k + j}, "ERR", er) }}' if aug else f'        try {{ print({k + j}, {e}) }} catch er {{ print({k + j}, "ERR", er) }}')
                where[len(lines)] = k + j
                lines.append("    }")
            lines.append("}")
        lines.append("fn main() {\n    let only = if len(args()) > 0 { int(args()[0]) } else { -1 }")
        lines += [f"    t{k}(only)" for k in range((len(es) + 59) // 60)] + ["}"]
        # the enum helpers and VARS count as several lines: number the lines again
        text = "\n".join(lines) + "\n"; where = {}
        n = 0
        for no, l in enumerate(text.split("\n"), 1):
            if l.startswith("        try { "): where[no] = n; n += 1
        open(path, "w").write(text)
        return where

    def errors(cmd, path):
        p = subprocess.run(cmd + ["check", "--json", path], capture_output=True, env=env)
        try: return [(x["line"], x["message"], x["help"], x["severity"]) for x in json.loads(p.stdout or b"[]")]
        except ValueError: return [(0, "CRASH %d %s" % (p.returncode, (p.stdout + p.stderr)[-300:]), "", "error")]

    def one(job):
        kind, no, es = job; aug = kind == "aug"; path = f"{work}/{kind}{no}.zepto"; out = []; n0 = len(es)
        for turn in range(30):
            where = write(path, es, aug)
            a, b = errors([zc], path), errors([DX, ref], path)
            if a != b:
                d = [x for x in a + b if (x in a) != (x in b)][:3]
                out.append(f"CHECK {kind}{no}: zc and the reference say different things: " + "; ".join(f"{es[where[x[0]]] if x[0] in where else '?'} -> {x[1][:120]} ({'zc' if x in a else 'ref'})" for x in d))
            lines = {x[0] for x in a + b if x[3] == "error"}
            drop = {where[l] for l in lines if l in where}
            if not drop: break
            es = [e for k, e in enumerate(es) if k not in drop]
        if lines: return n0, len(es), out + [f"STUCK {kind}{no}: {(a + b)[0]}"]
        if not es: return n0, 0, out
        plus = [e for e in es if re.fullmatch(r'(h|html"<i>") \+=? (h|html"<i>").*', e)]
        if plus:  # not built by zc of 21 Dec: named apart, so that the others still run
            write(path, plus, aug); p = subprocess.run([zc, "build", path, "-o", path[:-6] + ".own"], capture_output=True, env=env)
            if p.returncode: out.append(f"BUILD {plus[0]} and {len(plus) - 1} more: {(p.stdout + p.stderr).decode()[-200:]}"); es = [e for e in es if e not in plus]; write(path, es, aug)
        built = {}
        for v in ("own", "ll", "lto", "ref"):
            o = f"{path[:-6]}.{v}"
            if v == "own": c = [zc, "build", path, "-o", o]
            elif v == "ref": c = [DX, ref, "build", path, "-o", o]
            else: c = ["sh", ROOT + "/native/release_test/ll.sh", zc, path, o]
            p = subprocess.run(c, capture_output=True, env=dict(env, RT=ROOT + "/build/rt", LTO="1" if v == "lto" else "0"))
            if p.returncode: out.append(f"BUILD {kind}{no} {v}: {(p.stdout + p.stderr).decode(errors='replace')[-300:]}"); continue
            built[v] = o
        def results(v):
            o = built[v]; res = {}; cmd = ([DX] if v == "ref" else []) + [o]
            p = subprocess.run(cmd, capture_output=True, timeout=300)
            cur = None
            for l in p.stdout.decode(errors="replace").split("\n"):
                q = l.split(" ", 1)
                if q[0].isdigit() and int(q[0]) == (0 if cur is None else cur + 1): cur = int(q[0]); res[cur] = l
                elif cur is not None: res[cur] += "\n" + l
            if p.returncode:  # one of them stops the program: each alone
                res = {}
                for k in range(len(es)):
                    p = subprocess.run(cmd + [str(k)], capture_output=True, timeout=60); res[k] = p.stdout.decode(errors="replace").rstrip("\n") + (f" STOPPED {p.returncode} {p.stderr[-80:]!r}" if p.returncode else "")
            return {k: x.rstrip("\n") for k, x in res.items()}
        r = {v: results(v) for v in built}
        base = "ref" if "ref" in r else "own"
        for k, e in enumerate(es):
            w = r[base].get(k)
            for v in r:
                if r[v].get(k) != w: out.append(f"DIFFERS {v}: {e}\n    {v}: {(r[v].get(k) or 'nothing')[:200]!r}\n    {base}: {(w or 'nothing')[:200]!r}")
        if not out:
            for q in os.listdir(work):
                if q.startswith(f"{kind}{no}."): os.remove(f"{work}/{q}")
        return n0, len(es), out

    jobs = []
    for k in kinds:
        k, _, only = k.partition(":")  # ops:19 is one part of ops
        es = list(dict.fromkeys(exprs(k))); step = 2400 if k != "formats" else 500
        jobs += [(k, i // step, es[i:i + step]) for i in range(0, len(es), step) if only in ("", str(i // step))]
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as ex:
        ran = 0
        for j, (n, k, out) in zip(jobs, ex.map(one, jobs)):
            total += n; ran += k; bad += len(out)
            for l in out: print(l, flush=True)
            print(f"{j[0]}{j[1]}: {n} expressions, {k} accepted and run, {len(out)} findings", flush=True)
    print(f"{total} expressions, {ran} run in 4 builds, {bad} findings"); print("MATRIX OK" if not bad else "MATRIX DIFFERENCES")


main()
