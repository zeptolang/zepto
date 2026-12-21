#!/usr/bin/env python3
"""Builds programs several ways and compares what they do, byte for byte: stdout, stderr (with the `at` lines), exit status.

usage: zrun.py ZC WORKDIR SEED0 COUNT [K] [--files FILE...] [--variants own0,ll,lto] [--jobs J] [--no-ref]
       zrun.py --side ZEPTO SUFFIX WORKDIR NAME...      (inside the Linux container: builds with ZEPTO, runs, writes NAME.ref.json)

  own    zc build (the baseline)          own0   the same with ZEPTO_NATIVE_OPT=0
  ll     ll.sh with LTO=0                 lto    ll.sh as it builds by default
  sN     ll.sh with LTO=0 and a collection at every Nth allocation (s7, s50)        chk    ll.sh with CHECK=1
  lin-own, lin-lto    built for Linux, run in the container
  ref    the frozen zepto-026 (Go), in the container; its `at` lines are compared too, but counted apart
A program file of zgen.py runs once without arguments and once for each of its programs alone. With --files, FILE.zepto
runs with each FILE.args line (or none) and FILE.in. The folder WORKDIR keeps everything that differs."""
import cap  # first: the memory limit on a Mac
import concurrent.futures as cf, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TIMEOUT = 40


def run(exe, args, inp, cwd=None):
    env = {"PATH": "/usr/bin:/bin", "HOME": "/tmp"}
    for t in (TIMEOUT, 4 * TIMEOUT):  # a second try: on a loaded machine a program may not get to run at all
        try: p = subprocess.run([exe] + args, input=inp, capture_output=True, timeout=t, env=env, cwd=cwd); break
        except subprocess.TimeoutExpired: pass
    else: return ["timeout", "", 0]
    return [p.stdout.decode("latin-1"), p.stderr.decode("latin-1"), p.returncode]


def cases(base):
    try: inp = open(base + ".in", "rb").read()
    except OSError: inp = b""
    if os.path.exists(base + ".args"): return [(l.split(), inp) for l in open(base + ".args").read().split("\n")]
    return [([], inp)]


def side(zepto, work, names, suffix="ref"):
    def one(n):
        base = os.path.join(work, n)
        if zepto == "-": p = None  # built already
        else: p = subprocess.run([zepto, "build", base + ".zepto", "-o", base + "." + suffix], capture_output=True)
        if p and p.returncode: res = {"build": (p.stdout + p.stderr).decode("latin-1")}
        else: res = {"runs": [run(base + "." + suffix, a, i) for a, i in cases(base)]}
        json.dump(res, open(base + "." + suffix + ".json", "w"))
        if os.path.exists(base + "." + suffix): os.remove(base + "." + suffix)
    with cf.ThreadPoolExecutor(5) as ex: list(ex.map(one, names))


def build(zc, base, v):
    out = f"{base}.{v}"
    env = dict(os.environ, ZEPTO_RT=ROOT + "/native/rt/rt_arm64.elf")
    if v in ("own", "own0", "lin-own"):
        if v == "own0": env["ZEPTO_NATIVE_OPT"] = "0"
        cmd = [zc, "build", base + ".zepto", "-o", out] + (["--target", "linux/arm64"] if v == "lin-own" else [])
    else:
        env.update(RT=ROOT + "/build/rt", LTO="1" if v.endswith("lto") else "0")
        if v == "lin-lto": env["TARGET"] = "linux/arm64"
        if v == "chk": env["CHECK"] = "1"
        if re.fullmatch(r"s\d+", v): env.update(STRESS=v[1:], RT=ROOT + "/build/rt-" + v)
        cmd = ["sh", ROOT + "/native/release_test/ll.sh", zc, base + ".zepto", out]
    p = subprocess.run(cmd, capture_output=True, env=env)
    return out if p.returncode == 0 else None, (p.stdout + p.stderr).decode("latin-1")


OVER = re.compile(r"\.\.\. \d+ more calls")  # how deep the stack goes depends on the frames
AT = re.compile(r"^    (at |\.\.\. ).*\n?", re.M)


def main():
    a = sys.argv[1:]
    if a[0] == "--side": return side(a[1], a[3], a[4:], a[2])
    files, variants, jobs, ref = [], ["ll", "lto"], 6, True
    if "--files" in a: i = a.index("--files"); files = [x for x in a[i + 1:] if not x.startswith("--")]; a = a[:i] + [x for x in a[i + 1:] if x.startswith("--")]
    pos = []
    for x in a:
        if x.startswith("--variants="): variants = [v for v in x[11:].split(",") if v]
        elif x.startswith("--jobs="): jobs = int(x[7:])
        elif x == "--no-ref": ref = False
        else: pos.append(x)
    zc, work = os.path.abspath(pos[0]), os.path.abspath(pos[1])
    os.makedirs(work, exist_ok=True)
    names = []
    if files:
        for f in files:
            n = os.path.basename(f)[:-6]
            for e in (".zepto", ".in", ".args"):
                if os.path.exists(f[:-6] + e) and os.path.abspath(f[:-6] + e) != f"{work}/{n}{e}": open(f"{work}/{n}{e}", "wb").write(open(f[:-6] + e, "rb").read())
            names.append(n)
    else:
        k = int(pos[4]) if len(pos) > 4 else 25
        for s in range(int(pos[2]), int(pos[2]) + int(pos[3])):
            os.makedirs(work, exist_ok=True)
            n = f"g{s}"
            open(f"{work}/{n}.zepto", "w", encoding="utf-8").write(subprocess.run([sys.executable, HERE + "/zgen.py", str(s), str(k)], capture_output=True, check=True).stdout.decode("utf-8"))
            open(f"{work}/{n}.args", "w").write("\n".join([""] + [str(i) for i in range(k)]))
            names.append(n)
    t0 = time.time()
    refs = None
    if ref:
        wt = os.path.dirname(ROOT)
        refs = subprocess.Popen([wt + "/bin/heavy", "python3", HERE + "/zrun.py", "--side", os.path.dirname(wt) + "/zepto/build/zepto-026", "ref", work] + names)
    count = {"programs": 0, "refused": 0, "runs": 0, "bad": 0, "ref runs": 0, "ref bad": 0, "ref at": 0, "ref order": 0, "ref refused": 0, "timeouts": 0}
    owns = {}

    def one(n):
        base = f"{work}/{n}"
        exe, msg = build(zc, base, "own")
        if not exe: return n, None, msg, []
        cs = cases(base)
        own = [run(exe, x, i) for x, i in cs]
        bad = []
        for v in variants:
            e, msg = build(zc, base, v)
            if not e: bad.append((v, "build", msg[:2000])); continue
            if v.startswith("lin"):
                subprocess.run([os.path.dirname(ROOT) + "/bin/dx", "python3", HERE + "/zrun.py", "--side", "-", v, work, n], check=True)
                res = json.load(open(f"{base}.{v}.json"))["runs"]; os.remove(f"{base}.{v}.json")
            for k, ((x, i), o) in enumerate(zip(cs, own)):
                g = res[k] if v.startswith("lin") else run(e, x, i)
                if "timeout" in (g[0], o[0]): bad.append((v, x, "timeout own=%s %s=%s" % (o[0][:20], v, g[0][:20]))) if g[0] != o[0] else None; continue
                if [OVER.sub("", q) if isinstance(q, str) else q for q in g] != [OVER.sub("", q) if isinstance(q, str) else q for q in o]: bad.append((v, x, first(o, g)))
        if not bad:
            for e in ["own"] + variants:
                for t in ("", ".ll", ".o", ".native", ".first", ".lto.o", ".lines", ".table"):
                    if t != "" or not files:
                        try: os.remove(f"{base}.{e}{t}")
                        except OSError: pass
        return n, own, "", bad

    with cf.ThreadPoolExecutor(jobs) as ex:
        for n, own, msg, bad in ex.map(one, names):
            if own is None: count["refused"] += 1; print("REFUSED", n, msg[:300].replace("\n", " / ")); continue
            count["programs"] += 1; count["runs"] += len(own) * len(variants); owns[n] = own
            count["timeouts"] += sum(o[0] == "timeout" for o in own)
            for b in bad: count["bad"] += 1; print("DIFFERS", n, *b, flush=True)
    if refs:
        refs.wait()
        for n, own in owns.items():
            r = json.load(open(f"{work}/{n}.ref.json"))
            if "build" in r: count["ref refused"] += 1; print("REF REFUSED", n, r["build"][:300].replace("\n", " / ")); continue
            for (x, _), o, g in zip(cases(f"{work}/{n}"), own, r["runs"]):
                count["ref runs"] += 1
                if "timeout" in (o[0], g[0]): continue
                if order(o, g): count["ref order"] += 1
                elif (o[0], AT.sub("", o[1]), o[2]) != (g[0], AT.sub("", g[1]), g[2]): count["ref bad"] += 1; print("REF DIFFERS", n, x, first(g, o), flush=True)
                elif OVER.sub("", o[1]) != OVER.sub("", g[1]): count["ref at"] += 1; print("REF AT", n, x, first(g, o), flush=True) if count["ref at"] <= 5 else None
    print(json.dumps(count), "%.0f s, load %.1f" % (time.time() - t0, os.getloadavg()[0]))
    print("ZRUN OK" if not (count["bad"] or count["ref bad"]) else "ZRUN DIFFERENCES")


ERR = re.compile("overflow|out of range|division by zero|not in the|is none|negative|does not fit|invalid number|exactly one|empty|not a|no such|shift|character|bytes")


def order(o, g):
    """KNOWN-ISSUES.md: when both sides of an operation fail, the Go reference sometimes names the right one. Only lines
    that are errors in both may differ then, and nothing else."""
    a, b = o[0].split("\n") + AT.sub("", o[1]).split("\n"), g[0].split("\n") + AT.sub("", g[1]).split("\n")
    d = [(x, y) for x, y in zip(a, b) if x != y]
    return bool(d) and len(a) == len(b) and o[2] == g[2] and all(ERR.search(x) and ERR.search(y) for x, y in d)


def first(a, b):
    if a[2] != b[2]: return f"exit {a[2]} / {b[2]}: {a[1][-200:]!r} / {b[1][-200:]!r}"
    for x, y in ((a[0], b[0]), (a[1], b[1])):
        if x != y:
            for i, (p, q) in enumerate(zip(x.split("\n") + [None], y.split("\n") + [None])):
                if p != q: return f"line {i + 1}: {p!r:.300} / {q!r:.300}"
    return "?"


main()
