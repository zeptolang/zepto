"""The generator written in Zepto (zc emit-ir) against the one in Go (zepto build --native --emit-ir), see diff.sh.

usage: diff.py ZEPTO ZC [--bench DIR] [--random N] [--seed S] [--sample K] [--jobs J] [--keep DIR] [--only SET] [--bin 1]

With --bin 1, for a program built, also the executables of `zc build` and `zepto build --native`, for both targets.

The unit is one program. For each: the Go generator writes the text of the module (exit 0), or refuses
the program (exit 4, `native: ... is not supported yet`), or the checker refuses it (exit 1). zc must do
the same: the same bytes of text, or the same message and exit status. Web services, found by the tokens
of their source (`route` at the start of a line, a call of `serve`), are compared like every other program
and counted in the notes as "web: ...". Prints "SET: совпало N из M" per set, then the total;
"НЕПОЛНЫЙ ПРОГОН" when a set was missing or cut down. Exit status 1 on any difference, 3 when
everything matched but the run was incomplete, 0 otherwise."""
import concurrent.futures, importlib.util, os, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def zepto_files(d):  # the .zepto files of a folder as zepto finds them: no names that start with . or _
    for r, dirs, names in os.walk(d):
        dirs[:] = sorted(x for x in dirs if not x.startswith((".", "_")) and not os.path.islink(os.path.join(r, x)))
        for n in sorted(names):
            if n.endswith(".zepto") and not n.startswith((".", "_")) and not os.path.islink(os.path.join(r, n)):
                yield os.path.join(r, n)


def is_web(zepto, path):
    """A web service by the tokens of its source: `route` at the start of a line before a method or a call of `serve`
    (the words inside strings and comments do not count)."""
    for f in (zepto_files(path) if os.path.isdir(path) else [path]):
        out = subprocess.run([zepto, "emit", "--tokens", f], capture_output=True).stdout.decode("utf-8", "replace")
        toks = [l.split(" ", 5) for l in out.split("\n") if l and not l.startswith((" ", "comment", "error"))]
        for i, t in enumerate(toks):
            if len(t) < 6 or t[0] != "ident":
                continue
            nxt = toks[i + 1][0] if i + 1 < len(toks) else ""
            if t[5] == '"route"' and (i == 0 or toks[i - 1][0] == "nl") and nxt in ("ident", "str"):  # route GET "/x", not route(c, r) or route: bool
                return True
            if t[5] == '"serve"' and i + 1 < len(toks) and len(toks[i + 1]) == 6 and toks[i + 1][5] == '"("':
                return True
    return False


def main():
    a = sys.argv[1:]
    if len(a) < 2:
        sys.exit(__doc__)
    zepto, zc = (os.path.abspath(x) for x in a[:2])
    bench, nrand, seed, sample, jobs, keep, only, bins, part = None, 3000, "1", None, 3, None, None, False, None
    i = 2
    while i < len(a):
        if a[i] == "--bench": bench = a[i + 1]
        elif a[i] == "--random": nrand = int(a[i + 1])
        elif a[i] == "--seed": seed = a[i + 1]
        elif a[i] == "--sample": sample = int(a[i + 1])
        elif a[i] == "--jobs": jobs = int(a[i + 1])
        elif a[i] == "--keep": keep = os.path.abspath(a[i + 1])
        elif a[i] == "--only": only = a[i + 1]
        elif a[i] == "--bin": bins = a[i + 1] == "1"
        elif a[i] == "--part":  # K/N: the programs whose number in their set, counted from 0, is K modulo N
            part = [int(x) for x in a[i + 1].split("/")]
            if len(part) != 2 or part[1] < 1 or not 0 <= part[0] < part[1]: sys.exit(f"--part K/N needs 0 <= K < N, not {a[i + 1]}")
        else: sys.exit(__doc__)
        i += 2
    sys.argv = [sys.argv[0]]
    zdiff = load("zdiff", os.path.join(root, "tests", "native", "diff.py"))
    zrand = load("zrand", os.path.join(root, "tests", "native", "rand.py"))
    incomplete = []
    sets = []  # (name, [(label, kind, source)]); kind: "path" or "text"
    corpus = zdiff.programs(os.path.join(root, "tests"), True) + zdiff.programs(os.path.join(root, "examples"), True)
    corpus += sorted(os.path.join(root, "tests", "native", "web", f) for f in os.listdir(os.path.join(root, "tests", "native", "web")) if f.endswith(".zepto"))  # overflow/ is a folder program of the corpus
    cases = sorted(os.path.join(here, "_cases", f) for f in os.listdir(os.path.join(here, "_cases")) if f.endswith(".zepto"))
    sets.append(("selfgen cases", [(os.path.relpath(p, root), "path", p) for p in cases]))
    sets.append(("tests+examples", [(os.path.relpath(p, root), "path", p) for p in corpus]))
    zc_src = os.path.join(root, "build", "zc-src")
    own = [os.path.join(root, "self"), os.path.join(root, "selfnative")] + ([zc_src] if os.path.isdir(zc_src) else [])
    sets.append(("self+selfnative+zc", [(os.path.relpath(p, root), "path", p) for p in own]))
    if bench and os.path.isdir(bench):
        sets.append(("models", [(os.path.relpath(p, bench), "path", p) for p in zdiff.programs(bench, True)]))
    else:
        incomplete.append("no programs of models (--bench)")
    sets.append((f"random(seed {seed})", [(f"seed {seed} program {k}", "text", zrand.program(seed, k, "")) for k in range(nrand)]))
    if nrand < 3000:
        incomplete.append(f"only {nrand} random programs")
    if only:
        sets = [s for s in sets if s[0].startswith(only)]
        incomplete.append(f"only the set {only}")
    if sample:
        sets = [(n, items[::max(1, len(items) // sample)]) for n, items in sets]
        incomplete.append(f"a sample of about {sample} per set")
    if part:
        sets = [(n, items[part[0]::part[1]]) for n, items in sets]
        incomplete.append(f"part {part[0]}/{part[1]}")
        print(f"part {part[0]}/{part[1]}: programs " + ", ".join(f"{n} {len(items)}" for n, items in sets), flush=True)
    if keep:
        os.makedirs(keep, exist_ok=True)

    def one(item):
        res, detail = one0(item)
        if res == "same" and item[1] == "path" and is_web(zepto, item[2]):
            detail = "web: " + detail
        return res, detail

    def one0(item):
        label, kind, src = item
        with tempfile.TemporaryDirectory() as t:
            if kind == "text":
                path = os.path.join(t, "p.zepto")
                open(path, "w").write(src)
            elif src.endswith(".pith"):
                path = os.path.join(t, "p.zepto")
                shutil.copyfile(src, path)
            else:
                path = src
            ga, gb, out = os.path.join(t, "a.ir"), os.path.join(t, "b.ir"), os.path.join(t, "a.out")
            env = dict(os.environ, ZEPTO_TARGET="linux/arm64")
            try:
                r = subprocess.run([zepto, "build", "--native", "--emit-ir", ga, "-o", out, path], env=env, capture_output=True, timeout=600)
                s = subprocess.run([zc, "emit-ir", path, "-o", gb], env=env, capture_output=True, timeout=600)
            except subprocess.TimeoutExpired:
                return "different", "timeout"
            if s.returncode == 4 and b"`import go`" in s.stderr:
                return "import go", ""
            if r.returncode == 0:
                if s.returncode != 0:
                    detail = f"zc exit {s.returncode}: " + s.stderr.decode(errors="replace").strip()[:300]
                else:
                    x, y = open(ga, "rb").read(), open(gb, "rb").read()
                    if x == y and not bins:
                        return "same", "built"
                    if x == y:  # and the executables of both, for both targets
                        for target in ["linux/arm64", "darwin/arm64"]:
                            e2 = dict(os.environ, ZEPTO_TARGET=target)
                            ea, eb = os.path.join(t, "a.bin"), os.path.join(t, "b.bin")
                            r2 = subprocess.run([zepto, "build", "--native", "-o", ea, path], env=e2, capture_output=True, timeout=600)
                            s2 = subprocess.run([zc, "build", path, "-o", eb, "--target", target], env=e2, capture_output=True, timeout=600)
                            if r2.returncode != 0 or s2.returncode != 0 or open(ea, "rb").read() != open(eb, "rb").read():
                                return "different", f"executables for {target} differ (exit {r2.returncode}, {s2.returncode}) " + s2.stderr.decode(errors="replace")[:200]
                        return "same", "built, executables the same"
                    xl, yl = x.split(b"\n"), y.split(b"\n")
                    at = next((n for n in range(min(len(xl), len(yl))) if xl[n] != yl[n]), min(len(xl), len(yl)))
                    detail = f"text differs at line {at + 1}: go {xl[at][:120] if at < len(xl) else b'(end)'} / zc {yl[at][:120] if at < len(yl) else b'(end)'}"
            else:
                why = {1: "refused by the checker", 4: "unsupported"}.get(r.returncode, f"exit {r.returncode}")
                if s.returncode == r.returncode and s.stderr == r.stderr:
                    return "same", why
                detail = f"go exit {r.returncode} {r.stderr.decode(errors='replace').strip()[:200]!r} / zc exit {s.returncode} {s.stderr.decode(errors='replace').strip()[:200]!r}"
            if keep:
                base = os.path.join(keep, f"{len(os.listdir(keep))}")
                shutil.copyfile(path, base + ".zepto") if os.path.isfile(path) else None
                if os.path.exists(ga): shutil.copyfile(ga, base + ".go.ir")
                if os.path.exists(gb): shutil.copyfile(gb, base + ".zc.ir")
            return "different", detail

    total_same = total = 0
    web_total = go_total = 0
    bad = False
    for name, items in sets:
        count = {"same": 0, "different": 0, "import go": 0}
        why = {}
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            for item, (res, detail) in zip(items, pool.map(one, items)):
                count[res] += 1
                if res == "same":
                    why[detail] = why.get(detail, 0) + 1
                elif res == "different":
                    bad = True
                    print(f"DIFFERENT {item[0]}: {detail}", flush=True)
        m = count["same"] + count["different"]
        total_same += count["same"]
        total += m
        web_total += sum(v for k, v in why.items() if k.startswith("web: "))
        go_total += count["import go"]
        notes = ", ".join(f"{k} {v}" for k, v in sorted(why.items()))
        print(f"{name}: совпало {count['same']} из {m} ({notes}); import go, не сравнивается: {count['import go']}", flush=True)
    # the command line of zc itself (cli.py)
    with tempfile.TemporaryDirectory() as t:
        cli = load("cli", os.path.join(here, "cli.py"))
        n, failures = cli.check(zepto, zc, t)
        for f in failures:
            bad = True
            print(f"DIFFERENT {f}", flush=True)
        print(f"zc command line: совпало {n} из {n + len(failures)}", flush=True)
        total_same += n
        total += n + len(failures)
    print(f"всего: совпало {total_same} из {total}; из них веб-сервисов: {web_total}; import go, не сравнивается: {go_total}")
    if incomplete:
        print("НЕПОЛНЫЙ ПРОГОН: " + "; ".join(incomplete))
    if bad:
        print("SELFGEN DIFF FAILED")
        sys.exit(1)
    if incomplete:
        sys.exit(3)
    print("SELFGEN DIFF OK")


main()
