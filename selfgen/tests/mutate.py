"""Mutation test of the compiler in Zepto: does the comparison notice a wrong change of selfgen/ or selfnative/?

usage: mutate.py ZEPTO PART N [--seed S] [--models K] [--random R] [--jobs J] [--only ID,ID] [--log FILE]

PART is selfgen or selfnative. N mutants of the files of PART, as evenly over the files as there are
places: one change per copy of the sources (an operator replaced, a constant +1, the first two arguments
of a call swapped, the branch of an `if`/`elif` or one arm of a `match` taken away, an offset `8 * x`
moved by a word, one call that stands alone left out). Each mutant is put together with the rest of
the compiler (as selfgen/build.sh does) and built with `zepto build --native`; then, program by program
of a sample, its result is compared with that of the Go generator, which is computed once:
- selfgen: `zc emit-ir` against `zepto build --native --emit-ir` (the text, or the same refusal);
- selfnative: `zc link` of the Go generator's text against the executable of `zepto build --native`,
  for Linux and for macOS.
A mutant is caught when zc is not built, or a program differs (also by a crash or a timeout). The
sample: selfgen/tests/_cases, tests/ and examples/, K programs of models (zepto-bench/results), R random
programs of tests/native/rand.py. Prints one line per mutant and a table per file; --only reruns some
(their IDs are stable for the same seed), --log keeps the lines."""
import concurrent.futures, importlib.util, os, random, re, shutil, subprocess, sys, tempfile, threading

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))

OPS = [(" + ", " - "), (" - ", " + "), (" == ", " != "), (" != ", " == "), (" < ", " <= "), (" <= ", " < "),
       (" > ", " >= "), (" >= ", " > "), (" and ", " or "), (" or ", " and "), (" * ", " + ")]


def code_mask(line):
    """The part of the line before a comment, and the spans of its string literals."""
    spans, i, n = [], 0, len(line)
    while i < n:
        c = line[i]
        if c == "#":
            return line[:i], spans
        if c == '"':
            j = i + 1
            while j < n and line[j] != '"':
                j += 2 if line[j] == "\\" else 1
            spans.append((i, j + 1))
            i = j + 1
            continue
        i += 1
    return line, spans


def outside(spans, a, b):
    return all(b <= s or a >= e for s, e in spans)


def sites(lines):
    """Every place of a mutation in a file: (line number, kind, new line)."""
    out = []
    for k, line in enumerate(lines):
        code, spans = code_mask(line)
        stripped = code.strip()
        if not stripped or stripped.startswith(("fn ", "struct ", "enum ", "let ", "#")) and not stripped.startswith("let "):
            pass
        for a, b in OPS:
            for m in re.finditer(re.escape(a), code):
                if outside(spans, m.start(), m.end()) and "->" not in code[max(0, m.start() - 1):m.end() + 1]:
                    out.append((k, "op", line[:m.start()] + b + line[m.end():]))
        for m in re.finditer(r"(?<![\w.])(\d+)(?![\w.])", code):
            if outside(spans, m.start(), m.end()):
                out.append((k, "const", line[:m.start()] + str(int(m.group(1)) + 1) + line[m.end():]))
        for m in re.finditer(r"\w\(([^(),\[\]{}\"]+), ([^(),\[\]{}\"]+)([,)])", code):
            if outside(spans, m.start(), m.end()) and m.group(1).strip() != m.group(2).strip():
                out.append((k, "args", line[:m.start(1)] + m.group(2) + ", " + m.group(1) + line[m.end(2):]))
        m = re.match(r"^(\s*(?:\} )?(?:el)?if )(.+)( \{.*)$", code)
        if m and outside(spans, m.start(2), m.end(2)):
            out.append((k, "branch", m.group(1) + "false" + m.group(3) + line[len(code):]))
        if re.match(r"^\s+[^\s#].* => [^{]*$", code) and not re.search(r"\b(let|return|fn)\b", code) and ") =>" not in code:
            out.append((k, "arm", ""))
        for m in re.finditer(r"8 \* (\w+)", code):
            if outside(spans, m.start(), m.end()):
                out.append((k, "offset", line[:m.start()] + f"8 * ({m.group(1)} + 1)" + line[m.end():]))
        if re.match(r"^\s+(?:[gs]\w*\.)?\w+(?:\.\w+)*\(.*\)\s*$", code) and not re.match(r"^\s+(return|let|if|elif|while|for|fail)\b", code):
            out.append((k, "skip", ""))
    return out


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    a = sys.argv[1:]
    if len(a) < 3:
        sys.exit(__doc__)
    zepto, part, n = os.path.abspath(a[0]), a[1], int(a[2])
    seed, models, nrand, jobs, only, log = "1", 60, 100, 3, None, None
    i = 3
    while i < len(a):
        if a[i] == "--seed": seed = a[i + 1]
        elif a[i] == "--models": models = int(a[i + 1])
        elif a[i] == "--random": nrand = int(a[i + 1])
        elif a[i] == "--jobs": jobs = int(a[i + 1])
        elif a[i] == "--only": only = set(a[i + 1].split(","))
        elif a[i] == "--log": log = open(a[i + 1], "a")
        else: sys.exit(__doc__)
        i += 2
    if part not in ("selfgen", "selfnative"):
        sys.exit(__doc__)
    sys.argv = [sys.argv[0]]
    zdiff = load("zdiff", os.path.join(root, "tests", "native", "diff.py"))
    zrand = load("zrand", os.path.join(root, "tests", "native", "rand.py"))
    rt = os.path.join(root, "native", "rt", "rt_arm64.elf")
    work = tempfile.mkdtemp(prefix="mutate-", dir=os.path.join(root, "build"))
    try:
        body(zepto, part, n, seed, models, nrand, jobs, only, log, zdiff, zrand, rt, work)
    finally:
        shutil.rmtree(work, ignore_errors=True)


def body(zepto, part, n, seed, models, nrand, jobs, only, log, zdiff, zrand, rt, work):
    base = os.path.join(work, "src")
    subprocess.run(["sh", os.path.join(root, "selfgen", "build.sh"), os.path.relpath(base, root)], cwd=root, check=True)

    # the sample, and the results of the Go generator
    progs = sorted(os.path.join(here, "_cases", f) for f in os.listdir(os.path.join(here, "_cases")) if f.endswith(".zepto"))
    progs += zdiff.programs(os.path.join(root, "tests"), True) + zdiff.programs(os.path.join(root, "examples"), True)
    bench = os.path.join(root, "..", "..", "zepto-bench", "results")
    if models and os.path.isdir(bench):
        ms = zdiff.programs(bench, True)
        progs += ms[::max(1, len(ms) // models)]
    rdir = os.path.join(work, "random")
    os.makedirs(rdir)
    for k in range(nrand):
        p = os.path.join(rdir, f"r{k}.zepto")
        open(p, "w").write(zrand.program("m" + seed, k, ""))
        progs.append(p)
    ref = []
    rdir2 = os.path.join(work, "ref")
    os.makedirs(rdir2)

    def reference(ip):
        # A mutant may write anywhere it is told to (swapped -o and PATH): every program is a read-only
        # copy in the work folder (a file with the other .zepto files next to it, for the hints), and so
        # are the texts and executables of the Go generator.
        k, p = ip
        home = os.path.join(rdir2, f"p{k}")
        os.makedirs(home)
        if os.path.isdir(p):
            q = os.path.join(home, os.path.basename(p))
            shutil.copytree(p, q)
        else:
            src = os.path.dirname(p)
            for f in os.listdir(src):
                if f.endswith(".zepto") and os.path.isfile(os.path.join(src, f)):
                    shutil.copyfile(os.path.join(src, f), os.path.join(home, f))
            q = os.path.join(home, os.path.basename(p)[:-5] + ".zepto" if p.endswith(".pith") else os.path.basename(p))
            if p.endswith(".pith"):
                shutil.copyfile(p, q)
        p = q
        for r, _, fs in os.walk(home):
            for f in fs:
                os.chmod(os.path.join(r, f), 0o444)
        out = {}
        for target in ["linux/arm64", "darwin/arm64"]:
            ir, exe = os.path.join(rdir2, f"{k}-{target[:5]}.ir"), os.path.join(rdir2, f"{k}-{target[:5]}.bin")
            r = subprocess.run([zepto, "build", "--native", "--emit-ir", ir, "-o", exe, p], env=dict(os.environ, ZEPTO_TARGET=target), capture_output=True, timeout=300)
            out[target] = (r.returncode, r.stderr, ir, exe)
        return (p, out)

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        ref = list(pool.map(reference, enumerate(progs)))
    for r, _, fs in os.walk(rdir2):
        for f in fs:
            os.chmod(os.path.join(r, f), 0o444)
    if part == "selfnative":
        ref = [x for x in ref if x[1]["linux/arm64"][0] == 0]

    def agrees(zc, d, p, out):
        """Whether the zc at d gives for program p what the Go generator gave (out)."""
        try:
            if part == "selfgen":
                code, err, ir, _ = out["linux/arm64"]
                mine = os.path.join(d, f"m{threading.get_ident()}.ir")
                s = subprocess.run([zc, "emit-ir", p, "-o", mine], env=dict(os.environ, ZEPTO_TARGET="linux/arm64"), capture_output=True, timeout=30)
                if code == 0:
                    same = s.returncode == 0 and os.path.exists(mine) and open(mine, "rb").read() == open(ir, "rb").read()
                else:
                    same = s.returncode == code and s.stderr == err
                if os.path.exists(mine): os.remove(mine)
                return same
            for target in ["linux/arm64", "darwin/arm64"]:
                _, _, ir, exe = out[target]
                mine = os.path.join(d, f"m{threading.get_ident()}.bin")
                s = subprocess.run([zc, "link", ir, "-o", mine, "--rt", rt], capture_output=True, timeout=30)
                same = s.returncode == 0 and os.path.exists(mine) and open(mine, "rb").read() == open(exe, "rb").read()
                if os.path.exists(mine): os.remove(mine)
                if not same:
                    return False
            return True
        except subprocess.TimeoutExpired:
            return False

    built = next(x for x in ref if x[1]["linux/arm64"][0] == 0)

    def cli_ok(zc):
        """The checks of the command line in diff.py: wrong ones give the usage and 2, link works."""
        p, out = built
        try:
            for args in [[], ["build"], ["emit-ir", p], ["frob", p], ["link", out["linux/arm64"][2]], ["emit-ir", p, "-o"], ["build", p, p]]:
                r = subprocess.run([zc] + args, capture_output=True, timeout=30, cwd=root)
                if r.returncode != 2 or not r.stderr.startswith(b"usage: zc "):
                    return False
            d = tempfile.mkdtemp(dir=work)
            r = subprocess.run([zc, "link", out["linux/arm64"][2], "-o", os.path.join(d, "x")], capture_output=True, timeout=30, cwd=root)
            same = r.returncode == 0 and open(os.path.join(d, "x"), "rb").read() == open(out["linux/arm64"][3], "rb").read()
            shutil.rmtree(d)
            return same
        except (subprocess.TimeoutExpired, FileNotFoundError):
            return False

    # the programs zc itself gets right (not web services, not `import go`: see diff.py)
    zc0 = os.path.join(work, "zc0")
    subprocess.run([zepto, "build", "--native", base, "-o", zc0], check=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        ok = list(pool.map(lambda x: agrees(zc0, work, x[0], x[1]), ref))
    left = len(ref) - sum(ok)
    ref = [x for x, y in zip(ref, ok) if y]
    print(f"sample: {len(ref)} programs ({left} left out, where zc itself differs: web services, import go)", flush=True)

    files = sorted(f for f in os.listdir(os.path.join(root, part)) if f.endswith(".zepto"))
    rnd = random.Random(f"{part}/{seed}")
    per = {f: sites(open(os.path.join(root, part, f)).read().split("\n")) for f in files}
    mutants = []  # (id, file, line, kind, new)
    share = [n // len(files) + (1 if j < n % len(files) else 0) for j in range(len(files))]
    for f, want in zip(files, share):
        pick = rnd.sample(per[f], min(want, len(per[f])))
        for k, kind, new in sorted(pick, key=lambda s: (s[0], s[1])):
            mutants.append((f"{f[:-6]}:{k + 1}:{kind}:{len(mutants)}", f, k, kind, new))

    def run(m):
        mid, f, k, kind, new = m
        d = os.path.join(work, mid.replace(":", "_"))
        shutil.copytree(base, d)
        path = os.path.join(d, part, f)
        lines = open(path).read().split("\n")
        old = lines[k]
        lines[k] = new
        open(path, "w").write("\n".join(lines))
        zc = os.path.join(d, "zc")
        try:
            b = subprocess.run([zepto, "build", "--native", d, "-o", zc], capture_output=True, timeout=120)
        except subprocess.TimeoutExpired:
            b = None
        if b is None or b.returncode != 0:
            shutil.rmtree(d)
            return (m, old, "not built", "")
        # first the corpus as it was (verdict "caught"), then what was added for missed mutants: the cases
        # named m-*.zepto and the checks of the command line (verdict "added")
        verdict, why = "missed", ""
        added = [x for x in ref if os.path.basename(x[0]).startswith("m-")]
        for p, out in [x for x in ref if x not in added]:
            if not agrees(zc, d, p, out):
                verdict, why = "caught", os.path.relpath(p, work)
                break
        if verdict == "missed":
            for p, out in added:
                if not agrees(zc, d, p, out):
                    verdict, why = "added", os.path.basename(p)
                    break
        if verdict == "missed" and not cli_ok(zc):
            verdict, why = "added", "the command line of zc (as diff.py checks it)"
        shutil.rmtree(d)
        return (m, old, verdict, why)

    todo = [m for m in mutants if only is None or m[0] in only]
    count = {}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for (m, old, verdict, why) in pool.map(run, todo):
            mid, f, k, kind, new = m
            c = count.setdefault(f, {"caught": 0, "not built": 0, "added": 0, "missed": 0})
            c[verdict] += 1
            line = f"{verdict.upper()} {mid} {why}\n    - {old.strip()}\n    + {new.strip()}"
            print(line, flush=True)
            if log: log.write(line + "\n")
    print(f"\n{part}: mutants per file (caught by the corpus / zc not built / caught only by the m-* cases and the command line / missed)")
    tot = {"caught": 0, "not built": 0, "added": 0, "missed": 0}
    for f in files:
        c = count.get(f, {"caught": 0, "not built": 0, "added": 0, "missed": 0})
        print(f"  {f}: {c['caught']} / {c['not built']} / {c['added']} / {c['missed']}")
        for x in tot: tot[x] += c[x]
    print(f"  total {sum(tot.values())}: {tot['caught']} / {tot['not built']} / {tot['added']} / {tot['missed']}")


main()
