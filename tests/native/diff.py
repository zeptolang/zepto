"""Differential test of the native backend: every program is built twice, through Go (the reference)
and with --native, both are run on the same input, and stdout, the exit status and the message of a
runtime error must be the same.

usage: diff.py ZEPTO [--ref ZEPTO2] [--jobs N] [--inputs K] [--args "A B"] [--tasks DIR]... [--show N] [--cache DIR] PATH...

ZEPTO builds the native program. The reference is the Go build of ZEPTO2 (--ref, or the environment
variable ZEPTO_REF, default ZEPTO itself): tests/native/ref.sh builds the compiler of branch `next`
for this as build/zepto-next.

PATH is a program (.zepto, .pith) or a directory that is searched for programs. The input of a
program is the .in file next to it, or the first K (default 2) tests/*.in of the task directory with
the program's task name found under a --tasks directory, or nothing.

Counted separately, not as differences:
  unsupported       the native backend refuses the program ("native: X is not supported yet")
  refused           the checker refuses the program (the same message in both builds)
  reference broken  the Go build fails (an internal compiler error of the reference) or times out
  known             only with --ref: the native program differs from the reference but agrees with the
                    Go build of ZEPTO itself. The two Go builds differ in one thing: ZEPTO writes float
                    products so that Go does not fuse x*y + z into one rounding on ARM64 (gen.go); the
                    reference fuses, the native backend never does. See native/DECISION.md.
The message of a runtime error is compared with its lines "    at file:line in fn". Answers of the reference are cached by the generated Go code in native-ref/
next to the compiler; Go's own build cache for these builds is native-gocache/ there, kept small.
The last line is DIFF OK or DIFF FAILED; the exit status is 1 if any program differs."""
import concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, tempfile, threading, time, collections

def main():
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    zepto = os.path.abspath(a[0]); jobs = 3; inputs = 2; args = []; tasks = []; show = 10; paths = []
    ref = os.environ.get("ZEPTO_REF")
    cache = None
    i = 1
    while i < len(a):
        if a[i] == "--jobs": jobs = int(a[i + 1]); i += 2
        elif a[i] == "--inputs": inputs = int(a[i + 1]); i += 2
        elif a[i] == "--args": args = a[i + 1].split(); i += 2
        elif a[i] == "--tasks": tasks.append(a[i + 1]); i += 2
        elif a[i] == "--show": show = int(a[i + 1]); i += 2
        elif a[i] == "--cache": cache = a[i + 1]; i += 2
        elif a[i] == "--ref": ref = a[i + 1]; i += 2
        else: paths.append(a[i]); i += 1
    progs = []
    for p in paths:
        if os.path.isdir(p): progs += programs(p, True)
        else: progs.append(p)
    ctx = context(zepto, inputs, args, tasks, cache, jobs, ref)
    count = collections.Counter(); why = collections.Counter(); bad = []
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for prog, kind, detail, _ in ex.map(lambda p: one(p, ctx), progs):
            count[kind] += 1
            if kind == "unsupported": why[detail] += 1
            if kind == "different": bad.append((prog, detail))
    for prog, detail in bad[:show]: print("DIFFERENT %s\n%s" % (prog, detail))
    if len(bad) > show: print("... and %d more:" % (len(bad) - show), " ".join(p for p, _ in bad[show:show + 40]))
    if why: print("unsupported because:", ", ".join("%s (%d)" % kv for kv in why.most_common(12)))
    print("programs %d: same %d, different %d, unsupported %d, refused %d, reference broken %d" % (
        len(progs), count["same"], count["different"], count["unsupported"], count["refused"], count["reference broken"]))
    if count["known"]: print("known: fused multiply-add in the reference: %d" % count["known"])
    print("DIFF OK" if not bad else "DIFF FAILED")
    sys.exit(1 if bad else 0)

def programs(d, root):
    """The programs in directory d. A directory below a root is one program of several files (as
    `zepto build DIR` takes it) when it holds no .out files and at most one of its files has `fn main`;
    otherwise each file is a program of its own and subdirectories are searched the same way."""
    names = sorted(os.listdir(d))
    files = [os.path.join(d, f) for f in names if f.endswith((".zepto", ".pith")) and os.path.isfile(os.path.join(d, f))]
    if not root and any(f.endswith(".zepto") for f in files) and not any(f.endswith((".out", ".pith")) for f in names):
        mains = 0
        for sd, _, fs in os.walk(d):
            for f in fs:
                if f.endswith(".zepto") and re.search(rb"^fn main\(", open(os.path.join(sd, f), "rb").read(), re.M): mains += 1
        if mains <= 1: return [d]
    out = [f for f in files if not (d.endswith(os.path.join("native", "web")) and f.endswith(".zepto"))]  # services: webdiff.py
    for f in names:
        if os.path.isdir(os.path.join(d, f)) and f != "__pycache__": out += programs(os.path.join(d, f), False)
    return out

class GoCache:
    """A Go build cache of our own, next to the compiler. Every program built through Go leaves a few MB
    in the cache, so what is newer than the standard library is deleted after every 40 builds."""
    def __init__(self, zepto, jobs):
        self.dir = os.path.join(os.path.dirname(zepto), "native-gocache"); self.jobs = jobs
        self.sem = threading.BoundedSemaphore(jobs); self.lock = threading.Lock(); self.n = 0; self.mark = None
        self.env = dict(os.environ, GOCACHE=self.dir)
    def build(self, cmd, timeout):
        with self.lock:
            if self.mark is None:  # warm up: the standard library, kept
                os.makedirs(self.dir, exist_ok=True)
                with tempfile.TemporaryDirectory(dir=os.path.dirname(self.dir)) as t:
                    open(t + "/w.zepto", "w").write("fn main() {\n    print(1)\n}\n")
                    subprocess.run([cmd[0], "build", t + "/w.zepto", "-o", t + "/w"], capture_output=True, env=self.env, timeout=600)
                time.sleep(1.1); self.mark = time.time(); time.sleep(0.1)
        with self.sem:
            r = subprocess.run(cmd, capture_output=True, timeout=timeout, env=self.env)
        with self.lock:
            self.n += 1
            if self.n % 40 == 0: self.trim()
        return r
    def trim(self):
        for _ in range(self.jobs): self.sem.acquire()
        try:
            for d, _, fs in os.walk(self.dir):
                for f in fs:
                    p = os.path.join(d, f)
                    try:
                        if os.path.getmtime(p) > self.mark: os.remove(p)
                    except OSError: pass
        finally:
            for _ in range(self.jobs): self.sem.release()

def context(zepto, inputs, args, tasks, cache, jobs=3, ref=None):
    cache = cache or os.path.join(os.path.dirname(zepto), "native-ref")
    os.makedirs(cache, exist_ok=True)
    taskdirs = {}
    for t in tasks:
        for d, ds, _ in os.walk(t):
            if "tests" in ds: taskdirs.setdefault(os.path.basename(d), os.path.join(d, "tests"))
    rt = hashlib.sha256()
    rtdir = os.path.join(os.path.dirname(zepto), "..", "runtime")
    for f in sorted(os.listdir(rtdir)): rt.update(open(os.path.join(rtdir, f), "rb").read())
    ref = os.path.abspath(ref) if ref else zepto
    refid = ""
    if ref != zepto: refid = hashlib.sha256(open(ref, "rb").read()).hexdigest()
    return dict(zepto=zepto, inputs=inputs, args=args, taskdirs=taskdirs, cache=cache, rt=rt.hexdigest(), go=GoCache(zepto, jobs),
                tmp=os.path.dirname(zepto), ref=ref, refid=refid)

def inputs_of(prog, ctx):
    base = os.path.splitext(prog)[0]
    if os.path.exists(base + ".in"): return [base + ".in"]
    for part in prog.split(os.sep):
        t = ctx["taskdirs"].get(part)
        if t: return [os.path.join(t, f) for f in sorted(os.listdir(t)) if f.endswith(".in")][:ctx["inputs"]]
    return [None]

def run(cmd, stdin, timeout=20):
    """Runs the program in an empty working directory of its own, so that files it writes do not meet."""
    cwd = tempfile.mkdtemp(dir=os.path.dirname(cmd[0]))
    try:
        p = subprocess.run(cmd, input=stdin, capture_output=True, timeout=timeout, cwd=cwd)
    except subprocess.TimeoutExpired:
        return None
    finally:
        shutil.rmtree(cwd, ignore_errors=True)
    err = p.stderr.decode("utf-8", "surrogateescape")
    m = re.search(r"^runtime error: .*", err, re.M | re.S)  # the message and its "at file:line in fn" lines
    msg = m.group(0) if m else ""
    # Go reports a wrong index when it folds the index into the code (see notes/findings/big-interp-go-constant-index.md).
    msg = re.sub(r"index out of range \[-?\d+\]", "index out of range [N]", msg)
    return [p.stdout.decode("utf-8", "surrogateescape"), p.returncode, msg]

def norm(res):
    """The index of a caught and printed "index out of range" is not compared either (answers in the cache are raw)."""
    return res and [re.sub(r"index out of range \[-?\d+\]", "index out of range [N]", res[0]), res[1], res[2]]

def one(prog, ctx):
    try:
        return one_(prog, ctx)
    except Exception as e:
        return prog, "different", "the test itself failed: %r" % e, None

def go_answers(compiler, compid, src, t, datas, ctx):
    """What the program built through Go by this compiler prints for every input (cached), or None."""
    emit = subprocess.run([compiler, "emit", src], capture_output=True, timeout=60)
    key = hashlib.sha256(b"surrogateescape, at lines" + emit.stdout + compid.encode() + " ".join(ctx["args"]).encode())
    for d in datas: key.update(hashlib.sha256(d).digest())
    cached = os.path.join(ctx["cache"], key.hexdigest())
    if os.path.exists(cached): return json.load(open(cached))
    exe = os.path.join(t, "ref" + compid[:8])
    ref = ctx["go"].build([compiler, "build", src, "-o", exe], 300)
    want = None if ref.returncode != 0 else [run([exe] + ctx["args"], d) for d in datas]
    if want is not None and None not in want:  # a failed build or a run out of time may be the machine's fault: try again next time
        tmp = cached + ".%d.%d" % (os.getpid(), threading.get_ident()); json.dump(want, open(tmp, "w")); os.replace(tmp, cached)
    return want

def one_(prog, ctx):
    zepto = ctx["zepto"]
    with tempfile.TemporaryDirectory(dir=ctx["tmp"]) as t:
        if os.path.isdir(prog):
            src = os.path.join(t, "p"); shutil.copytree(prog, src, ignore=lambda d, fs: [f for f in fs if not f.endswith(".zepto") and not os.path.isdir(os.path.join(d, f))])
        else:
            src = os.path.join(t, "p.zepto"); open(src, "wb").write(open(prog, "rb").read())
        nat = subprocess.run([zepto, "build", "--native", src, "-o", t + "/nat"], capture_output=True, timeout=60)
        if nat.returncode == 4:
            if os.environ.get("DIFF_LIST"): print("UNSUPPORTED %s: %s" % (prog, nat.stderr.decode().strip()), flush=True)
            return prog, "unsupported", nat.stderr.decode().strip().removeprefix("native: ").removesuffix(" is not supported yet"), None
        if nat.returncode == 1: return prog, "refused", "", None
        if nat.returncode != 0:
            ref = subprocess.run([ctx["ref"], "build", src, "-o", t + "/ref"], capture_output=True, timeout=300)
            if (ref.returncode, ref.stderr) == (nat.returncode, nat.stderr): return prog, "refused", "", None  # refused the same way
            return prog, "different", "the native build failed:\n" + nat.stderr.decode("utf-8", "surrogateescape")[:2000], None
        ins = inputs_of(prog, ctx)
        datas = [open(f, "rb").read() if f else b"" for f in ins]
        own = ctx["ref"] == zepto
        want = go_answers(ctx["ref"], ctx["rt"] if own else ctx["refid"], src, t, datas, ctx)
        if want is None or None in want:
            if os.environ.get("DIFF_LIST"): print("REFERENCE BROKEN %s" % prog, flush=True)
            return prog, "reference broken", "", None
        want = [norm(w) for w in want]
        got = [norm(run([t + "/nat"] + ctx["args"], d)) for d in datas]
        if got == want: return prog, "same", "", None
        detail = ""
        for f, w, g in zip(ins, want, got):
            if g != w: detail = "  input %s\n%s" % (f, explain(w, g)); break
        if not own:
            want2 = go_answers(zepto, ctx["rt"], src, t, datas, ctx)
            if want2 is not None and [norm(w) for w in want2] == got: return prog, "known", detail, (want, got)
        return prog, "different", detail, (want, got)

def explain(w, got):
    if got is None: return "  the native program ran out of time"
    out = []
    if w[1] != got[1]: out.append("  exit status: reference %d, native %d" % (w[1], got[1]))
    if w[2] != got[2]: out.append("  error: reference %r, native %r" % (w[2], got[2]))
    if w[0] != got[0]:
        a, b = w[0].split("\n"), got[0].split("\n")
        for n, (x, y) in enumerate(zip(a + [None] * len(b), b + [None] * len(a))):
            if x != y:
                out.append("  stdout line %d: reference %r, native %r" % (n + 1, x if x is None else x[:200], y if y is None else y[:200])); break
    return "\n".join(out)

if __name__ == "__main__": main()
