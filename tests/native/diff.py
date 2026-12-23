"""Differential test of the compiler: every program is built twice, by the compiler under test and by the frozen
reference (reference.py: Zepto 0.2.6, which builds through Go), both are run on the same input, and stdout, the exit
status and the whole of stderr (eprint, the runtime error and its lines "    at file:line in fn") must be the same.

usage: ZEPTO_REF=path/to/zepto-026 diff.py ZEPTO [--noopt] [--jobs N] [--inputs K] [--args "A B"] [--tasks DIR]... [--show N] [--cache DIR] PATH...

In the dev container, or on a Mac: there the reference builds for macOS in the container, and all programs run on the Mac.

PATH is a program (.zepto, .pith) or a directory that is searched for programs. The input of a program is the .in file
next to it, or NAME-*.in there, or every tests/*.in (the first K with --inputs K) of the task directory with the
program's task name found under a --tasks directory, or nothing. Programs of a task that has no inputs (langbench's
tasks make theirs with gen.py) run on empty input and are counted on a line of their own. A service runs only up to its
`serve`: webdiff.py does the rest.

Counted separately, not as differences:
  refused           both compilers refuse the program, with the same status and text
  import go         the program uses a package of Go, which only the reference has
  reference broken  the reference does not build the program (an internal error), or its program runs out of time
  unstable          the program prints the time or random text: only lines differ that also differ between two runs of the
                    program of the reference; each is named
  known             a difference of the list KNOWN below: each is named with its program when it happens
                    and counted by kind, so that none passes for agreement silently and none fails the run.
Answers of the reference are cached by the Go code that it generates in build/native-ref/; Go's own build cache for these
builds is build/native-gocache/, kept small. The last line is DIFF OK or DIFF FAILED; the exit status is 1 if any
program differs."""
import collections, concurrent.futures, glob, hashlib, json, os, re, shutil, subprocess, sys, tempfile, threading, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # compiler/x86/tests, tests/both and proofs/tests load this file
import reference

# The known differences between the compiler (its programs are called native here) and the reference, which builds
# through Go, with an example and the reason.
# Each has a test in known(): it must hold for every input on which the two differ.
# Gone since Zepto 0.2.1-0.2.3, where the Go build was fixed, so that the two must agree again: the order of
# `in`, `not in`, map and filter (tests/native/order_in.zepto), the negative zero of constants
# (tests/native/negzero.zepto), the right side of a bool & or | (both sides always run now:
# tests/native/bool_and.zepto).
KNOWN = {
    "left index, right call": (
        'xs[9] + str(int("x")), and the same with ==, |, .get, .append, .join',
        "When the left operand indexes out of range and the right one calls something that fails too, the Go "
        "build reports the error of the call (Go evaluates the calls of an expression before its index "
        "operations); the native build reports the index, left to right, which is the order of the language. "
        "A known difference of the Go build, not to be copied; since 0.2.1 its owners say so too (KNOWN-ISSUES.md "
        "of Zepto 0.2.3: \"the error is sometimes that of the right side\"). Recognized: the same stdout and status, both end "
        "with a runtime error at the same lines, and the native one is `index out of range` "
        "(tests/native/known/index_call.zepto)."),
    "stack overflow": (
        "fn inf(n: int) -> int { return inf(n + 1) + 1 }",
        "Go prints `runtime: goroutine stack exceeds 1000000000-byte limit`, `fatal error: stack overflow` and a "
        "goroutine dump, and loses what it has not flushed of stdout; the native program prints its own message "
        "with bounded lines `at file:line in fn` (native/rt/core.c). Both end with status 2. Recognized: status 2 "
        "in both, Go's stderr has `fatal error: stack overflow`, the native one starts with its message after "
        "the same eprint output, and the native stdout begins with the Go one (tests/native/overflow/)."),
    "constant index, Go's wrong index": (
        "let G: [int] = []; print(G[999]); and let xs = sorted([3, 1]); print(xs[999]) or xs[-9]",
        "The native build says `index out of range [999] with length 0` (and `[-7]` for -9 on a list of 2, "
        "as the Go build says elsewhere). Go 1.27 itself folds a constant index on a slice reached through a "
        "pointer and reports a wrong index, `[0] with length 0`, or `[1] with length 1` for 2**63 - 1 (notes/findings/big-interp-go-constant-index.md): the Go "
        "build says so for a global list, a list from sorted() and some others, while a local list literal, a "
        "list in a struct and a variable index are right. A fault of Go, for the owners of the Go build "
        "(tests/native/known/const_index*.zepto). Recognized: stdout, status and stderr are the same once "
        "every index of `index out of range` is left out, and where they differ Go's index lies from 0 to its "
        "length, the native one is out of range for that length and has the same length or, for a negative "
        "index, none)."),
    "out of memory": (
        "a list that doubles in a loop until the memory is gone",
        "Programs run with RLIMIT_AS of 3 GB (MEM_LIMIT; 8 GB are shared by every agent in the container). "
        "Go ends with `fatal error: (runtime: )out of memory`, a dump and status 2; the native runtime says "
        "`runtime error: out of memory` with status 1, or either is killed (-9) when the container runs out first, or "
        "runs out of time: near the limit its collector runs again and again (9 s for rand.py seed 1021, "
        "program 3188, where Go stops after 2 s). Recognized: so, and the native stdout begins with the Go "
        "one (rand.py seed 1019, program 2539)."),
}
OVERFLOW = "fatal error: stack overflow (the calls are nested deeper than the stack of 1 GB allows)\n"

def main():
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    zepto = os.path.abspath(a[0]); jobs = 3; inputs = 0; args = []; tasks = []; show = 10; paths = []; cache = None
    i = 1
    while i < len(a):
        if a[i] == "--jobs": jobs = int(a[i + 1]); i += 2
        elif a[i] == "--inputs": inputs = int(a[i + 1]); i += 2
        elif a[i] == "--args": args = a[i + 1].split(); i += 2
        elif a[i] == "--tasks": tasks.append(a[i + 1]); i += 2
        elif a[i] == "--show": show = int(a[i + 1]); i += 2
        elif a[i] == "--cache": cache = a[i + 1]; i += 2
        elif a[i] == "--noopt": global NOOPT; NOOPT = True; i += 1
        else: paths.append(a[i]); i += 1
    progs = []
    for p in paths:
        if os.path.isdir(p): progs += programs(p, True)
        else: progs.append(p)
    ctx = context(zepto, inputs, args, tasks, cache, jobs)
    count = collections.Counter(); bad = []; known_ = collections.Counter(); empty = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for prog, kind, detail, _ in ex.map(lambda p: one(p, ctx), progs):
            count[kind] += 1
            if prog in ctx["empty"]: empty[kind] += 1
            if kind == "different": bad.append((prog, detail))
            if kind == "known":
                known_[detail] += 1
                print("KNOWN %s: %s" % (detail, prog), flush=True)
    for prog, detail in bad[:show]: print("DIFFERENT %s\n%s" % (prog, detail))
    if len(bad) > show: print("... and %d more:" % (len(bad) - show), " ".join(p for p, _ in bad[show:show + 40]))
    print("programs %d: same %d, different %d, known %d, refused %d, import go %d, unstable %d, reference broken %d" % (
        len(progs), count["same"], count["different"], count["known"], count["refused"], count["import go"], count["unstable"], count["reference broken"]))
    if empty: print("on empty input (their tasks have no inputs) %d of them: %s" % (sum(empty.values()), ", ".join("%s %d" % kv for kv in sorted(empty.items()))))
    if known_: print("known differences (see KNOWN in diff.py):", ", ".join("%s %d" % kv for kv in known_.most_common()))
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
    """A Go build cache of our own. Every program that the reference builds leaves a few MB in it, so what is newer
    than the standard library is deleted after every 40 builds."""
    def __init__(self, jobs):
        self.dir = os.path.join(reference.root, "build", "native-gocache"); self.jobs = jobs
        self.sem = threading.BoundedSemaphore(jobs); self.lock = threading.Lock(); self.n = 0; self.mark = None
        self.env = {"GOCACHE": self.dir}
    def build(self, src, exe):
        with self.lock:
            if self.mark is None:  # warm up: the standard library, kept
                os.makedirs(self.dir, exist_ok=True)
                with tempfile.TemporaryDirectory(dir=os.path.dirname(self.dir)) as t:
                    open(t + "/w.zepto", "w").write("fn main() {\n    print(1)\n}\n")
                    reference.build(t + "/w.zepto", t + "/w", self.env, 900)
                time.sleep(1.1); self.mark = time.time(); time.sleep(0.1)
        with self.sem:
            r = reference.build(src, exe, self.env)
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

def context(zepto, inputs, args, tasks, cache, jobs=3):
    cache = cache or os.path.join(reference.root, "build", "native-ref")
    os.makedirs(cache, exist_ok=True)
    taskdirs = {}
    for t in tasks:
        for d, ds, fs in os.walk(t):
            if "tests" in ds: taskdirs.setdefault(os.path.basename(d), os.path.join(d, "tests"))
            elif "task.md" in fs: taskdirs.setdefault(os.path.basename(d), None)  # a task without inputs
    refid = hashlib.sha256(open(reference.path(), "rb").read()).hexdigest() + sys.platform
    return dict(zepto=zepto, inputs=inputs, args=args, taskdirs=taskdirs, cache=cache, refid=refid, go=GoCache(jobs),
                tmp=os.path.join(reference.root, "build"), empty=set())

def inputs_of(prog, ctx):
    base = os.path.splitext(prog)[0]
    own = [f for f in [base + ".in"] + sorted(glob.glob(glob.escape(base) + "-*.in")) if os.path.exists(f)]
    if own: return own
    for part in prog.split(os.sep):
        if part not in ctx["taskdirs"]: continue
        t = ctx["taskdirs"][part]
        ins = [os.path.join(t, f) for f in sorted(os.listdir(t)) if f.endswith(".in")] if t else []
        if ctx["inputs"]: ins = ins[:ctx["inputs"]]
        if ins: return ins
        ctx["empty"].add(prog)
        break
    return [None]

OUT_LIMIT = 256 << 20  # bytes a program may write to stdout or stderr (or any file): then SIGXFSZ ends it
MEM_LIMIT = 3 << 30  # bytes of address space a program may have: the container is shared (see KNOWN, out of memory)

def big(b):
    """Output over 1 MB is compared by its length and hash, so that the cache of answers stays small."""
    return b if len(b) <= 1 << 20 else b"<%d bytes, sha256 %s>" % (len(b), hashlib.sha256(b).hexdigest().encode())

def run(cmd, stdin, timeout=20):
    """Runs the program in an empty working directory of its own, so that files it writes do not meet.
    stdout and stderr go to files, at most OUT_LIMIT bytes each: a program that prints forever (rand.py
    makes some) must not fill the memory of the test."""
    cwd = tempfile.mkdtemp(dir=os.path.dirname(cmd[0]))
    io = tempfile.mkdtemp(dir=os.path.dirname(cmd[0]))
    def limit():
        import resource
        resource.setrlimit(resource.RLIMIT_FSIZE, (OUT_LIMIT, OUT_LIMIT))
        if not reference.MAC: resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))  # macOS has no such limit
    try:
        with open(io + "/out", "wb") as o, open(io + "/err", "wb") as e:
            p = subprocess.run(cmd, input=stdin, stdout=o, stderr=e, timeout=timeout, cwd=cwd, preexec_fn=limit)
        p.stdout, p.stderr = (big(open(io + "/" + f, "rb").read(OUT_LIMIT)) for f in ("out", "err"))
    except subprocess.TimeoutExpired:
        return None
    finally:
        shutil.rmtree(cwd, ignore_errors=True)
        shutil.rmtree(io, ignore_errors=True)
    err = p.stderr.decode("utf-8", "surrogateescape")  # all of it, the index of an error included (KNOWN)
    return [p.stdout.decode("utf-8", "surrogateescape"), p.returncode, err]

def error_of(err):
    """stderr split into what comes before "runtime error: ", the message and the lines after it, or None."""
    m = re.search(r"^runtime error: [^\n]*\n?", err, re.M)
    return m and (err[:m.start()], m.group(0), err[m.end():])

def known(src, w, g):
    """The name of the difference of KNOWN that explains reference answer w and native answer g, or None."""
    oom_w = w[1] == -9 or (w[1] == 2 and re.search(r"^fatal error: .*out of memory", w[2], re.M))
    oom_g = g is None or g[1] == -9 or (g[1] == 1 and "runtime error: out of memory" in g[2])
    if oom_w and oom_g and (g is None or g[0].startswith(w[0])):
        return "out of memory"
    if g is None: return None
    if go_index(w, g): return "constant index, Go's wrong index"
    if g[1] == 2 and w[1] == 2 and "\nfatal error: stack overflow\n" in "\n" + w[2] and g[0].startswith(w[0]):
        before = g[2].split(OVERFLOW)[0]
        if OVERFLOW in g[2] and w[2].startswith(before): return "stack overflow"
    we, ge = error_of(w[2]), error_of(g[2])
    def source(at):  # the lines of the program that the lines "    at file:line" name
        out = []
        for f, n in re.findall(r"^    at ([^:\n]+):(\d+)", at, re.M):
            try: out.append(open(os.path.join(src if os.path.isdir(src) else os.path.dirname(src), f)).read().split("\n")[int(n) - 1])
            except (OSError, IndexError): pass
        return out
    if w[0] != g[0] or w[1] != g[1] or w[1] == 0: return None
    if not we or not ge or we[0] != ge[0] or we[2] != ge[2] or we[1] == ge[1]: return None
    lines = source(ge[2])
    if not lines: return None
    line = lines[0]
    oor = "runtime error: index out of range"
    if ge[1].startswith(oor) and not we[1].startswith(oor) and "[" in line: return "left index, right call"
    return None

INDEX = re.compile(r"index out of range \[(-?\d+)\]( with length (\d+))?")

def go_index(w, g):
    """Whether w and g differ only in errors "index out of range" where Go names index 0 (see KNOWN)."""
    a, b = [INDEX.findall(x) for x in (w[0], w[2])], [INDEX.findall(x) for x in (g[0], g[2])]
    sub = lambda x: INDEX.sub("index out of range [N]", x)
    if [sub(w[0]), w[1], sub(w[2])] != [sub(g[0]), g[1], sub(g[2])] or [len(x) for x in a] != [len(x) for x in b]: return False
    for x, y in zip(a[0] + a[1], b[0] + b[1]):
        if x != y and not (x[1] and 0 <= int(x[0]) <= int(x[2]) and y[2] in ("", x[2]) and not 0 <= int(y[0]) < int(x[2])): return False
    return True

def natenv():
    """The environment of the native build: --noopt (or ZEPTO_NATIVE_OPT=0) builds without compiler/native/opt.zepto."""
    return dict(os.environ, ZEPTO_NATIVE_OPT="0") if NOOPT else os.environ

NOOPT = os.environ.get("ZEPTO_NATIVE_OPT") == "0"

def one(prog, ctx):
    try:
        return one_(prog, ctx)
    except Exception as e:
        return prog, "different", "the test itself failed: %r" % e, None

def answers(src, t, datas, ctx):
    """What the program built by the reference prints for every input (cached), or None if it does not build."""
    emit = reference.run(["emit", src], timeout=60)
    key = hashlib.sha256(b"all of stderr and the index, big output hashed" + emit.stdout + ctx["refid"].encode() + " ".join(ctx["args"]).encode())
    for d in datas: key.update(hashlib.sha256(d).digest())
    cached = os.path.join(ctx["cache"], key.hexdigest())
    if os.path.exists(cached): return json.load(open(cached))
    ref = ctx["go"].build(src, t + "/ref")
    want = None if ref.returncode != 0 else [run([t + "/ref"] + ctx["args"], d) for d in datas]
    if want is not None and None not in want:  # a failed build or a run out of time may be the machine's fault: try again next time
        tmp = cached + ".%d.%d" % (os.getpid(), threading.get_ident()); json.dump(want, open(tmp, "w")); os.replace(tmp, cached)
    return want

def unstable(src, t, datas, want, got, ctx):
    """Whether got differs from want only in lines of stdout that change when the reference's program runs once more."""
    if None in got or [x[1:] for x in want] != [x[1:] for x in got]: return False
    if ctx["go"].build(src, t + "/ref").returncode: return False
    for d, w, g in zip(datas, want, got):
        again = run([t + "/ref"] + ctx["args"], d)
        if again is None: return False
        a, b, c = (x[0].split("\n") for x in (w, again, g))
        if not len(a) == len(b) == len(c) or any(x == y != z for x, y, z in zip(a, b, c)): return False
    return True

def one_(prog, ctx):
    with tempfile.TemporaryDirectory(dir=ctx["tmp"]) as t:
        if os.path.isdir(prog):
            src = os.path.join(t, "p"); shutil.copytree(prog, src, ignore=lambda d, fs: [f for f in fs if not f.endswith(".zepto") and not os.path.isdir(os.path.join(d, f))])
        else:
            src = os.path.join(t, "p.zepto"); open(src, "wb").write(open(prog, "rb").read())
        for f in [src] if src.endswith(".zepto") else glob.glob(src + "/**/*.zepto", recursive=True):
            text = open(f, "rb").read(); new = reference.service(text)
            if new != text: open(f, "wb").write(new)
        nat = subprocess.run([ctx["zepto"], "build", src, "-o", t + "/nat"], capture_output=True, timeout=60, env=natenv())
        if nat.returncode == 4 and nat.stderr == b"native: `import go` is not supported yet\n": return prog, "import go", "", None
        if nat.returncode != 0:  # the reference must refuse it the same way
            ref = reference.build(src, t + "/ref")
            if (ref.returncode, ref.stderr) == (nat.returncode, nat.stderr): return prog, "refused", "", None
            return prog, "different", "  not built, by the reference neither or not in this way:\n  native: status %d, %r\n  reference: status %d, %r" % (
                nat.returncode, nat.stderr.decode("utf-8", "surrogateescape")[:1000], ref.returncode, ref.stderr.decode("utf-8", "surrogateescape")[:1000]), None
        ins = inputs_of(prog, ctx)
        datas = [open(f, "rb").read() if f else b"" for f in ins]
        want = answers(src, t, datas, ctx)
        if want is None or None in want:
            if os.environ.get("DIFF_LIST"): print("REFERENCE BROKEN %s" % prog, flush=True)
            return prog, "reference broken", "", None
        got = [run([t + "/nat"] + ctx["args"], d) for d in datas]
        if got == want: return prog, "same", "", None
        kinds = {known(src, w, g) for w, g in zip(want, got) if w != g}
        if len(kinds) == 1 and None not in kinds: return prog, "known", kinds.pop(), (want, got)
        if unstable(src, t, datas, want, got, ctx):
            print("UNSTABLE %s" % prog, flush=True)
            return prog, "unstable", "", None
        f, w, g = next(x for x in zip(ins, want, got) if x[1] != x[2])
        return prog, "different", "  input %s\n%s" % (f, explain(w, g)), (want, got)

def explain(w, got):
    if got is None: return "  the native program ran out of time"
    out = []
    if w[1] != got[1]: out.append("  exit status: reference %d, native %d" % (w[1], got[1]))
    if w[2] != got[2]: out.append("  stderr: reference %r, native %r" % (w[2][:1500], got[2][:1500]))
    if w[0] != got[0]:
        a, b = w[0].split("\n"), got[0].split("\n")
        for n, (x, y) in enumerate(zip(a + [None] * len(b), b + [None] * len(a))):
            if x != y:
                out.append("  stdout line %d: reference %r, native %r" % (n + 1, x if x is None else x[:200], y if y is None else y[:200])); break
    return "\n".join(out)

if __name__ == "__main__": main()
