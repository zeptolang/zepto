"""Differential test of the native backend: every program is built twice, through Go (the reference)
and with --native, both are run on the same input, and stdout, the exit status and the message of a
runtime error must be the same.

usage: diff.py ZEPTO [--ref ZEPTO2] [--jobs N] [--inputs K] [--args "A B"] [--tasks DIR]... [--show N] [--cache DIR] PATH...

ZEPTO builds the native program. The reference is the Go build of ZEPTO2 (--ref, or the environment
variable ZEPTO_REF, default ZEPTO itself): tests/native/ref.sh builds the compiler of branch `next`
for this as build/zepto-next.

PATH is a program (.zepto, .pith) or a directory that is searched for programs. The input of a
program is the .in file next to it, or every tests/*.in (the first K with --inputs K) of the task
directory with the program's task name found under a --tasks directory, or nothing. Programs of a
task that has no inputs (langbench's tasks make theirs with gen.py) run on empty input and are
counted on a line of their own.

Compared: stdout, the exit status and the whole of stderr (eprint, the runtime error and its lines
"    at file:line in fn"). When the native build is refused by the checker (status 1), the reference
build must be refused with the same status and text.

Counted separately, not as differences:
  unsupported       the native backend refuses the program ("native: X is not supported yet")
  refused           the checker refuses the program (the same message in both builds)
  reference broken  the Go build fails (an internal compiler error of the reference) or times out
  known             a difference of the list KNOWN below: each is named with its program when it happens
                    and counted by kind, so that none passes for agreement silently and none fails the run.
Answers of the reference are cached by the generated Go code in native-ref/ next to the compiler;
Go's own build cache for these builds is native-gocache/ there, kept small.
The last line is DIFF OK or DIFF FAILED; the exit status is 1 if any program differs."""
import concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, tempfile, threading, time, collections

# The known differences between the native build and the Go build, with an example and the reason.
# Each has a test in known(): it must hold for every input on which the two differ.
KNOWN = {
    "order of in, not in, map, filter": (
        'print(left() in right()); print(f"{x ** 2.0}" in "  x ".split("")[0]) with x = 1e300',
        "The Go build evaluates the right operand of `a in b` and `a not in b`, and the list before the function "
        "of map and filter (gen.go, strHas(haystack, needle)); the native build evaluates left to right, as "
        "Python does. They differ only when both sides print or fail: here `left` and `right` come out in the "
        "other order, and the error is `1e+300 ** 2.0 is too large for a float` natively and `empty separator` "
        "through Go. The Go build is to be fixed in the next batch. Recognized: (1) the same stdout and status, "
        "both end with a runtime error at the same lines, and the line of the error has `in`, `map(` or "
        "`filter(`; or (2) the same status and stderr, the same lines of stdout in another order, and a line "
        "of the program calls something on both sides of `in` or in both arguments of map or filter "
        "(tests/native/known/order_in.zepto)."),
    "left index, right call": (
        'xs[9] + str(int("x")), and the same with ==, |, .get, .append, .join',
        "When the left operand indexes out of range and the right one calls something that fails too, the Go "
        "build reports the error of the call (Go evaluates the calls of an expression before its index "
        "operations); the native build reports the index, left to right, which is the order of the language. "
        "A known difference of the Go build, not to be copied. Recognized: the same stdout and status, both end "
        "with a runtime error at the same lines, and the native one is `index out of range` "
        "(tests/native/known/index_call.zepto)."),
    "stack overflow": (
        "fn inf(n: int) -> int { return inf(n + 1) + 1 }",
        "Go prints `runtime: goroutine stack exceeds 1000000000-byte limit`, `fatal error: stack overflow` and a "
        "goroutine dump, and loses what it has not flushed of stdout; the native program prints its own message "
        "with bounded lines `at file:line in fn` (native/rt/core.c). Both end with status 2. Recognized: status 2 "
        "in both, Go's stderr has `fatal error: stack overflow`, the native one starts with its message after "
        "the same eprint output, and the native stdout begins with the Go one (tests/native/overflow/)."),
    "negative zero of constants": (
        "let v = (0.7 - 0.7) * min(-1.0, 0.001); print(v)",
        "Python and the native build print -0.0. gen.go writes the expression as Go constants, which Go folds "
        "exactly at compile time, and Go's constants have no negative zero: the Go build prints 0.0. A fault "
        "of the Go build (found by rand.py, seed 1001, program 3634; tests/native/known/negzero.zepto). "
        "Recognized: the same status and stderr, and stdout is the same once a zero printed with a minus "
        "sign natively is printed without it."),
    "fused multiply-add in the reference": (
        "x * y + z with floats",
        "Only with --ref: the native program differs from the reference but agrees with the Go build of ZEPTO "
        "itself. ZEPTO writes float products so that Go does not fuse x*y + z into one rounding on ARM64 "
        "(gen.go); an older reference fuses, the native backend never does. See native/DECISION.md."),
    "Map.pop compaction duplicates NaN key": (
        'let m: {float: int} = {}; for i in range(16) { m[float(i)] = i }; m[float("nan")] = 99; '
        'for i in range(16) { m.pop(float(i)) }; print("map1 len:", len(m), "keys:", len(m.keys()), "items:", m)',
        "Go 0.2.6 Map.pop compaction (runtime/rt.go:1538, pre-0.2.6 :1488) re-inserts live entries into the "
        "existing Go map m.idx without recreating it; because NaN != NaN, each compaction adds a duplicate NaN "
        "entry in m.idx, inflating len(m) (and Set.len via Set.remove) while m.es/keys() stay at 1. Native "
        "map.c squeeze()/reindex() rebuilds a fresh index table and keeps count == 1. Recognized narrowly: "
        "both exit 0 with empty stderr; source declares a float-keyed map or float set (`{float:` / `{float}`), "
        "constructs NaN, and calls pop/remove/discard; every differing stdout line prints `nan` in key/element "
        "position inside `{...}` with byte-for-byte identical non-integer text, prints an identical `keys:`/"
        "`list:` count on both sides, and differs on exactly one `len:`/`len=` integer token where "
        "Go > native >= 1 and native == keys/list (tests/native/known/nan_pop_compaction.zepto)."),
}
OVERFLOW = "fatal error: stack overflow (the calls are nested deeper than the stack of 1 GB allows)\n"

def main():
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    zepto = os.path.abspath(a[0]); jobs = 3; inputs = 0; args = []; tasks = []; show = 10; paths = []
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
    count = collections.Counter(); why = collections.Counter(); bad = []; known_ = collections.Counter(); empty = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for prog, kind, detail, _ in ex.map(lambda p: one(p, ctx), progs):
            count[kind] += 1
            if prog in ctx["empty"]: empty[kind] += 1
            if kind == "unsupported": why[detail] += 1
            if kind == "different": bad.append((prog, detail))
            if kind == "known":
                known_[detail] += 1
                print("KNOWN %s: %s" % (detail, prog), flush=True)
    for prog, detail in bad[:show]: print("DIFFERENT %s\n%s" % (prog, detail))
    if len(bad) > show: print("... and %d more:" % (len(bad) - show), " ".join(p for p, _ in bad[show:show + 40]))
    if why: print("unsupported because:", ", ".join("%s (%d)" % kv for kv in why.most_common(12)))
    print("programs %d: same %d, different %d, known %d, unsupported %d, refused %d, reference broken %d" % (
        len(progs), count["same"], count["different"], count["known"], count["unsupported"], count["refused"], count["reference broken"]))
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
        for d, ds, fs in os.walk(t):
            if "tests" in ds: taskdirs.setdefault(os.path.basename(d), os.path.join(d, "tests"))
            elif "task.md" in fs: taskdirs.setdefault(os.path.basename(d), None)  # a task without inputs
    rt = hashlib.sha256()
    rtdir = os.path.join(os.path.dirname(zepto), "..", "runtime")
    for f in sorted(os.listdir(rtdir)): rt.update(open(os.path.join(rtdir, f), "rb").read())
    ref = os.path.abspath(ref) if ref else zepto
    refid = ""
    if ref != zepto: refid = hashlib.sha256(open(ref, "rb").read()).hexdigest()
    return dict(zepto=zepto, inputs=inputs, args=args, taskdirs=taskdirs, cache=cache, rt=rt.hexdigest(), go=GoCache(zepto, jobs),
                tmp=os.path.dirname(zepto), ref=ref, refid=refid, empty=set())

def inputs_of(prog, ctx):
    base = os.path.splitext(prog)[0]
    if os.path.exists(base + ".in"): return [base + ".in"]
    for part in prog.split(os.sep):
        if part not in ctx["taskdirs"]: continue
        t = ctx["taskdirs"][part]
        ins = [os.path.join(t, f) for f in sorted(os.listdir(t)) if f.endswith(".in")] if t else []
        if ctx["inputs"]: ins = ins[:ctx["inputs"]]
        if ins: return ins
        ctx["empty"].add(prog)
        break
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
    # all of stderr; Go reports a wrong index when it folds the index into the code (see
    # notes/findings/big-interp-go-constant-index.md), so the index itself is not compared
    err = p.stderr.decode("utf-8", "surrogateescape")
    err = re.sub(r"index out of range \[-?\d+\]", "index out of range [N]", err)
    return [p.stdout.decode("utf-8", "surrogateescape"), p.returncode, err]

def error_of(err):
    """stderr split into what comes before "runtime error: ", the message and the lines after it, or None."""
    m = re.search(r"^runtime error: [^\n]*\n?", err, re.M)
    return m and (err[:m.start()], m.group(0), err[m.end():])

def _known_nan_pop_compaction(src, w, g):
    """Exact narrow recognizer for Go 0.2.6 Map.pop/Set.remove NaN compaction duplicating m.idx entries."""
    if w[1] != 0 or g[1] != 0 or w[2] != "" or g[2] != "" or w[0] == g[0]:
        return False
    w_lines, g_lines = w[0].split("\n"), g[0].split("\n")
    if len(w_lines) != len(g_lines):
        return False
    files = [os.path.join(d, x) for d, _, fs in os.walk(src) for x in fs] if os.path.isdir(src) else [src]
    text = "\n".join(open(f, errors="replace").read() for f in files)
    if not (re.search(r"\{\s*float\s*[:}]", text)
            and re.search(r'\bfloat\s*\(\s*"[+-]?nan"\s*\)', text, re.I)
            and re.search(r"\.(pop|remove|discard)\s*\(", text)):
        return False
    diff_lines = 0
    for wl, gl in zip(w_lines, g_lines):
        if wl == gl:
            continue
        diff_lines += 1
        if not (re.search(r"\{(?:[^{}]*,\s*)?nan(?:\s*[:},])", wl)
                and re.search(r"\{(?:[^{}]*,\s*)?nan(?:\s*[:},])", gl)):
            return False
        wt = re.findall(r"\d+|\D+", wl)
        gt = re.findall(r"\d+|\D+", gl)
        if len(wt) != len(gt):
            return False
        wm_count = re.search(r"\b(?:keys|list)[:=]\s*(\d+)\b", wl)
        gm_count = re.search(r"\b(?:keys|list)[:=]\s*(\d+)\b", gl)
        if not (wm_count and gm_count and wm_count.group(0) == gm_count.group(0)):
            return False
        count_val = int(gm_count.group(1))
        len_diffs = 0
        for idx, (a, b) in enumerate(zip(wt, gt)):
            if a == b:
                continue
            if not (a.isdigit() and b.isdigit()):
                return False
            prev = gt[idx - 1] if idx > 0 else ""
            if not re.search(r"\blen[:=]\s*$", prev):
                return False
            wi, gi = int(a), int(b)
            if not (wi > gi >= 1 and gi == count_val):
                return False
            len_diffs += 1
        if len_diffs != 1:
            return False
    return diff_lines >= 1

def known(src, w, g):
    """The name of the difference of KNOWN that explains reference answer w and native answer g, or None."""
    if _known_nan_pop_compaction(src, w, g):
        return "Map.pop compaction duplicates NaN key"
    if g[1] == 2 and w[1] == 2 and "\nfatal error: stack overflow\n" in "\n" + w[2] and g[0].startswith(w[0]):
        before = g[2].split(OVERFLOW)[0]
        if OVERFLOW in g[2] and w[2].startswith(before): return "stack overflow"
    if w[0] != g[0] and w[1:] == g[1:] and re.sub(r"(?<![\w.])-(0(\.0*)?(e[+-]?0+)?)(?![\w.])", r"\1", g[0]) == w[0]:
        return "negative zero of constants"
    if w[0] != g[0] and w[1:] == g[1:] and sorted(w[0].split("\n")) == sorted(g[0].split("\n")):
        # the same lines in another order, and a line of the program where both sides of `in` call something
        for f in ([os.path.join(d, x) for d, _, fs in os.walk(src) for x in fs] if os.path.isdir(src) else [src]):
            for line in open(f, errors="replace").read().split("\n"):
                m = re.search(r"\(.*\b(not )?in\b.*\(|\b(map|filter)\(.*\(.*,.*\(", line)
                if m and not re.match(r"\s*for\b", line): return "order of in, not in, map, filter"
        return None
    if w[0] != g[0] or w[1] != g[1] or w[1] == 0: return None
    we, ge = error_of(w[2]), error_of(g[2])
    if not we or not ge or we[0] != ge[0] or we[2] != ge[2] or we[1] == ge[1]: return None
    m = re.match(r"    at ([^:\n]+):(\d+)", ge[2])
    if not m: return None
    try: line = open(os.path.join(src if os.path.isdir(src) else os.path.dirname(src), m.group(1))).read().split("\n")[int(m.group(2)) - 1]
    except (OSError, IndexError): return None
    if ge[1].startswith("runtime error: index out of range") and "[" in line: return "left index, right call"
    if re.search(r"\b(not )?in\b|\bmap\(|\bfilter\(", line): return "order of in, not in, map, filter"
    return None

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
    key = hashlib.sha256(b"surrogateescape, all of stderr" + emit.stdout + compid.encode() + " ".join(ctx["args"]).encode())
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
        if nat.returncode == 1:  # the checker: the reference must say the same
            ref = subprocess.run([ctx["ref"], "build", src, "-o", t + "/ref"], capture_output=True, timeout=300)
            if (ref.returncode, ref.stderr) == (1, nat.stderr): return prog, "refused", "", None
            return prog, "different", "refused by the checker natively, not the same way through Go (status %d):\n  native: %r\n  reference: %r" % (
                ref.returncode, nat.stderr.decode("utf-8", "surrogateescape")[:600], ref.stderr.decode("utf-8", "surrogateescape")[:600]), None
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
        kinds = {known(src, w, g) for w, g in zip(want, got) if w != g and g is not None}
        if len(kinds) == 1 and None not in kinds and None not in got: return prog, "known", kinds.pop(), (want, got)
        if not own:
            want2 = go_answers(zepto, ctx["rt"], src, t, datas, ctx)
            if want2 is not None and [norm(w) for w in want2] == got: return prog, "known", "fused multiply-add in the reference", (want, got)
        return prog, "different", detail, (want, got)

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
