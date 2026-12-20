"""Programs of Zepto on x86-64 against ARM64. On the Mac, from the working copy:

    python3 native/x86/programs.py ZEPTO BENCH LANGBENCH [--linux] [--often] [--skip=TEXT]

ZEPTO is a compiler for the container that knows ZEPTO_C (branch release), BENCH the folder zepto-bench, LANGBENCH the
folder langbench. Every program of tests/native, tests, examples and BENCH/results is written as C, built for both
processors with the runtime in this copy and run on all inputs of its task: stdout, stderr and the exit status must be
equal. --linux: the Linux builds, run in the container (x86-64 through the emulator of its kernel); else those of macOS
(Rosetta). --often: the x86-64 build collects garbage all the time (GC=often in rtlib.sh).
--skip: without the programs that have TEXT in their name."""
import glob, json, os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(here + "/../..")
RUN = r'''
import json, resource, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
jobs = json.load(open(sys.argv[1])); n = int(sys.argv[3])
resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 28, 1 << 28))  # the disk is shared
def run(j):
    exe, args, inp, cwd = j
    d = tempfile.mkdtemp(prefix="x86-programs-")
    try:
        p = subprocess.run([exe] + args, stdin=open(inp, "rb") if inp else subprocess.DEVNULL, capture_output=True, timeout=100, cwd=d,
                           env={"PATH": "/usr/bin:/bin", "TZ": "UTC", "ZEPTO_STACK_MB": "64"})
        r = [p.stdout, p.stderr, p.returncode]
    except subprocess.TimeoutExpired: r = [b"", b"", "timeout"]
    shutil.rmtree(d, ignore_errors=True)
    return r
def one(k): # arm64 and x86-64 on one input
    a, b = run(jobs[k]), run(jobs[k + 1])
    again = 0
    while b[2] == -11 and not b[0] and not b[1] and again < 3: # the emulator itself fell over: it names a fault of the program on stderr
        b = run(jobs[k + 1]); again += 1
    what = []
    for s, name in enumerate(("stdout", "stderr")):
        x, y = a[s], b[s]
        if x != y:
            n = next((n for n in range(min(len(x), len(y))) if x[n] != y[n]), min(len(x), len(y)))
            what.append("%s at byte %d: arm64 %r, x86-64 %r" % (name, n, x[max(0, n - 30):n + 60], y[max(0, n - 30):n + 60]))
    return [a == b, a[2], b[2], what, again]
with ThreadPoolExecutor(n) as ex: json.dump(list(ex.map(one, range(0, len(jobs), 2))), open(sys.argv[2], "w"))
'''

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    linux, often = "--linux" in sys.argv, "--often" in sys.argv
    skip = [a[7:] for a in sys.argv if a.startswith("--skip=")]
    zepto, bench, lang = [os.path.abspath(a) for a in args]
    dx = os.path.join(root, "..", "bin", "dx")
    t = os.path.join(root, "build", "x86-programs" + ("-linux" if linux else "") + ("-often" if often else ""))
    shutil.rmtree(t, ignore_errors=True)
    os.makedirs(t)
    progs = []  # name, source, inputs
    for f in sorted(glob.glob(root + "/tests/native/*.zepto") + glob.glob(root + "/tests/native/overflow/*.zepto") + glob.glob(root + "/tests/*.zepto")
                    + glob.glob(root + "/examples/*.zepto") + glob.glob(root + "/examples/*/*.zepto")):
        inp = f[:-6] + ".in"
        progs.append((os.path.relpath(f, root), f, [inp if os.path.exists(inp) else None]))
    for f in sorted(glob.glob(bench + "/results/*-main-0.2.1/code/*/zepto/*/s*/a1/main.zepto")):
        task = f.split("/code/")[1].split("/")[0]
        progs.append(("/".join(f.split("/code/")[1].split("/")[:4]), f, sorted(glob.glob("%s/tasks/%s/tests/*.in" % (lang, task)))))
    progs = [p for p in progs if not any(k in p[0] for k in skip)]
    with open(t + "/c.sh", "w") as w:
        w.write('cd "%s"\n' % t)
        for i, (_, f, _) in enumerate(progs):
            shutil.copy(f, "%s/%d.zepto" % (t, i))
            w.write('ZEPTO_C=%d.c "%s" build --native %d.zepto -o elf >/dev/null 2>%d.err || rm -f %d.c\n' % (i, zepto, i, i, i))
    subprocess.run([dx, "sh", t + "/c.sh"], cwd=root, check=True)
    have = [i for i in range(len(progs)) if os.path.exists("%s/%d.c" % (t, i))]
    print("%d programs, %d of them the compiler writes as C" % (len(progs), len(have)), flush=True)
    arm, x86 = ("aarch64-linux-gnu", "x86_64-linux-gnu") if linux else ("arm64-apple-darwin", "x86_64-apple-darwin")
    for g in (arm, x86):
        subprocess.run(["sh", here + "/rtlib.sh", g, "%s/%s.a" % (t, g)], check=True, env=dict(os.environ, GC="often" if often and g == x86 else ""))
    def build(a):
        i, g = a
        return subprocess.run(["sh", here + "/link.sh", g, "%s/%s.a" % (t, g), "%s/%d.c" % (t, i), "%s/%d.%s" % (t, i, g)], capture_output=True, text=True)
    with ThreadPoolExecutor(8) as ex: built = list(ex.map(build, [(i, g) for i in have for g in (arm, x86)]))
    for k, r in enumerate(built):
        if r.returncode: print("DOES NOT BUILD:", progs[have[k // 2]][0], r.stderr[-300:])
    jobs, what = [], []
    for i in have:
        for inp in progs[i][2]:
            for g in (arm, x86):
                jobs.append(["%s/%d.%s" % (t, i, g), ["sieve"] if "perf" in progs[i][0] else [], inp, ""])
            what.append((progs[i][0], os.path.basename(inp or "-")))
    json.dump(jobs, open(t + "/jobs", "w")); open(t + "/run.py", "w").write(RUN)
    cmd = ["python3", t + "/run.py", t + "/jobs", t + "/answers", "5" if linux else "8"]
    if linux: cmd = [os.path.join(root, "..", "bin", "heavy")] + cmd
    subprocess.run(cmd, cwd=root, check=True)
    got = json.load(open(t + "/answers"))
    names, bad, fell, status = set(), 0, 0, {}
    for k, (name, inp) in enumerate(what):
        same, a, b, diff, again = got[k]
        fell += again
        names.add(name)
        status[str(a)] = status.get(str(a), 0) + 1
        if same and a != "timeout": continue
        bad += 1
        if a == b == "timeout": print("both run longer than 100 s: %s on %s" % (name, inp))
        elif bad <= 40: print("DIFFERS: %s on %s: status %s and %s" % (name, inp, a, b), *diff, sep="\n   ")
    models = len([n for n in names if n.count("/") == 3])
    print("%s%s: %d programs (%d by models), %d runs, %d differ; exit statuses of arm64 %s"
          % ("Linux" if linux else "macOS", ", collections all the time" if often else "", len(names), models, len(what), bad, status))
    if fell: print("the emulator itself ended with SIGSEGV %d times and was asked again (a program of six instructions does so too: 7 of 3,000 runs)" % fell)
    print("PROGRAMS OK" if not bad and all(r.returncode == 0 for r in built) else "PROGRAMS FAILED")

main()
