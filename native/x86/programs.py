"""Programs of Zepto on x86-64 against ARM64. On the Mac, from the working copy:

    python3 native/x86/programs.py ZEPTO BENCH LANGBENCH [--linux] [--often]

ZEPTO is a compiler for the container that knows ZEPTO_C (branch release), BENCH the folder zepto-bench, LANGBENCH the
folder langbench. Every program of tests/native, tests, examples and BENCH/results is written as C, built for both
processors with the runtime in this copy and run on all inputs of its task: stdout, stderr and the exit status must be
equal. --linux: the Linux builds, run in the container (x86-64 through the emulator of its kernel); else those of macOS
(Rosetta). --often: the x86-64 build collects garbage all the time (GC=often in rtlib.sh)."""
import glob, json, os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(here + "/../..")
RUN = r'''
import json, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
jobs = json.load(open(sys.argv[1])); n = int(sys.argv[3])
def one(j):
    exe, args, inp, cwd = j
    d = tempfile.mkdtemp()
    if cwd: shutil.copytree(cwd, d, dirs_exist_ok=True)
    try:
        p = subprocess.run([exe] + args, stdin=open(inp, "rb") if inp else subprocess.DEVNULL, capture_output=True, timeout=240, cwd=d,
                           env={"PATH": "/usr/bin:/bin", "TZ": "UTC", "ZEPTO_STACK_MB": "64"})
        r = [p.stdout.hex(), p.stderr.hex(), p.returncode]
    except subprocess.TimeoutExpired: r = ["", "", "timeout"]
    shutil.rmtree(d, ignore_errors=True)
    return r
with ThreadPoolExecutor(n) as ex: json.dump(list(ex.map(one, jobs)), open(sys.argv[2], "w"))
'''

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    linux, often = "--linux" in sys.argv, "--often" in sys.argv
    zepto, bench, lang = [os.path.abspath(a) for a in args]
    dx = os.path.join(root, "..", "bin", "dx")
    t = os.path.join(root, "build", "x86-programs")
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
    names, bad, status = set(), 0, {}
    for k, (name, inp) in enumerate(what):
        a, b = got[2 * k], got[2 * k + 1]
        names.add(name)
        status[str(a[2])] = status.get(str(a[2]), 0) + 1
        if a != b or a[2] == "timeout":
            bad += 1
            if bad <= 12:
                print("DIFFERS: %s on %s: status %s and %s" % (name, inp, a[2], b[2]))
                for s in (0, 1):
                    x, y = bytes.fromhex(a[s]), bytes.fromhex(b[s])
                    if x != y:
                        n = next((n for n in range(min(len(x), len(y))) if x[n] != y[n]), min(len(x), len(y)))
                        print("   %s at byte %d: arm64 %r, x86-64 %r" % (("stdout", "stderr")[s], n, x[max(0, n - 30):n + 60], y[max(0, n - 30):n + 60]))
    models = len([n for n in names if n.count("/") == 3])
    print("%s%s: %d programs (%d by models), %d runs, %d differ; exit statuses of arm64 %s"
          % ("Linux" if linux else "macOS", ", collections all the time" if often else "", len(names), models, len(what), bad, status))
    print("PROGRAMS OK" if not bad and all(r.returncode == 0 for r in built) else "PROGRAMS FAILED")

main()
