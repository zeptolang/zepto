"""How many mistakes planted into the optimizer and the code generator does the checker find?

usage: planted.py [--zc build/zc] [--jobs 2] [--wild 400] [--only wild] [--more PATH] [PATCH...]

Each patch (default: proofs/tests/planted/*.patch) goes into a copy of compiler/native/; `irdump` is built from the copy and runs over IR,
`zcheck` looks at the result. A mistake is found if a function is not accepted (without the patch all are). First --wild modules that
irgen.py makes for the optimizer; if they do not show it, tests/, examples/, the compiler itself and 600 random programs (--more PATH:
these programs besides; --only wild: no programs). What none of these shows is tried with the program that its author wrote to show it, the
"witness" beside the patch (NAME.zepto, a folder NAME, or NAME.ir where the front end never writes such code). A mistake that only its witness
shows is found by the checker, but only when a program like it comes by. Exit status 1 if a mistake is not found, or if a patch does not
fit the code any more. The programs 18, 19 and 24 have no patch any more: since no register is for arguments only, and a value from below
counts from the start of its block, those lines of regalloc.zepto change nothing (the same goes for the former 14)."""
import concurrent.futures, glob, os, shutil, subprocess, sys, tempfile, threading

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

ZCHECK = os.environ.get("ZCHECK") or os.path.join(root, "proofs", ".lake", "build", "bin", "zcheck")


def main():
    a, opt, patches = sys.argv[1:], {"zc": "build/zc", "jobs": "2", "wild": "400", "more": "", "only": ""}, []
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--"): sys.exit(__doc__)
        else: patches.append(os.path.abspath(x))
    patches = patches or sorted(glob.glob(os.path.join(here, "planted", "*.patch")))
    zc = os.path.abspath(opt["zc"])
    tmp = tempfile.mkdtemp(prefix="planted-")
    wild = os.path.join(tmp, "wild")
    os.mkdir(wild)
    for k in range(int(opt["wild"])): open(os.path.join(wild, f"wild{k}.ir"), "w").write(irgen.wild(k))
    lock, programs = threading.Lock(), []

    def the_programs():  # their IR; the front end is not touched by the mistakes
        with lock:
            if not programs:
                ir = os.path.join(tmp, "ir")
                r = subprocess.run([sys.executable, os.path.join(here, "check.py"), "--zc", zc, "--keep", ir, "--jobs", opt["jobs"], "--random", "600",
                                    "tests", "examples", "compiler/front"] + ([opt["more"]] if opt["more"] else []), cwd=root, capture_output=True, text=True)
                if r.returncode: raise SystemExit(f"without a mistake: {r.stdout[-2000:]}{r.stderr[-2000:]}")
                programs.extend(sorted(glob.glob(os.path.join(ir, "*.ir"))))
        return programs

    def look(dir, modules):
        """How many functions of the modules are refused (or make irdump fail), and the first."""
        n, first = 0, ""
        for k in range(0, len(modules), 40):
            dumps = []
            for m in modules[k:k + 40]:
                out = os.path.join(dir, os.path.basename(m)[:-3] + ".dump")
                try: r = subprocess.run([os.path.join(dir, "irdump"), m, out], capture_output=True, text=True, timeout=60)
                except subprocess.TimeoutExpired: n += 1; first = first or f"{os.path.basename(m)}: irdump does not end"; continue
                if r.returncode: n += 1; first = first or f"{os.path.basename(m)}: irdump: {r.stderr.strip()[-200:]}"
                else: dumps.append(out)
            r = subprocess.run([ZCHECK, *dumps], capture_output=True, text=True)
            lines = r.stdout.splitlines()
            n += int(lines[-1].split()[2]) if lines else len(dumps)
            if r.returncode: first = first or next((l.replace(dir + "/", "") for l in lines[:-1] if not l.startswith(" ")), "")
            for d in dumps: os.remove(d)
        return n, first

    def one(patch):
        if not os.path.exists(patch): sys.exit(f"{patch}: no such file")
        name = os.path.basename(patch)[:-6]
        dir = os.path.join(tmp, name)
        shutil.copytree(os.path.join(root, "compiler/native"), os.path.join(dir, "compiler/native"), ignore=shutil.ignore_patterns("tests"))
        r = subprocess.run(["patch", "-s", "-p1", "-d", dir, "-i", patch], capture_output=True, text=True)
        if r.returncode: return name, "the patch does not fit", "", 0, ""
        r = subprocess.run(["sh", "proofs/dump/build.sh"], cwd=root, capture_output=True, text=True,
                           env=dict(os.environ, SRC=os.path.join(dir, "compiler/native"), OUT=os.path.join(dir, "irdump"), ZC=zc))
        if r.returncode: return name, "does not build: " + (r.stdout + r.stderr)[-300:], "", 0, ""
        for where in ("wild", "programs") if not opt["only"] else (opt["only"],):
            n, first = look(dir, sorted(glob.glob(os.path.join(wild, "*.ir"))) if where == "wild" else the_programs())
            if n: break
        if not n:
            where, w = "witness", next((p for p in (patch[:-6] + e for e in (".ir", ".zepto", "")) if os.path.exists(p)), None)
            if w:
                ir = os.path.join(dir, "witness.ir")
                if w.endswith(".ir"): shutil.copy(w, ir)
                else: subprocess.run([zc, "emit-ir", w, "-o", ir], check=True)
                good, _ = look(tmp, [ir])
                n, first = look(dir, [ir])
                if good: n, first = 0, "the witness is refused without the mistake as well"
        shutil.rmtree(dir)
        return name, "found" if n else "NOT FOUND", where, n, first

    shutil.copy(os.path.join(root, "build", "irdump"), os.path.join(tmp, "irdump"))
    n, first = look(tmp, sorted(glob.glob(os.path.join(wild, "*.ir"))))
    if n: sys.exit(f"without a mistake: {n} functions of the wild modules are refused, the first: {first}")
    missed, by = 0, {}
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for name, what, where, n, first in ex.map(one, patches):
            if what != "found": missed += 1
            by[where] = by.get(where, 0) + (what == "found")
            print(f"{name}: {what}" + (f" ({where}: {n} functions; {first[:200]})" if n else ""), flush=True)
    shutil.rmtree(tmp)
    print(f"{len(patches)} mistakes, {len(patches) - missed} found (" + ", ".join(f"{k}: {n}" for k, n in by.items() if k) + ")")
    sys.exit(1 if missed else 0)


if __name__ == "__main__":
    main()
