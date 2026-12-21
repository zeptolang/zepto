"""How many mistakes planted into the optimizer and the code generator does the checker find?

usage: planted.py [--zc build/zc] [--jobs 2] [--ir DIR] [PATCH...]

Each patch (default: proofs/tests/planted/*.patch) goes into a copy of selfnative/; `irdump` is built from the copy and runs over the
IR of the programs below, `zcheck` looks at the result. A mistake is found if a function is not accepted that is accepted without the
patch. --ir DIR: more modules of IR (*.ir), for instance programs that are known to go wrong with a mistake.
Exit status 1 if one is not found, or if a patch does not fit the code any more."""
import concurrent.futures, glob, os, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
ZCHECK = os.path.join(root, "proofs", ".lake", "build", "bin", "zcheck")


def main():
    a, opt, patches = sys.argv[1:], {"zc": "build/zc", "jobs": "2", "ir": ""}, []
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--"): sys.exit(__doc__)
        else: patches.append(os.path.abspath(x))
    patches = patches or sorted(glob.glob(os.path.join(here, "planted", "*.patch")))
    zc = os.path.abspath(opt["zc"])
    more = sorted(glob.glob(os.path.join(opt["ir"], "*.ir"))) if opt["ir"] else []
    tmp = tempfile.mkdtemp(prefix="planted-")

    # the IR of the programs: the front end is not touched
    ir = os.path.join(tmp, "ir")
    os.mkdir(ir)
    keep = subprocess.run([sys.executable, os.path.join(here, "check.py"), "--zc", zc, "--keep", ir, "--random", "600", "tests", "examples", "self"],
                          cwd=root, capture_output=True, text=True)
    if keep.returncode: sys.exit(f"without a mistake: {keep.stdout[-2000:]}{keep.stderr[-2000:]}")
    modules = sorted(glob.glob(os.path.join(ir, "*.ir"))) + [os.path.abspath(p) for p in more]

    def one(patch):
        name = os.path.basename(patch)[:-6]
        dir = os.path.join(tmp, name)
        shutil.copytree(os.path.join(root, "selfnative"), os.path.join(dir, "selfnative"), ignore=shutil.ignore_patterns("tests"))
        r = subprocess.run(["patch", "-s", "-p1", "-d", dir, "-i", patch], capture_output=True, text=True)
        if r.returncode: return name, "the patch does not fit", 0, ""
        dump = os.path.join(dir, "irdump")
        r = subprocess.run(["sh", "proofs/dump/build.sh"], cwd=root, capture_output=True, text=True,
                           env=dict(os.environ, SRC=os.path.join(dir, "selfnative"), OUT=dump, ZC=zc))
        if r.returncode: return name, "does not build: " + (r.stdout + r.stderr)[-300:], 0, ""
        crashed, bad, first = 0, 0, ""
        for k in range(0, len(modules), 40):
            dumps = []
            for m in modules[k:k + 40]:
                out = os.path.join(dir, os.path.basename(m)[:-3] + ".dump")
                try: r = subprocess.run([dump, m, out], capture_output=True, text=True, timeout=60)
                except subprocess.TimeoutExpired: crashed += 1; continue
                if r.returncode: crashed += 1; first = first or f"{os.path.basename(m)}: irdump: {r.stderr.strip()[-200:]}"
                else: dumps.append(out)
            r = subprocess.run([ZCHECK, *dumps], capture_output=True, text=True)
            lines = r.stdout.splitlines()
            bad += int(lines[-1].split()[2]) if lines else len(dumps)
            first = first or next((l.replace(dir + "/", "") for l in lines[:-1] if not l.startswith(" ")), "") if r.returncode else first
            for d in dumps: os.remove(d)
        shutil.rmtree(dir)
        return name, "found" if bad or crashed else "NOT FOUND", bad + crashed, first

    missed = 0
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for name, what, n, first in ex.map(one, patches):
            if what != "found": missed += 1
            print(f"{name}: {what}" + (f" ({n} functions; {first[:230]})" if n else ""), flush=True)
    shutil.rmtree(tmp)
    print(f"{len(patches)} mistakes, {len(patches) - missed} found")
    sys.exit(1 if missed else 0)


if __name__ == "__main__":
    main()
