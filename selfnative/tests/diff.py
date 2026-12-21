"""Byte-for-byte comparison of the two back halves of the native compiler (see diff.sh).

usage: diff.py ZEPTO SELFNATIVE RUNTIME [--bench DIR] [--random N] [--seed S] [--sample K] [--jobs J] [--keep DIR]

For every program of the corpus that the Go generator builds into machine code, and for both targets,
`ZEPTO_TARGET=T zepto build --native --emit-ir IR -o A PROGRAM` writes the executable of the Go back half
(native.Build) and the text of the module before it; `selfnative IR RUNTIME B` writes the executable
of the back half in Zepto. A and B must be the same bytes. Programs that the Go generator does not
build (refused by the checker, `native: ... is not supported yet`) are counted apart, per set.
Prints "SET TARGET: совпало N из M" per set and target, then the total, and "НЕПОЛНЫЙ ПРОГОН" when a set
was missing or cut down. Exit status 1 on any difference, 3 when everything matched but the run was
incomplete, 0 otherwise."""
import concurrent.futures, importlib.util, os, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    a = sys.argv[1:]
    if len(a) < 3:
        sys.exit(__doc__)
    zepto, selfnative, runtime = (os.path.abspath(x) for x in a[:3])
    bench, nrand, seed, sample, jobs, keep = None, 3000, "1", None, 3, None
    i = 3
    while i < len(a):
        if a[i] == "--bench": bench = a[i + 1]
        elif a[i] == "--random": nrand = int(a[i + 1])
        elif a[i] == "--seed": seed = a[i + 1]
        elif a[i] == "--sample": sample = int(a[i + 1])
        elif a[i] == "--jobs": jobs = int(a[i + 1])
        elif a[i] == "--keep": keep = os.path.abspath(a[i + 1])
        else: sys.exit(__doc__)
        i += 2
    sys.argv = [sys.argv[0]]
    zdiff = load("zdiff", os.path.join(root, "tests", "native", "diff.py"))
    zrand = load("zrand", os.path.join(root, "tests", "native", "rand.py"))
    incomplete = []
    sets = []  # (name, [(label, kind, source)]); kind: "path" or "text"
    corpus = zdiff.programs(os.path.join(root, "tests"), True) + zdiff.programs(os.path.join(root, "examples"), True)
    corpus += sorted(os.path.join(root, "tests", "native", "web", f) for f in os.listdir(os.path.join(root, "tests", "native", "web")) if f.endswith(".zepto"))
    corpus += [os.path.join(root, "self"), os.path.join(root, "selfnative")]
    sets.append(("tests+examples", [(os.path.relpath(p, root), "path", p) for p in corpus]))
    if bench and os.path.isdir(bench):
        sets.append(("models", [(os.path.relpath(p, bench), "path", p) for p in zdiff.programs(bench, True)]))
    else:
        incomplete.append("no programs of models (--bench)")
    k = 50
    ids = list(range(nrand))
    sets.append((f"random(seed {seed})", [(f"seed {seed} programs {b[0]}..{b[-1]}", "text", zrand.bundle(seed, b))
                                          for b in (ids[j:j + k] for j in range(0, nrand, k))]))
    if nrand < 3000:
        incomplete.append(f"only {nrand} random programs")
    if sample:
        sets = [(n, items[::max(1, len(items) // sample)]) for n, items in sets]
        incomplete.append(f"a sample of about {sample} per set")
    if keep:
        os.makedirs(keep, exist_ok=True)

    def one(item, target):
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
            ir, ga, sb = os.path.join(t, "p.ir"), os.path.join(t, "a.out"), os.path.join(t, "b.out")
            env = dict(os.environ, ZEPTO_TARGET=target)
            try:
                r = subprocess.run([zepto, "build", "--native", "--emit-ir", ir, "-o", ga, path], env=env, capture_output=True, timeout=600)
            except subprocess.TimeoutExpired:
                return "unbuilt", "timeout"
            if r.returncode != 0 or not os.path.exists(ga):
                return "unbuilt", "unsupported" if r.returncode == 4 else "refused"
            r = subprocess.run([selfnative, ir, runtime, sb], capture_output=True, timeout=600)
            if r.returncode != 0:
                detail = "selfnative failed: " + r.stderr.decode(errors="replace").strip()[:300]
            else:
                x, y = open(ga, "rb").read(), open(sb, "rb").read()
                if x == y:
                    return "same", ""
                at = next((n for n in range(min(len(x), len(y))) if x[n] != y[n]), min(len(x), len(y)))
                detail = f"differ at byte {at} (sizes {len(x)} and {len(y)})"
            if keep:
                base = os.path.join(keep, f"{len(os.listdir(keep))}-" + target.replace("/", "-"))
                shutil.copyfile(ir, base + ".ir")
                shutil.copyfile(ga, base + ".go")
                if os.path.exists(sb): shutil.copyfile(sb, base + ".zepto")
            return "different", detail

    total_same = total = 0
    bad = False
    for name, items in sets:
        for target in ["linux/arm64", "darwin/arm64"]:
            count = {"same": 0, "different": 0, "unbuilt": 0}
            why = {}
            with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
                for item, (res, detail) in zip(items, pool.map(lambda it: one(it, target), items)):
                    count[res] += 1
                    if res == "unbuilt":
                        why[detail] = why.get(detail, 0) + 1
                    elif res == "different":
                        bad = True
                        print(f"DIFFERENT {target} {item[0]}: {detail}", flush=True)
            m = count["same"] + count["different"]
            total_same += count["same"]
            total += m
            notes = ", ".join(f"{k} {v}" for k, v in sorted(why.items()))
            print(f"{name} {target}: совпало {count['same']} из {m}" + (f" (не собраны генератором на Go: {notes})" if notes else ""), flush=True)
    print(f"всего: совпало {total_same} из {total}")
    if incomplete:
        print("НЕПОЛНЫЙ ПРОГОН: " + "; ".join(incomplete))
    if bad:
        print("SELFNATIVE DIFF FAILED")
        sys.exit(1)
    if incomplete:
        sys.exit(3)
    print("SELFNATIVE DIFF OK")


main()
