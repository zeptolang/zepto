"""Runs the checker over what the compiler really did with many programs.

usage: check.py [--x86] [--zc build/zc] [--irdump build/irdump] [--jobs 2] [--sample K] [--random N] [--seed S] [--keep DIR] [--exe] [PATH...]

PATH: a program, a folder of programs, or a module that is already IR (*.ir). --random N: N random programs (tests/native/rand.py).
For each, `zc emit-ir` writes the IR, `irdump` (proofs/dump) runs the compiler's own optimizer and code generator over it
and writes down every step, `zcheck` (proofs/Main.lean) decides whether each step kept the meaning.
--x86: the code for x86-64 (build/irdump-x86 and build/rt_amd64.elf, both from proofs/dump/build-x86.sh).
--exe: of each program zc makes the executable, too, and its code must be that of the dump, function for function (words.py); not of a module of
IR, which may call what no runtime has.
A program that the front end refuses is not checked at all. So only those may be refused that are meant to be (the folders of REFUSED) and those
that REFUSED names one by one; there is no number of others that is let through. Exit status 1 if any function is not accepted, if one of the IR was
not looked at, if the executable has other code, if `zc` ends with anything but 0 or 1 (that is no refusal), if another program of
this checkout is refused, or if one that should be is not."""
import concurrent.futures, importlib.util, os, re, shutil, subprocess, sys, tempfile

from words import differs

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
ZCHECK = os.environ.get("ZCHECK", os.path.join(root, "proofs", ".lake", "build", "bin", "zcheck"))
LIMIT = 120  # seconds for one run of it, some tens of programs; it takes a few, but code with a wrong jump can have millions of ways through it

# What the front end refuses, seen from the top of the checkout: everything in a folder named here (with / at its end) or with the name `errors`, but
# for TAKEN, and single programs where right ones lie beside them.
TAKEN = {"tests/errors/early.zepto"}  # right, with warnings
REFUSED = {
    "tests/oracle/tests/no/": "on purpose: the programs that the interpreter must refuse",
    "tests/fuzz/found/32-row-copy-loop.zepto": "on purpose: a change that would be lost",
    "tests/fuzz/found/32-row-copy-method.zepto": "on purpose: a change that would be lost",
    "tests/fuzz/found/32-row-copy-optional.zepto": "on purpose: a change that would be lost",
    "tests/fuzz/corpus/tests_web_store.zepto": "rightly: text for the fuzzer, older than the error for a change that would be lost",
    "tests/rename/compat/other_order.zepto": "on purpose: its own type in place of a built-in one",
    "tests/rename/compat/own_date.zepto": "on purpose: its own type in place of a built-in one",
    "tests/rename/compat/own_request.zepto": "on purpose: its own type in place of a built-in one",
    "tests/rename/compat/own_response.zepto": "on purpose: its own type in place of a built-in one",
    # These should compile. Whoever repairs one takes its line out.
    "tests/fuzz/found/30-if-branch-set.zepto": "a fault: `{3}` as the value of a branch is read as a block",
    "tests/rename/found/type_named_gcd.zepto": "a fault: KNOWN-ISSUES.md, a type with the name of a built-in function",
    "tests/oracle/tests/ok/b_values.zepto": "open: `divmod` of two floats (tests/oracle/FOUND.md, 12)",
}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def whole(items, top):
    """The programs, where a folder below `top` that has a main.zepto is one program, whatever else lies in it (tests/files/shop has files that a
    build of the folder leaves out, and diff.py takes it apart for them)."""
    out = []
    for i in items:
        d, found = os.path.dirname(i), i
        while len(d) > len(top.rstrip("/")):
            if os.path.isfile(os.path.join(d, "main.zepto")): found = d
            d = os.path.dirname(d)
        if found not in out: out.append(found)
    return out


def main():
    a, opt, paths = sys.argv[1:], {"zc": "build/zc", "irdump": "build/irdump", "jobs": "2", "sample": "0", "random": "0", "seed": "1", "keep": ""}, []
    x86, exe = "--x86" in a, "--exe" in a
    if exe: a.remove("--exe")
    if x86: a.remove("--x86"); opt["irdump"] = "build/irdump-x86"
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--"): sys.exit(__doc__)
        else: paths.append(x)
    zc, irdump = (os.path.abspath(opt[k]) for k in ("zc", "irdump"))
    sys.argv = sys.argv[:1]
    zdiff = load("zdiff", os.path.join(root, "tests", "native", "diff.py"))
    items = []
    for p in paths:
        if p.endswith(".ir"): items.append(p)
        elif os.path.isfile(p) or any(f == "main.zepto" for f in os.listdir(p)): items.append(p)
        else: items += whole(zdiff.programs(p, True), p)
    if int(opt["sample"]): items = items[::max(1, len(items) // int(opt["sample"]))]
    if int(opt["random"]):
        zrand = load("zrand", os.path.join(root, "tests", "native", "rand.py"))
        n, k = int(opt["random"]), 50
        items += [("random", list(range(j, min(j + k, n)))) for j in range(0, n, k)]
    keep = opt["keep"]
    tmp = keep or tempfile.mkdtemp(prefix="zcheck-")
    os.makedirs(tmp, exist_ok=True)
    target = ["--target", "linux/amd64"] if x86 else []
    refused, crashed, wanted = [], [], {}  # wanted: how many functions each dump has

    def dump(i):
        item, base = items[i], os.path.join(tmp, f"p{i}")
        ir = base + ".ir"
        if isinstance(item, tuple):
            src = base + ".zepto"
            open(src, "w").write(zrand.bundle(opt["seed"], item[1]))
        elif item.endswith(".ir"): src, ir = None, item
        elif not item.endswith(".zepto") and os.path.isfile(item):
            src = base + ".zepto"
            shutil.copyfile(item, src)
        else: src = item
        if src:
            r = subprocess.run([zc, "emit-ir", src, "-o", ir, *target], capture_output=True, text=True, errors="backslashreplace")
            if r.returncode or not os.path.exists(ir):  # it refuses with 1; anything else (a signal, a fault of its own, no IR) is no refusal
                if r.returncode == 1: refused.append(item)
                else: crashed.append((item, f"zc emit-ir ended with {r.returncode}{'' if r.returncode else ' and wrote nothing'}: {r.stderr[-200:]}"))
                return None
        r = subprocess.run([irdump, ir, base + ".dump"] + ([os.path.join(root, "build", "rt_amd64.elf")] if x86 else []), capture_output=True, text=True)
        if r.returncode:
            crashed.append((item, r.stderr[-200:]))
            return None
        names, seen = (sorted(re.findall(r"^func (.*)$", open(p).read(), re.M)) for p in (ir, base + ".dump"))
        if names != seen: crashed.append((item, f"{len(names)} functions in the IR, {len(seen)} in the dump, the difference: {sorted(set(names) ^ set(seen))[:5]}"))
        wanted[base + ".dump"] = len(names)
        if exe and src:
            r = subprocess.run([zc, "build", src, "-o", base, *target], capture_output=True, text=True)
            other = r.stderr[-200:] or "no executable" if r.returncode else differs(base + ".dump", base, x86)
            if other: crashed.append((item, f"the executable that {opt['zc']} makes has other code than the dump: {other}"))
            if not r.returncode: os.remove(base)
        if src and not keep: os.remove(ir)
        return base + ".dump"

    def batch(ids):
        dumps = {d: items[i] for i in ids for d in [dump(i)] if d}
        if not dumps: return 0, 0, 0, []
        try: r = subprocess.run([ZCHECK, *dumps], capture_output=True, text=True, timeout=LIMIT)
        except subprocess.TimeoutExpired as e:  # what it refused before that says more
            return 0, 1, 0, (e.stdout or b"").decode(errors="replace").splitlines()[:5] + [f"zcheck gave no answer within {LIMIT} s, so this counts as not accepted: one of {' '.join(dumps)[:300]}"]
        lines, out = r.stdout.splitlines(), []
        if r.returncode not in (0, 1) or not lines: return 0, 1, 0, [f"zcheck ended with {r.returncode}: {r.stderr[-300:]}"]
        for l in lines[:-1]:
            for d, item in dumps.items(): l = l.replace(d + ":", f"{item if isinstance(item, str) else f'random {item[1][0]}..'}:")
            out.append(l)
        n = [int(w) for w in lines[-1].replace(",", "").split() if w.isdigit()]
        if n[0] != sum(wanted[d] for d in dumps): crashed.append((", ".join(dumps)[:300], f"zcheck looked at {n[0]} functions of {sum(wanted[d] for d in dumps)}"))
        if not keep:
            for d in dumps: os.remove(d)
        return n[0], n[1], n[2], out

    k = 20
    fn = bad = tries = 0
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for f, b, t, out in ex.map(batch, [range(j, min(j + k, len(items))) for j in range(0, len(items), k)]):
            fn, bad, tries = fn + f, bad + b, tries + t
            for l in out: print(l)
    if not keep: shutil.rmtree(tmp)
    for item, m in crashed: print(f"failed: {item}: {m}")
    path = lambda i: os.path.relpath(i, root) if isinstance(i, str) else "tests/native/rand.py"
    no = {path(i) for i in refused}
    wrong = lambda p: p not in TAKEN and (p in REFUSED or "errors" in p.split(os.sep) or any(d.endswith("/") and p.startswith(d) for d in REFUSED))
    for p in sorted(no):
        if not p.startswith("..") and not wrong(p): print(f"the front end refuses {p}, so nothing of it is checked: a fault, or a line in REFUSED (check.py)"); bad += 1
    for p in sorted({path(i) for i in items} - no - {path(i) for i, _ in crashed}):
        if not p.startswith("..") and wrong(p): print(f"the front end takes {p}, which it should refuse (REFUSED in check.py): a fault, or take the line out"); bad += 1
    print(f"{len(items)} programs ({len(refused)} refused by the front end), {fn} functions, {bad} not accepted, {tries} with try")
    sys.exit(1 if bad or crashed or not fn else 0)


if __name__ == "__main__":
    main()
