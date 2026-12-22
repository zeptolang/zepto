"""Is the meaning that the proof gives to the instructions that of the processor?

usage: meaning.py [--x86] [--zc build/zc] [--irdump build/irdump] [--jobs 2] [--modules 40] [--seed 1] [--keep DIR]      (on ARM64)

Each module (irgen.py: a table of every operation with awkward values, and random ones) is built with `zc link` and run. `zmean`
(Meaning.lean) runs it twice more in Lean: the IR before `optimize`, and the words of the machine code as Arm.lean reads them. All three
must print the same numbers. --x86: the same for x86-64, run by Rosetta; --zc is then a compiler with that generator. The words that irdump wrote down must also stand in the executable: what is checked is what runs.
Exit status 1 on any difference."""
import concurrent.futures, os, re, shutil, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

ZMEAN = os.path.join(root, "proofs", ".lake", "build", "bin", "zmean")


def words_missing(dump, exe):
    """The functions of a dump whose words are not in the executable (the words with addresses are left open)."""
    code, missing, name = open(exe, "rb").read(), [], ""
    words, rels = [], set()
    for l in open(dump):
        f = l.split()
        if f[:1] == ["func"]: name, words, rels = f[1], [], set()
        elif f[:1] == ["code"]: words = [int(w) for w in f[1:]]
        elif f[:1] == ["rel"] and len(f) == 5: rels.add(int(f[1]))
        elif f == ["end"] and words:
            pat, run = b"", []
            for i, w in enumerate(words + [None]):
                if w is not None and i not in rels: run.append(struct.pack("<I", w)); continue
                pat += re.escape(b"".join(run)) + (b".{4}" if w is not None else b""); run = []
            if not re.search(pat, code, re.S): missing.append(name)
    return missing


def main():
    a, opt = sys.argv[1:], {"zc": "build/zc", "irdump": "build/irdump", "jobs": "2", "modules": "40", "seed": "1", "keep": ""}
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        else: sys.exit(__doc__)
    zc, irdump = (os.path.abspath(opt[k]) for k in ("zc", "irdump"))
    tmp = opt["keep"] or tempfile.mkdtemp(prefix="meaning-")
    os.makedirs(tmp, exist_ok=True)
    first = int(opt["seed"]) * 100000

    def one(k):
        base = os.path.join(tmp, "table" if k < 0 else str(first + k))
        text, calls = irgen.table() if k < 0 else (irgen.module(first + k, "darwin/arm64"), None)
        open(base + ".ir", "w").write(text)
        for cmd in ([irdump, base + ".ir", base + ".dump"], [zc, "link", base + ".ir", "-o", base + ".exe"]):
            r = subprocess.run(cmd, capture_output=True, text=True)
            if r.returncode: return 0, [f"{base}: {os.path.basename(cmd[0])}: {r.stderr.strip()[-300:]}"]
        want = subprocess.run([base + ".exe"], capture_output=True, text=True, timeout=60).stdout.split()
        r = subprocess.run([ZMEAN, base + ".ir", base + ".dump"], capture_output=True, text=True)
        got, out = {l.split()[0]: l.split()[1:] for l in r.stdout.splitlines()}, []
        for what in ("ir", "code"):
            g = got.get(what, [])
            if g == want and want: continue
            bad = next((i for i, (x, y) in enumerate(zip(g, want)) if x != y), min(len(g), len(want)))
            out.append(f"{base}: {what}: result {bad} of {len(want)}: {g[bad:bad + 1]}, the processor {want[bad:bad + 1]}"
                       + (f" for {calls[bad][0].text().splitlines()[7:-1]} {calls[bad][1]}" if calls and bad < len(calls) else "") + r.stderr[-300:])
        out += [f"{base}: the executable has other words for {n}" for n in words_missing(base + ".dump", base + ".exe")]
        return len(want), out

    n = bad = 0
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for k, out in ex.map(one, range(-1, int(opt["modules"]))):
            n += k
            for l in out: print(l); bad += 1
    if not opt["keep"]: shutil.rmtree(tmp)
    print(f"{int(opt['modules']) + 1} modules, {n} results compared, {bad} differences")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
