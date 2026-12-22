"""Is the meaning that the proof gives to the instructions that of the processor?

usage: meaning.py [--zc build/zc] [--irdump build/irdump] [--jobs 2] [--modules 20] [--seed 1] [--keep DIR]      (on ARM64)

Each module (irgen.py: a table of every operation with awkward values, and random ones) is built with `zc link` and run. `zmean`
(Meaning.lean) runs it twice more in Lean: the IR before `optimize`, and the words of the machine code as Arm.lean reads them. All three
must print the same numbers. The words that irdump wrote down must also stand in the executable: what is checked is what runs.
Exit status 1 on any difference."""
import concurrent.futures, os, re, shutil, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

PARTS = 8  # of the table, to run them side by side
ZMEAN = os.environ.get("ZMEAN") or os.path.join(root, "proofs", ".lake", "build", "bin", "zmean")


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


def untested(words):
    """Patterns and condition codes that Zepto/Arm.lean gives a meaning and that no compared code contains."""
    text, mask, pats = open(os.path.join(here, "..", "Zepto", "Arm.lean")).read(), None, []
    for n, l in enumerate(text.splitlines(), 1):
        pats += [(n, int(m[1], 16), int(m[2], 16)) for m in re.finditer(r"\bw &&& 0x([0-9A-F]+) [=≠] 0x([0-9A-F]+)", l)]
        m = re.search(r"match w &&& 0x([0-9A-F]+) with", l)
        if m: mask = int(m[1], 16)
        elif mask is not None and l.strip().startswith("| _"): mask = None
        elif mask is not None: pats += [(n, mask, int(v, 16)) for v in re.findall(r"\| 0x([0-9A-F]+)(?= [|=]|\s*$)", l)]
    codes = {w & 15 for w in words if w >> 24 == 0x54} | {w >> 12 & 15 for w in words if w & 0xFFE00C00 == 0x9A800000} \
        | {w >> 12 & 15 ^ 1 for w in words if w & 0xFFFF0FE0 == 0x9A9F07E0}
    known = {int(k) for k in re.search(r"def condCodes : List Nat := \[([\d, ]+)\]", text).group(1).split(",")}
    return len(pats) + len(known), [f"Zepto/Arm.lean:{n}: no compared code contains 0x{v:08X} under 0x{m:08X}" for n, m, v in pats
                                    if not any(w & m == v for w in words)] + [f"Zepto/Arm.lean: no compared code uses condition {k}" for k in sorted(known - codes)]


def main():
    a, opt = sys.argv[1:], {"zc": "build/zc", "irdump": "build/irdump", "jobs": "2", "modules": "20", "seed": "1", "keep": ""}
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        else: sys.exit(__doc__)
    zc, irdump = (os.path.abspath(opt[k]) for k in ("zc", "irdump"))
    tmp = opt["keep"] or tempfile.mkdtemp(prefix="meaning-")
    os.makedirs(tmp, exist_ok=True)
    first = int(opt["seed"]) * 100000

    def one(k):
        base = os.path.join(tmp, f"table{-k}" if k < 0 else str(first + k))
        text, calls = irgen.table(-k - 1, PARTS) if k < 0 else (irgen.module(first + k, "darwin/arm64"), None)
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
        words.update(int(w) for l in open(base + ".dump") if l.startswith("code ") for w in l.split()[1:])
        return len(want), out

    n, bad, words = 0, 0, set()
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for k, out in ex.map(one, range(-PARTS, int(opt["modules"]))):
            n += k
            for l in out: print(l); bad += 1
    if not opt["keep"]: shutil.rmtree(tmp)
    k, out = untested(words)
    for l in out: print(l); bad += 1
    print(f"{int(opt['modules']) + PARTS} modules, {n} results compared, {k} patterns of the decoder, {bad} differences")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
