"""Changes bits of machine code that the checker accepts nevertheless: the processor must then do the same as before.

usage: flips.py [--zc build/zc] [--irdump build/irdump] [--jobs 2] [--rounds 3] [--tries 20] [--modules 4] [--seed 1]      (on ARM64)

`meaning.py` compares only instructions that the compiler writes. Here `zcheck --flips` changes one or two bits in every function of the
modules of irgen.py until it finds a change that it accepts, so the instructions are ones that the compiler never writes, and the claim is
that they mean the same in their place. The words are changed in the executable, all functions at once, and it must print what it printed.
If not, the decoder (Zepto/Arm.lean) reads something in another way than the processor. Exit status 1 then."""
import concurrent.futures, os, platform, re, shutil, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

PARTS = 8
ZCHECK = os.environ.get("ZCHECK") or os.path.join(root, "proofs", ".lake", "build", "bin", "zcheck")


def places(dump, exe):
    """Where the code of each function of the dump stands in the executable; the words that the linker filled in are left open."""
    code, out, name, words, rels = open(exe, "rb").read(), {}, "", [], set()
    for l in open(dump):
        f = l.split()
        if f[:1] == ["func"]: name, words, rels = f[1], [], set()
        elif f[:1] == ["code"]: words = [int(w) for w in f[1:]]
        elif f[:1] == ["rel"] and len(f) == 5: rels.add(int(f[1]))
        elif f == ["end"] and words:
            pat = b"".join(b".{4}" if i in rels else re.escape(struct.pack("<I", w)) for i, w in enumerate(words))
            at = [m.start() for m in re.finditer(pat, code, re.S)]
            if len(at) == 1: out[name] = at[0]  # the same code twice: which is it?
    return code, out


def main():
    a, opt = sys.argv[1:], {"zc": "build/zc", "irdump": "build/irdump", "jobs": "2", "rounds": "3", "tries": "20", "modules": "4", "seed": "1"}
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        else: sys.exit(__doc__)
    zc, irdump = (os.path.abspath(opt[k]) for k in ("zc", "irdump"))
    tmp = tempfile.mkdtemp(prefix="flips-")
    kinds = {}

    def run(exe):
        try: r = subprocess.run([exe], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired: return "does not end"
        return (r.returncode, r.stdout)

    def one(k):
        base = os.path.join(tmp, f"m{k}")
        open(base + ".ir", "w").write(irgen.table(k, PARTS)[0] if k < PARTS else irgen.module(int(opt["seed"]) * 100000 + k, "darwin/arm64"))
        subprocess.run([irdump, base + ".ir", base + ".dump"], check=True)
        subprocess.run([zc, "link", base + ".ir", "-o", base], check=True)
        want = run(base)
        code, at = places(base + ".dump", base)
        old = {}
        for l in open(base + ".dump"):
            f = l.split()
            if f[:1] == ["func"]: name = f[1]
            elif f[:1] == ["code"]: old[name] = [int(w) for w in f[1:]]

        def changed(flips, what):
            exe, new = f"{base}-{what}", bytearray(code)
            for name, w, v in flips: new[at[name] + 4 * w:at[name] + 4 * w + 4] = struct.pack("<I", v)
            open(exe, "wb").write(new); os.chmod(exe, 0o755)
            if platform.system() == "Darwin": subprocess.run(["codesign", "-f", "-s", "-", exe], check=True, capture_output=True)
            r = run(exe); os.remove(exe)
            return r

        n, bad = 0, []
        for round_ in range(int(opt["rounds"])):
            r = subprocess.run([ZCHECK, "--flips", str(int(opt["seed"]) * 1000 + round_), opt["tries"], base + ".dump"], capture_output=True, text=True, check=True)
            flips = [(f[0], int(f[1]), int(f[2])) for f in map(str.split, r.stdout.splitlines()) if f[0] in at]
            n += len(flips)
            for name, w, v in flips: kinds[old[name][w] ^ v] = kinds.get(old[name][w] ^ v, 0) + 1
            if changed(flips, round_) == want: continue
            while len(flips) > 1:  # which one is it?
                half = flips[:len(flips) // 2]
                flips = half if changed(half, round_) != want else flips[len(flips) // 2:]
            name, w, v = flips[0]
            bad.append(f"{name}, word {w}: 0x{old[name][w]:08X} and 0x{v:08X} are the same for the checker, not for the processor"
                       if changed(flips, round_) != want else f"m{k}, round {round_}: only several changes together show a difference")
        return n, len(at), bad

    n = fns = bad = 0
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for k, m, out in ex.map(one, range(PARTS + int(opt["modules"]))):
            n, fns, bad = n + k, fns + m, bad + len(out)
            for l in out: print(l, flush=True)
    shutil.rmtree(tmp)
    print(f"{fns} functions, {n} accepted changes of {len(kinds)} kinds run on the processor, {bad} differences")
    sys.exit(1 if bad or not n else 0)


if __name__ == "__main__":
    main()
