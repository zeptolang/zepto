"""As meaning.py, for x86-64: is the meaning that X86.lean gives to the instructions that of a processor?

usage: meaning_x86.py --home DIR [--irdump build/irdump-x86] [--rt build/rt_amd64.elf] [--on darwin,linux] [--jobs 2] [--modules 20] [--seed 1] [--keep DIR]

DIR: a checkout with the generator for x86-64, its compiler in build/zc or build/final/zc and the runtime native/rt/rt_amd64.elf.
Each module of irgen.py is linked for x86-64 and run, on a Mac by Rosetta (darwin) and in the Linux container (linux, ../bin/dx), whose
emulator is another one. `zmean` runs it twice more in Lean: the IR before `optimize`, and the bytes of the machine code. All must print the same
numbers, and the bytes that irdump wrote down must stand in the executables. Then: every form of an instruction that the decoder accepts
(`zmean --forms`) must occur in this code (`zmean --used`). Exit status 1 on any difference."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

PARTS = 8
ZMEAN = os.path.join(root, "proofs", ".lake", "build", "bin", "zmean")
RUN = {"darwin": ["arch", "-x86_64"], "linux": [os.path.join(root, "..", "bin", "dx")]}
NOT_RUN = {"0f b"}  # UD2 ends the program


def bytes_missing(dump, exe):
    """The functions of a dump whose bytes are not in the executable (the 4 bytes of an address are left open)."""
    image, missing = open(exe, "rb").read(), []
    for f in open(dump).read().split("\nend\n"):
        code = re.search(r"^code ([\d ]+)$", f, re.M)
        if not code: continue
        code = bytes(map(int, code[1].split()))
        opened = {int(at) + k for at in re.findall(r"^rel (\d+) ", f, re.M) for k in range(4)}
        if not re.search(b"".join(b"." if i in opened else re.escape(code[i:i + 1]) for i in range(len(code))), image, re.S):
            missing.append(re.search(r"^func (.*)$", f, re.M)[1])
    return missing


def main():
    a, opt = sys.argv[1:], {"home": "", "irdump": "build/irdump-x86", "rt": "build/rt_amd64.elf", "on": "darwin,linux", "jobs": "2", "modules": "20", "seed": "1", "keep": ""}
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        else: sys.exit(__doc__)
    if not opt["home"]: sys.exit(__doc__)
    zc = next((p for p in (os.path.abspath(os.path.join(opt["home"], d)) for d in ("build/final/zc", "build/zc")) if os.path.exists(p)), "zc")
    irdump, rt, systems = os.path.abspath(opt["irdump"]), os.path.abspath(opt["rt"]), opt["on"].split(",")
    tmp = os.path.abspath(opt["keep"] or tempfile.mkdtemp(prefix="meaning-", dir=os.path.join(root, "build")))  # where the container sees it
    os.makedirs(tmp, exist_ok=True)
    first = int(opt["seed"]) * 100000

    def one(k):
        base = os.path.join(tmp, f"table{-k}" if k < 0 else str(first + k))
        text, calls = irgen.table(-k - 1, PARTS, "darwin/amd64") if k < 0 else (irgen.module(first + k, "darwin/amd64"), None)
        open(base + ".ir", "w").write(text)
        r = subprocess.run([irdump, base + ".ir", base + ".dump", rt], capture_output=True, text=True)
        if r.returncode: return 0, [f"{base}: irdump: {r.stderr.strip()[-300:]}"]
        r = subprocess.run([ZMEAN, base + ".ir", base + ".dump"], capture_output=True, text=True)
        out, lean = [], {l.split()[0]: l.split()[1:] for l in r.stdout.splitlines()}
        for system in systems:
            ir, exe = f"{base}.{system}.ir", f"{base}.{system}"
            open(ir, "w").write(text.replace("target darwin/amd64", f"target {system}/amd64"))
            l = subprocess.run([zc, "link", ir, "-o", exe], cwd=opt["home"], capture_output=True, text=True)
            if l.returncode: out.append(f"{base}: link: {l.stderr.strip()[-300:]}"); continue
            for _ in range(3):  # the emulator of the container kills a program now and then, before it writes anything
                want = subprocess.run(RUN[system] + [exe], capture_output=True, text=True, timeout=120).stdout.split()
                if want: break
            for what in ("ir", "code"):
                g = lean.get(what, [])
                if g == want and want: continue
                bad = next((i for i, (x, y) in enumerate(zip(g, want)) if x != y), min(len(g), len(want)))
                out.append(f"{base}: {system}: {what}: result {bad} of {len(want)}: {g[bad:bad + 1]}, the processor {want[bad:bad + 1]}"
                           + (f" for {calls[bad][0].text().splitlines()[7:-1]} {calls[bad][1]}" if calls and bad < len(calls) else "") + r.stderr[-300:])
            out += [f"{base}: {system}: the executable has other bytes for {n}" for n in bytes_missing(base + ".dump", exe)]
        return len(want), out

    n, bad, ks = 0, 0, range(-PARTS, int(opt["modules"]))
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for k, out in ex.map(one, ks):
            n += k
            for l in out: print(l, flush=True); bad += 1
    forms = set(subprocess.run([ZMEAN, "--forms"], capture_output=True, text=True).stdout.splitlines())
    dumps = [os.path.join(tmp, f) for f in os.listdir(tmp) if f.endswith(".dump")]
    used = set(subprocess.run([ZMEAN, "--used", *dumps], capture_output=True, text=True).stdout.splitlines())
    for f in sorted(forms - used - NOT_RUN): print(f"Zepto/X86.lean: no compared code contains: {f}"); bad += 1
    if not opt["keep"]: shutil.rmtree(tmp)
    print(f"{len(ks)} modules on {' and '.join(systems)}, {n} results compared, {len(forms)} forms of instructions, {bad} differences")
    sys.exit(1 if bad or not n or not forms else 0)


if __name__ == "__main__":
    main()
