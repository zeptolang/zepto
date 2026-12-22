"""Do the laws hold that the proof takes for granted about the runtime?

usage: laws.py [--zc build/zc] [--random 300] [--seed 1] [--keep DIR] [PATH...]

`zcheck` accepts what `optimize` made of a program under the laws of `Env` (Zepto/Term.lean): then the program must do the same with and
without `optimize`, or a law does not hold in native/rt. So laws.zepto, random programs and the programs PATH are linked from the
same IR once with `opt 0` and once with `opt 1` and run; and once more with a load at every place where the theorems assume that there is a
header to read (`HeadersOk`): one through null ends the program. Also looked at, in the text of the code: functions that never return
(`noret`), results narrower than 64 bits, where generated code stores. Exit status 1 if anything is not as the proof says."""
import concurrent.futures, glob, os, re, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
ZMEAN = os.environ.get("ZMEAN", os.path.join(root, "proofs", ".lake", "build", "bin", "zmean"))


def read(p): return open(os.path.join(root, p)).read()


def places():
    """What the laws rest on in the text of the code: a change there needs a look at the laws."""
    out = []
    c = "\n".join(open(f).read() for f in glob.glob(os.path.join(root, "native/rt/*.c")))
    lean = re.search(r"def noret \(s : String\) : Bool := (.*)", read("proofs/Zepto/Term.lean")).group(1)
    for s in re.findall(r'"(\w+)"', lean):  # law noret_call
        if not re.search(r"^_Noreturn void " + s + r"\(", c, re.M): out.append(f"native/rt: {s} is no _Noreturn function any more")
    # law hdr_store: a list is written through elem_store or a literal, everything else goes to a new object, a box or a global
    known = {"data.zepto": 1, "gen.zepto": 2}
    for f in sorted(glob.glob(os.path.join(root, "selfgen/*.zepto"))):
        n, want = open(f).read().count('Ins("store"'), known.get(os.path.basename(f), 0)
        if n != want: out.append(f"{f}: {n} places write memory, {want} were looked at: does one of them write a length or a data pointer?")
        for off in re.findall(r"\.store\(\w+, (list_len_off|list_data_off)", open(f).read()): out.append(f"{f}: a store to {off}")
    words = int(re.search(r"def tryWords : Nat := (\d+)", read("proofs/Zepto/Check.lean")).group(1))  # framesOk
    asm = read("native/rt/sys_arm64.h"); asm = asm[asm.index('ASM_FN("rt_try_enter")'):asm.index('ASM_FN("rt_unwind")')]
    size = max(int(k) + (16 if op == "stp" else 8) for op, k in re.findall(r"(stp|str) [^\[]*\[x0, #(\d+)\]", asm))
    if size != 8 * words: out.append(f"native/rt/sys_arm64.h: rt_try_enter writes {size} bytes, tryWords in Zepto/Check.lean says {8 * words}")
    if not re.search(r"frame_words \+= " + str(words) + r"\b", read("selfgen/gen.zepto")): out.append(f"selfgen/gen.zepto: a try has not {words} words in the frame")
    gen = read("selfgen/gen.zepto")
    if len(re.findall(r"hdr=true", gen)) != 2: out.append("selfgen/gen.zepto: other instructions are marked `hdr` than those of hdr and unbox")
    return out


def narrow(syms):
    """Functions of the runtime that generated code calls and whose result does not fill x0."""
    c = "\n".join(open(f).read() for f in glob.glob(os.path.join(root, "native/rt/*.c")))
    return [f"native/rt: {s} gives back a {m.group(1)}, generated code reads 64 bits" for s in sorted(syms)
            for m in [re.search(r"^(?:\w+ )*(bool|int|char|short|[ui](?:8|16|32)) " + s + r"\(", c, re.M)] if m]


def early(text, claims):
    """The IR with a load that nobody uses at each of these places: function, block, number of the instruction, register, offset."""
    at_ = {}
    for l in claims:
        f, j, k, r, o = l.split()
        at_.setdefault((f, j, int(k)), []).append((r, o))
    out, name, regs, block, k = [], "", None, None, 0
    for l in text.split("\n"):
        if l.startswith("func "): name, block = l[5:], None
        elif l.startswith("regs "): regs = len(out)
        elif l.startswith("block "): block, k = l[6:], 0
        elif block is not None and l:
            for r, o in at_.pop((name, block, k), []):
                out.append(f"load {len(out[regs]) - 5} {r} -1 -1 {o} eq 8 1 0 0 - -1 -1"); out[regs] += "i"
            k += 1
        out.append(l)
    if at_: raise ValueError(f"no place for {len(at_)} loads")
    return "\n".join(out)


def main():
    a, opt, paths = sys.argv[1:], {"zc": "build/zc", "random": "300", "seed": "1", "keep": ""}, []
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--"): sys.exit(__doc__)
        else: paths.append(x)
    zc = os.path.abspath(opt["zc"])
    tmp = opt["keep"] or tempfile.mkdtemp(prefix="laws-")
    bad = places()
    r = subprocess.run([sys.executable, os.path.join(here, "check.py"), "--zc", zc, "--keep", tmp, "--random", opt["random"], "--seed", opt["seed"],
                        "proofs/tests/laws.zepto", *paths], cwd=root, capture_output=True, text=True)
    if r.returncode: bad.append(f"check.py: {r.stdout[-500:]}{r.stderr[-500:]}")
    modules, syms = sorted(glob.glob(os.path.join(tmp, "*.ir"))), set()

    def one(ir):
        text, runs = open(ir).read(), []
        syms.update(l.split()[11] for l in text.splitlines() if l.startswith("call "))
        if not re.search(r"^opt 1$", text, re.M): return [f"{ir}: no line `opt 1`"], 0
        r = subprocess.run([ZMEAN, "--early", ir[:-3] + ".dump"], capture_output=True, text=True)
        if r.returncode: return [f"{ir}: {r.stderr[-300:]}"], 0
        claims = r.stdout.splitlines(); loads.append(len(claims))
        for o in "012":  # 2: not optimized, with the early loads
            f = f"{ir[:-3]}-{o}"
            t = early(text, claims) if o == "2" else text
            open(f + ".ir", "w").write(re.sub(r"^opt 1$", "opt 1" if o == "1" else "opt 0", t, flags=re.M))
            r = subprocess.run([zc, "link", f + ".ir", "-o", f], capture_output=True, text=True)
            if r.returncode: return [f"{ir}: {r.stderr[-300:]}"], 0
            try:
                r = subprocess.run([f], capture_output=True, stdin=subprocess.DEVNULL, timeout=10)
                runs.append((r.returncode, r.stdout, r.stderr))
            except subprocess.TimeoutExpired: runs.append((None, b"", b""))  # some random programs count to 2^63; then the other must not end either
        if open(ir[:-3] + "-0", "rb").read() == open(ir[:-3] + "-1", "rb").read(): return [f"{ir}: `opt` changes nothing"], 0
        if runs[0][1].endswith(b"the laws hold\n"): held.append(ir)
        return ([f"{ir}: does something else without `optimize`"] if runs[0] != runs[1] else []) + (
            [f"{ir}: a marked load at a place where no header is"] if runs[0] != runs[2] else []), len(runs[0][1].splitlines())

    lines, held, loads = 0, [], []
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        for out, n in ex.map(one, modules): bad += out; lines += n
    bad += narrow(syms)
    if len(held) != 1: bad.append("laws.zepto did not come to its end")
    if not opt["keep"]: shutil.rmtree(tmp)
    for b in bad: print(b)
    print(f"{len(modules)} modules with and without optimize, {lines} lines of output, {sum(loads)} early loads of headers, {len(syms)} functions called, {len(bad)} things are not as the proof says")
    sys.exit(1 if bad or not lines else 0)


if __name__ == "__main__":
    main()
