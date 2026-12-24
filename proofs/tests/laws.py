"""Do the laws hold that the proof takes for granted about the runtime?

usage: laws.py [--x86] [--zc build/zc] [--irdump build/irdump] [--random 300] [--seed 1] [--keep DIR] [PATH...]

`zcheck` accepts what `optimize` made of a program under the laws of `Env` (Zepto/Term.lean): then the program must do the same with and
without `optimize`, or a law does not hold in native/rt. So laws.zepto, random programs and the programs PATH are linked from the
same IR once with `opt 0` and once with `opt 1` and run; and once more with a load at every place where the theorems assume that there is a
header to read (`HeadersOk`): one through null ends the program. A program that ends there anyway would show nothing: so each must do the same as
the module that zc makes without fast loops (ZEPTO_LOOPS=0, compiler/ir/loops.zepto, which no theorem speaks of), and with copies that look whether
the checks they leave out would have held (ZEPTO_LOOPS=check). --x86: the same for x86-64, whose runtime is another file, with code of its own in map.c
(by Rosetta; without the early loads, the marks are the same). Also looked at, in the text of the code: functions that never return
(`noret`), results narrower than 64 bits, where generated code stores, the places that COVERAGE.md names. Exit status 1 if anything is not as the proof says."""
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
    for s in re.findall(r'"(\w+)"', lean) + ["rt_stack_overflow"]:  # law noret_call, and what the check of the stack calls
        # the line that defines it, not one that only names it
        if not re.search(r"^(?:\w+ )*_Noreturn (?:\w+ )*void " + s + r"\([^;]*\{", c, re.M): out.append(f"native/rt: {s} is no _Noreturn function any more")
    # law hdr_store: a list is written through elem_store or a literal, everything else goes to a new object, a box or a global
    # Which file calls how often what writes into memory: `Ins("store"`, `store(`, `elem_store(`, `set_field(`, `storeg`, without the functions of these names.
    # gen.zepto: `set_field` is `store` for field i of a struct with a block of its own: it writes the word of the field, no head of a list
    # texts.zepto: `array_of`, a new place in the frame for the parts of a text
    # (embed.zepto: the fields of a new struct; the headers behind them are written by list_put and list_new_at)
    # escape.zepto: with ZEPTO_ESCAPE=check into a place in the frame that holds no value which is read again; and `cap`, not a length nor a
    # data pointer, of the places for lists and maps, where a function begins and no list is there yet
    # flat.zepto: the words of an element that is put into a list or gets a block of its own (`fill`; what comes out of a list of lists gets
    # none). Two stores write a data pointer, into the head of a list that lies in a list: where it is taken out, behind the end of the list
    # then, and where a new empty list gets its place (`flat_store`), right before the call of list_new_at that writes the whole head. Nobody
    # reads the old head after either (flat_held).
    # obj.zepto: three for function values, and `keys_of`, the elements of a new list; `loadg` and `storeg` stand for three words in bss with
    # small numbers (rules_lenient), no list is there
    known = {"data.zepto": 8, "embed.zepto": 2, "escape.zepto": 2, "flat.zepto": 3, "gen.zepto": 6, "ncalls.zepto": 2, "obj.zepto": 5, "tables.zepto": 5, "test.zepto": 4, "texts.zepto": 1, "web.zepto": 6}
    for f in sorted(glob.glob(os.path.join(root, "compiler/ir/*.zepto"))):
        n, want = len(re.findall(r'Ins\("storeg?"|[.](?:elem_)?(?:store|set_field)\(', open(f).read())), known.get(os.path.basename(f), 0)
        if n != want: out.append(f"{f}: {n} places write memory, {want} were looked at: does one of them write a length or a data pointer of a list, a string or a map that a program holds?")
    # law hdr: `optimize` and the checker take a load marked `hdr` for the length or the data pointer of a list, a string or a map. Any other
    # place in memory changes without a call. Which file asks how often for such a load, and which instructions carry the mark.
    # chars.zepto: `is_literal` and `literal_eq`, all through the text that is compared
    # obj.zepto: `keys_of`, the data pointer of a new list
    known = {"chars.zepto": 4, "data.zepto": 7, "gen.zepto": 3, "obj.zepto": 1}
    for f in sorted(glob.glob(os.path.join(root, "compiler/ir/*.zepto"))):
        n, want = len(re.findall(r"[.]hdr\(", open(f).read())), known.get(os.path.basename(f), 0)
        if n != want: out.append(f"{f}: {n} loads of a header, {want} were looked at: does one of them read something else than the length or the data pointer of a list, a string or a map?")
        n, want = len(re.findall(r"hdr\s*=\s*true", open(f).read())), {"flat.zepto": 1, "gen.zepto": 2, "loops.zepto": 4}.get(os.path.basename(f), 0)
        if n != want: out.append(f"{f}: {n} instructions are marked `hdr`, {want} are known (gen.zepto: hdr and unbox; loops.zepto: put_place, put_len, put_data; flat.zepto: flat_store, a store)")
    words = int(re.search(r"def tryWords : Nat := (\d+)", read("proofs/Zepto/Statement.lean")).group(1))  # framesOk
    asm = read("native/rt/sys_arm64.h"); asm = asm[asm.index('ASM_FN("rt_try_enter")'):asm.index('ASM_FN("rt_unwind")')]
    size = max(int(k) + (16 if op == "stp" else 8) for op, k in re.findall(r"(stp|str) [^\[]*\[x0, #(\d+)\]", asm))
    if size != 8 * words: out.append(f"native/rt/sys_arm64.h: rt_try_enter writes {size} bytes, tryWords in Zepto/Statement.lean says {8 * words}")
    asm = read("native/rt/sys_x86.h"); asm = asm[asm.index('ASM_FN("rt_try_enter")'):asm.index('ASM_FN("rt_unwind")')]
    size = max(int(k) + 8 for k in re.findall(r"movq %\w+, (\d+)\(%rdi\)", asm))
    if size > 8 * words: out.append(f"native/rt/sys_x86.h: rt_try_enter writes {size} bytes, a try has {8 * words}")
    if not re.search(r"frame_words \+= " + str(words) + r"\b", read("compiler/ir/gen.zepto")): out.append(f"compiler/ir/gen.zepto: a try has not {words} words in the frame")
    text = read("proofs/COVERAGE.md")
    names = re.findall(r"`(\w+\.(?:c|h|zepto)):(\w+)`", text)  # `file:name`, and in the first table `file` `name`, `name`
    for f, l in re.findall(r"`(\w+\.zepto)`((?:,? `\w+`)+)", text): names += [(f, x) for x in re.findall(r"`(\w+)`", l)]
    for f, name in sorted(set(names)):
        at = [p for d in ("native/rt", "compiler/ir", "compiler/native", "compiler/x86", "proofs/tests") for p in glob.glob(os.path.join(root, d, f))]
        if not any(re.search(r"\b" + name + r"\b", open(p).read()) for p in at): out.append(f"proofs/COVERAGE.md: no {name} in {f}")
    return out


def narrow(syms):
    """Functions of the runtime whose result does not fill the register: generated code must not call one, neither one that the compiler names
    nor one that a program here calls. The theorem for x86-64 takes such a call as it is only if the dump names the function (`low8`), that
    for ARM64 takes none so. The names are found in the text of the code, and those with 8 bits must be the ones in the runtime's object."""
    c = "\n".join(open(f).read() for f in glob.glob(os.path.join(root, "native/rt/*.[ch]")))
    # pointers fill it too; whatever else is not one of these does not, or is no single value
    wide = ["void", "i64", "u64", "f64", "double", "unrounded"] + re.findall(r"^typedef [\w ]+\*(\w+);", c, re.M)
    kinds = re.findall(r"^(static |(?:NO)?INLINE )?(?:(?:inline|[A-Z_]+|_Noreturn|__attribute__\(\([^)]*\)\)) )*((?:(?:struct|enum|signed|unsigned|const) )*\w+) (\w+)\(", c, re.M)
    found = {s: (bool(st), t) for st, t, s in kinds if t not in wide}
    said = "\n".join(open(f).read() for d in ("compiler/ir", "compiler/native", "compiler/x86") for f in glob.glob(os.path.join(root, d, "*.zepto")))
    out = [f"native/rt: {s} gives back a {found[s][1]}, generated code reads 64 bits" for s in sorted(found) if s in syms or not found[s][0] and f'"{s}"' in said]
    if not 10 < sum(not st for st, _ in found.values()) < 100: out.append(f"native/rt: {len(found)} functions with a narrow result found, is the pattern still right?")
    elf = os.path.join(root, "build", "rt_amd64.elf")
    if os.path.exists(elf):
        low8 = {s.decode() for s in re.findall(rb"ret8\$(\w+)", open(elf, "rb").read())}
        for s in sorted(found):
            if not found[s][0] and found[s][1] in ("bool", "_Bool", "char", "signed char", "unsigned char", "u8", "i8", "uint8_t", "int8_t") and s not in low8: out.append(f"rt_amd64.elf does not say that the result of {s} has 8 bits")
    return out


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


def darwin86(text): return re.sub(r"^target .*$", "target darwin/amd64", text, flags=re.M)


def run(zc, f, text, opt):
    """What the module does, linked with `opt 0` or `opt 1`: exit status, output, errors. A text: it cannot be linked."""
    open(f + ".ir", "w").write(re.sub(r"^opt 1$", f"opt {opt}", text, flags=re.M))
    r = subprocess.run([zc, "link", f + ".ir", "-o", f], capture_output=True, text=True)
    if r.returncode: return r.stderr[-300:]
    try: r = subprocess.run([f], capture_output=True, stdin=subprocess.DEVNULL, timeout=10)
    except subprocess.TimeoutExpired: return None, b"", b""  # some random programs count to 2^63; then the others must not end either
    return r.returncode, r.stdout, r.stderr


def with_early(ir):
    """The module of this dump with the early loads, and how many."""
    r = subprocess.run([ZMEAN, "--early", ir[:-3] + ".dump"], capture_output=True, text=True)
    if r.returncode: raise ValueError(r.stderr[-300:])
    return early(open(ir).read(), r.stdout.splitlines()), len(r.stdout.splitlines())


def main():
    a, opt, paths = sys.argv[1:], {"zc": "build/zc", "irdump": "build/irdump", "random": "300", "seed": "1", "keep": ""}, []
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--") and x != "--x86": sys.exit(__doc__)
        else: paths.append(x)
    x86 = "--x86" in paths
    if x86:
        paths.remove("--x86")
        if opt["irdump"] == "build/irdump": opt["irdump"] = "build/irdump-x86"
    zc, irdump = os.path.abspath(opt["zc"]), os.path.abspath(opt["irdump"])
    tmp = opt["keep"] or tempfile.mkdtemp(prefix="laws-")
    bad = places()
    for loops, d in ("", tmp), ("0", os.path.join(tmp, "loops0")), ("check", os.path.join(tmp, "loopscheck")):
        r = subprocess.run([sys.executable, os.path.join(here, "check.py"), *["--x86"] * x86, "--zc", zc, "--irdump", irdump, "--keep", d, "--random", opt["random"],
                            "--seed", opt["seed"], "proofs/tests/laws.zepto", "proofs/tests/loops.zepto", *paths],
                           cwd=root, capture_output=True, text=True, env={**os.environ, "ZEPTO_LOOPS": loops})
        if r.returncode: bad.append(f"check.py, ZEPTO_LOOPS={loops}: {r.stdout[-500:]}{r.stderr[-500:]}")
    modules, syms = sorted(glob.glob(os.path.join(tmp, "*.ir"))), set()

    def one(ir):
        text, f = open(ir).read(), ir[:-3]
        syms.update(l.split()[11] for l in text.splitlines() if l.startswith("call "))
        if not re.search(r"^opt 1$", text, re.M): return [f"{ir}: no line `opt 1`"], 0, 0
        if x86: text = darwin86(text)
        more, n = with_early(ir) if not x86 else (None, 0)
        plain, fast = run(zc, f + "-0", text, 0), run(zc, f + "-1", text, 1)
        loads = run(zc, f + "-2", more, 0) if more else plain
        out = []
        if plain != fast: out.append(f"{ir}: does something else without `optimize`")
        for d in "loops0", "loopscheck":
            other = open(os.path.join(tmp, d, os.path.basename(ir))).read()
            if d == "loops0" and other != open(ir).read(): copies.append(ir)
            if x86: other = darwin86(other)
            slow = run(zc, os.path.join(tmp, d, os.path.basename(f)), other, 0)
            if plain != slow: out.append(f"{ir}: exit status {plain[0]}, and {slow[0]} or other output as {d}: a fast loop does something else than the loop")
        if plain != loads: out.append(f"{ir}: a marked load at a place where no header is")
        if open(f + "-0", "rb").read() == open(f + "-1", "rb").read(): out.append(f"{ir}: `opt` changes nothing")
        if plain[1].endswith(b"the laws hold\n"):
            held.append(ir)
            if x86: return out, len(plain[1].splitlines()), n
            # the test of the test: a list that may be none, read before the program asks
            xs = re.search(r"^func f_maybe\nregs \w+\nparams (\d+)", text, re.M).group(1)
            if run(zc, f + "-3", early(text, [f"f_maybe 0 0 {xs} 0"]), 0)[0] == 0: out.append("a load through null does not show")
        return out, len(plain[1].splitlines()), n

    lines, loads, held, copies = 0, 0, [], []
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        for out, n, m in ex.map(one, modules): bad += out; lines += n; loads += m
    bad += narrow(syms)
    if loads < 300 and not x86: bad.append(f"only {loads} early loads: does `zmean --early` still find the places?")
    if len(copies) < 2: bad.append(f"fast loops in {len(copies)} modules only: does ZEPTO_LOOPS=0 still leave them out?")
    if len(held) != 1: bad.append("laws.zepto did not come to its end")
    if not opt["keep"]: shutil.rmtree(tmp)
    for b in bad: print(b)
    print(f"{len(modules)} modules with and without optimize, {lines} lines of output, {loads} early loads of headers, {len(copies)} modules with fast loops, {'x86-64, ' if x86 else ''}{len(syms)} functions called, {len(bad)} things are not as the proof says")
    sys.exit(1 if bad or not lines else 0)


if __name__ == "__main__":
    main()
