"""How many mistakes planted into the generator for x86-64 does the checker find?

usage: planted_x86.py [--zc build/zc] [--jobs 2] [--random 300] [--only NAME | --from NAME] [PATH...]

Each mistake below goes into a copy of the compiler of this checkout; `irdump` is built from the copy and runs over the IR of the
programs (PATH as for check.py; default: tests examples and the witnesses in planted/), `zcheck` looks at the result. It is found if a function is not accepted, or if
the compiler itself stops. The modules of irgen.py come first, then the programs. ZCHECK: another checker. Needs build/rt_amd64.elf
(proofs/dump/build-x86.sh). Exit status 1 if one is not found or does not fit the code."""
import concurrent.futures, glob, os, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
sys.path.insert(0, here)
import irgen

ZCHECK = os.environ.get("ZCHECK") or os.path.join(root, "proofs", ".lake", "build", "bin", "zcheck")

# name, file in compiler/x86/ (`tidy`: in compiler/native/), the text (there once), what it becomes
MISTAKES = [
    ("rex-index", "encode", "((index >> 2) & 2)", "0"),
    ("rex-byte-store", "encode", "let X_MOVB_M = 0x2000088", "let X_MOVB_M = 0x88"),
    ("rex-setcc", "encode", "let X_SETCC = 0x4000f90", "let X_SETCC = 0x0f90"),
    ("disp8-low", "encode", "x86_op(b, op & ~XBM, reg, 0, base)\n    let r = (reg & 7) << 3\n    let m = base & 7\n    let mod = if disp == 0 and m != 5 { 0 } elif disp >= -128",
     "x86_op(b, op & ~XBM, reg, 0, base)\n    let r = (reg & 7) << 3\n    let m = base & 7\n    let mod = if disp == 0 and m != 5 { 0 } elif disp >= -136"),
    ("rbp-r13-no-disp", "encode", "x86_op(b, op & ~XBM, reg, index, base)\n    let r = (reg & 7) << 3\n    let m = base & 7\n    let mod = if disp == 0 and m != 5 { 0 }",
     "x86_op(b, op & ~XBM, reg, index, base)\n    let r = (reg & 7) << 3\n    let m = base & 7\n    let mod = if disp == 0 { 0 }"),
    ("imm32-sign", "encode", "} elif v > 0 and v < 1 << 32 {", "} elif v > 0 and v < 1 << 33 {"),
    ("imm64-negative", "encode", "} elif v < 0 and v >= -(1 << 31) {", "} elif v < 0 {"),
    ("fcmp-le", "amd64", "if i.cond == 2 or i.cond == 3 { a, b = b, a }", "if i.cond == 2 { a, b = b, a }"),
    ("fbr-eq-nan", "amd64", "x86_jump(c, CC_P, i.e)", "x86_jump(c, CC_P, i.t)"),
    ("fset-mask", "amd64", "x86_imm(b, G1_AND, d, 1)", "x86_imm(b, G1_AND, d, 3)"),
    ("two-operands", "amd64", "} elif commutes {", "} elif commutes or op == X_SUB {"),
    ("kept-at-label", "amd64", "    c.kept_at = -1  # others jump here\n", ""),
    ("div-by-2", "amd64", "if s > 1 {", "if s > 2 {"),
    ("magic-floor", "amd64", "((big(1) << (64 + s)) + d - 1) // d", "(big(1) << (64 + s)) // d"),
    ("magic-add", "amd64", "            x86_rr(b, X_ADD, RDX, a)  # m is above 2^63: as a signed factor it is 2^64 too small\n", ""),
    ("div-by-0", "amd64", "x86_jump(c, CC_BE, special)", "x86_jump(c, CC_B, special)"),
    ("div-no-cqo", "amd64", "b.append(0x99)", "b.append(0x98)"),
    ("div-rdx-lives", "amd64", "divides and r == RDX", "divides and r == RAX"),
    ("shift-rcx-lives", "amd64", "shifts and r == RCX", "shifts and r == RAX"),
    ("shift-count", "amd64", "x86_shift(b, ext, d, i.imm & 63)", "x86_shift(b, ext, d, i.imm & 31)"),
    ("min-zero", "amd64", "x86_rr(b, if least { X_ORPS } else { X_ANDPS }, 15, y)", "x86_rr(b, if least { X_ANDPS } else { X_ORPS }, 15, y)"),
    ("min-nan", "amd64", "    x86_jump(c, CC_P, nan)\n    x86_rr(b, if least", "    x86_rr(b, if least"),
    ("floor-sign", "amd64", "    x86_rr(b, X_ORPS, 14, 15)\n", "    x86_rr(b, X_MOVAPS, 14, 15)\n"),
    ("floor-step", "amd64", "x86_rr(b, if up { X_ADDSD } else { X_SUBSD }, 15, 13)", "x86_rr(b, X_SUBSD, 15, 13)"),
    ("ftoi-nan", "amd64", "    x86_jump(c, CC_P, nan)\n    x86_jump(c, CC_BE, done)\n", "    x86_jump(c, CC_BE, done)\n"),
    ("fabs-mask", "amd64", "b.append(if neg { 63 } else { 1 })", "b.append(if neg { 63 } else { 2 })"),
    ("move-cycle", "amd64", "            x86_rr(c.w, mov, spare, d)\n", "            if len(next) > 2 { x86_rr(c.w, mov, spare, d) }\n"),
    ("params-on-stack", "amd64", "RBP, 16 + 8 * k)", "RBP, 8 + 8 * k)"),
    ("args-on-stack", "amd64", "x86_use(c, r, if float { 15 } else { RAX }), RSP, 8 * k)", "x86_use(c, r, if float { 15 } else { RAX }), RSP, 8 * k + 8)"),
    ("float-args", "amd64", "if nf > 8 { at.append(k) }", "if nf > 7 { at.append(k) }"),
    ("callee-saved", "amd64", "for r in [RBX, 12, 13, 14, 15] {", "for r in [RBX, 12, 13, 14] {"),
    ("overflow-after-put", "amd64", "    if checked { x86_ovf(c, i) }\n    x86_put(c, i.dst, d)\n", "    x86_put(c, i.dst, d)\n    if checked { x86_ovf(c, i) }\n"),
    ("bound-above", "amd64", "x86_jump(c, CC_AE, l)", "x86_jump(c, CC_A, l)"),
    ("lea-sub", "amd64", "if sub { -i.imm } else { i.imm }", "i.imm"),
    ("cmp-swapped", "amd64", "x86_rm(c.w, X_CMP_M, hb, RBP, x86_slot(c, ha))", "x86_rm(c.w, X_CMP, hb, RBP, x86_slot(c, ha))"),
    ("frame-words", "amd64", "8 * (i.imm - c.ns - c.nslots - c.frame_words)", "8 * (i.imm - c.ns - c.frame_words)"),
    ("jump-too-short", "amd64", "if d < -128 or d > 127 {", "if d < -128 or d > 131 {"),
    ("store-three-in-frame", "amd64", "        index = -1\n        r = x86_use(c, v, R11)", "        r = x86_use(c, v, R11)"),
    ("load-byte", "amd64", "        op = X_MOVZB\n", "        op = X_MOV\n"),
    ("max-is-min", "amd64", "if op == \"min\" { CC_G } else { CC_L }", "CC_G"),
    ("neg-unchecked", "amd64", "if op == \"negv\" { x86_ovf(c, i) }", ""),
    ("powers-mask", "tidy", "imm=q.imm - 1)", "imm=q.imm)"),
    ("powers-sign", "tidy", " or s.imm != 63 { continue }", " { continue }"),
    ("copy-old-value", "tidy", "                if ins[j].dst == x { break }\n", ""),
    ("copy-in-try", "tidy", " or (f.noregs and can_fail(d.op))", ""),
    ("copy-reads", "tidy", "d.dst == t or reads_of(d, t) > 0 or", "d.dst == t or"),
    ("sub-into-the-second", "amd64", "    } elif commutes {\n        x86_src(c, op, d, i.a)", "    } elif commutes or checked {\n        x86_src(c, op, d, i.a)"),
    ("length-before-index", "amd64", "        x86_moves(c, dst, src, false)\n        if c.home[s.a] < 0 { x86_get(c, RDI, s.a) }\n        if s.b < 0 {\n            x86_mov_imm(b, RSI, s.imm)\n        } elif c.home[s.b] < 0 {\n            x86_get(c, RSI, s.b)\n        }\n",
     "        if s.b < 0 {\n            x86_mov_imm(b, RSI, s.imm)\n        } elif c.home[s.b] < 0 {\n            x86_get(c, RSI, s.b)\n        }\n        x86_moves(c, dst, src, false)\n        if c.home[s.a] < 0 { x86_get(c, RDI, s.a) }\n"),  # x10-index-in-rsi.ir shows it
    ("jump-to-jump", "tidy", "x = b.ins[0].t\n", "x = b.ins[0].t + 0 * steps\n            steps += n\n            if x > 0 { x = x - 1 }\n"),
]


def main():
    a, opt, paths = sys.argv[1:], {"zc": "build/zc", "jobs": "2", "random": "300", "only": "", "from": ""}, []
    while a:
        x = a.pop(0)
        if x.startswith("--") and x[2:] in opt and a: opt[x[2:]] = a.pop(0)
        elif x.startswith("--"): sys.exit(__doc__)
        else: paths.append(x)
    zc, rt = os.path.abspath(opt["zc"]), os.path.join(root, "build", "rt_amd64.elf")
    tmp = tempfile.mkdtemp(prefix="planted-")
    clean = os.path.join(tmp, "clean")
    for d in ("compiler/native", "compiler/x86"):
        os.makedirs(os.path.join(clean, d))
        for f in glob.glob(os.path.join(root, d, "*.zepto")): shutil.copy(f, os.path.join(clean, d))

    # the IR of the programs: the front end is not touched
    ir = os.path.join(tmp, "ir")
    os.mkdir(ir)
    keep = subprocess.run([sys.executable, os.path.join(here, "check.py"), "--x86", "--zc", zc, "--keep", ir, "--random", opt["random"], *(paths or ["tests", "examples", "proofs/tests/planted"])],
                          cwd=root, capture_output=True, text=True)
    if keep.returncode: sys.exit(f"without a mistake: {keep.stdout[-2000:]}{keep.stderr[-2000:]}")
    texts = [(f"module{k}", irgen.module(k, "darwin/amd64")) for k in range(40)] + list(irgen.numbers("darwin/amd64"))
    texts += [(f"table{k}", irgen.table(k, 40, "darwin/amd64")[0]) for k in range(40)] + [(f"wild{k}", irgen.wild(k, "darwin/amd64")) for k in range(200)]
    for name, m in texts: open(os.path.join(tmp, name + ".ir"), "w").write(m)
    modules = [os.path.join(tmp, name + ".ir") for name, _ in texts] + sorted(glob.glob(os.path.join(ir, "*.ir"))) + [os.path.abspath(p) for p in paths or glob.glob(os.path.join(here, "planted", "x*.ir")) if p.endswith(".ir")]
    modules.sort(key=lambda m: "planted" not in m)  # what was written to show a mistake comes first
    chunks, size = [[]], 0
    for m in modules:  # 1 MB of IR at once: the checker holds all of it
        if chunks[-1] and size + os.path.getsize(m) > 1000000: chunks.append([]); size = 0
        chunks[-1].append(m); size += os.path.getsize(m)

    def one(mistake):
        name, file, old, new = mistake
        dir = os.path.join(tmp, name)
        shutil.copytree(clean, dir)
        path = os.path.join(dir, "compiler/native" if file == "tidy" else "compiler/x86", file + ".zepto")
        text = open(path).read()
        if text.count(old) != 1: return name, f"the text is there {text.count(old)} times", 0, ""
        open(path, "w").write(text.replace(old, new))
        dump = os.path.join(dir, "irdump")
        r = subprocess.run(["sh", "proofs/dump/build-x86.sh"], cwd=root, capture_output=True, text=True, env=dict(os.environ, SRC=dir, OUT=dump, ZC=zc))
        if r.returncode: return name, "does not build: " + (r.stdout + r.stderr)[-300:], 0, ""
        crashed, bad, first = 0, 0, ""
        for chunk in chunks:
            dumps = []
            for m in chunk:
                out = os.path.join(dir, os.path.basename(m)[:-3] + ".dump")
                # a second is usual; a generator that runs without end takes a gigabyte in a minute
                try: r = subprocess.run([dump, m, out, rt], capture_output=True, text=True, timeout=30)
                except subprocess.TimeoutExpired: crashed += 1; first = f"{os.path.basename(m)}: irdump does not end"; dumps = []; break
                if r.returncode: crashed += 1; first = first or f"{os.path.basename(m)}: irdump: {r.stderr.strip()[-200:]}"
                else: dumps.append(out)
            if not dumps: break
            try: r = subprocess.run([ZCHECK, *dumps], capture_output=True, text=True, timeout=300)
            except subprocess.TimeoutExpired: crashed += 1; first = first or f"zcheck says nothing in 300 s, so it accepts nothing: {os.path.basename(dumps[0])} .. {os.path.basename(dumps[-1])}"; break
            lines = r.stdout.splitlines()
            bad += int(lines[-1].split()[2]) if lines else len(dumps)
            first = first or next((l.replace(dir + "/", "") for l in lines[:-1] if not l.startswith(" ")), "") if r.returncode else first
            for d in dumps: os.remove(d)
            if bad or crashed: break
        shutil.rmtree(dir)
        return name, "found" if bad or crashed else "NOT FOUND", bad + crashed, first

    missed, todo = 0, [m for m in MISTAKES if opt["only"] in m[0]]
    if opt["from"]: todo = todo[[m[0] for m in todo].index(opt["from"]):]
    with concurrent.futures.ThreadPoolExecutor(int(opt["jobs"])) as ex:
        for name, what, n, first in ex.map(one, todo):
            if what != "found": missed += 1
            print(f"{name}: {what}" + (f" ({first[:230]})" if n else ""), flush=True)
    shutil.rmtree(tmp)
    print(f"{len(todo)} mistakes, {len(todo) - missed} found")
    sys.exit(1 if missed else 0)


if __name__ == "__main__":
    main()
