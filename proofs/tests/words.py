"""Is the machine code of an executable that of a dump? What `zcheck` says about a dump holds for the executable only then: `irdump` calls the
steps of the compiler in an order of its own, and a step that only the compiler takes would never be looked at."""
import re, struct, subprocess, tempfile


def output(cmd, seconds):
    """What the program writes, word by word. One that does not end, or writes without end, is stopped (4 MB): what it wrote until then is not what it should."""
    with tempfile.TemporaryFile("w+") as f:
        try: subprocess.run(["sh", "-c", 'ulimit -f 8000; exec "$@"', "sh", *cmd], stdout=f, stderr=subprocess.DEVNULL, timeout=seconds)
        except subprocess.TimeoutExpired: return [f"no end after {seconds} s"]
        f.seek(0)
        return f.read().split()


def text(image):
    """Where the code that zc wrote begins in the executable (at the entry), and where it ends: an ELF file says it; in one for macOS zeros come behind the
    code, at least 64: the place of the ELF header of the runtime, which link.zepto leaves empty."""
    if image[:4] == b"\x7fELF":
        entry, at, n = struct.unpack_from("<Q", image, 24)[0], struct.unpack_from("<Q", image, 32)[0], struct.unpack_from("<H", image, 56)[0]
        for k in range(n):
            kind, _, off, addr, _, size = struct.unpack_from("<IIQQQQ", image, at + 56 * k)
            if kind == 1 and addr <= entry < addr + size: return off + entry - addr, off + size
    at = 32
    for _ in range(struct.unpack_from("<I", image, 16)[0]):
        kind, size = struct.unpack_from("<II", image, at)
        if kind == 0x80000028: return struct.unpack_from("<Q", image, at + 8)[0], None  # LC_MAIN
        at += size
    raise ValueError("no entry")


def differs(dump, exe, x86):
    """What is wrong with the executable, or "". Its code must be a few instructions for the start and then that of all functions of the dump in the same
    order, and nothing else. The linker fills in addresses, for ARM64 in a part of the instruction: if it is that of a function of the dump, the function must be there; the others (of the runtime
    and of data) are left open. For x86-64 functions begin at multiples of 16, with 0xCC between them."""
    image, fns, unit = open(exe, "rb").read(), [], 1 if x86 else 4
    for f in open(dump).read().split("\nend\n"):
        code = re.search(r"^code ([\d ]*)$", f, re.M)
        if not code: continue
        nums = [int(w) for w in code[1].split()]
        rels = [(int(at) * unit, int(kind), sym, int(add)) for at, kind, sym, add in re.findall(r"^rel (\d+) (\d+) (\S+) (-?\d+)", f, re.M)]
        fns.append((re.search(r"^func (.*)$", f, re.M)[1], bytes(nums) if x86 else struct.pack(f"<{len(nums)}I", *nums), rels))
    if not fns: return "no function in the dump"

    def same(at, code, rels):
        there, code = bytearray(image[at:at + len(code)]), bytearray(code)
        for k, kind, *_ in rels:
            keep = 0 if x86 else [0xFC000000, 0x9F00001F, 0xFFC003FF, 0xFFC003FF][kind]
            for b in (there, code): struct.pack_into("<I", b, k, struct.unpack_from("<I", b, k)[0] & keep)
        return there == code

    start, end = text(image)
    pos = next((p for p in range(start, start + 256, 16 if x86 else 4) if same(p, *fns[0][1:])), None)
    if pos is None: return f"{fns[0][0]} (the first function)"
    where = {}
    for k, (name, code, rels) in enumerate(fns):
        while x86 and (pos - start) % 16 and image[pos] == 0xCC: pos += 1
        if not same(pos, code, rels): return f"{name} (function {k + 1} of {len(fns)})"
        where[name] = pos
        pos += len(code)
    if pos != end if end else any(image[pos:pos + 64]): return "more code behind the last function"
    for name, code, rels in fns:
        for k, kind, sym, add in rels:
            if sym not in where: continue
            at, to = where[name] + k, where[sym] + add
            w = struct.unpack_from("<I", image, at)[0]
            if x86: right = w == (to - at - 4) % 2**32
            elif kind == 0: right = w & 0x3FFFFFF == (to - at >> 2) % 2**26  # the kinds of arm64.zepto: REL_CALL, REL_PAGE, REL_LO12
            elif kind == 1: right = (w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3 == ((to >> 12) - (at >> 12)) % 2**21
            else: right = w >> 10 & 0xFFF == to & 0xFFF
            if not right: return f"{name}: what should lead to {sym} leads elsewhere"
    return ""
