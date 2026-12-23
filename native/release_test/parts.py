#!/usr/bin/env python3
"""Does a release program hold exactly the parts of the runtime that it can reach, each with the right references?
usage: parts.py ZEPTO_PACKAGE WORKDIR PROGRAM.zepto...      CLANG=clang   TARGETS="linux/arm64 linux/amd64 darwin/arm64"
       parts.py --names ZEPTO_PACKAGE PROGRAM.zepto OUT [TARGET]      for profilers: builds OUT, prints as nm the functions of the runtime in it

It does the steps of release/llvm.sh one by one and then works out from the object file and the image what compiler/native/shrink.zepto
should have done: which parts are kept, where each has to be, and for every reference in them what the finished file says and
what it should say. Everything else in a part has to be as in the image.
It takes the table .parts of the image as right, as the linker does: a wrong table it cannot notice. That one is checked by
release/rt_parts.py, against the object file and the image, when it is made."""
import os, struct, subprocess, sys


class Elf:
    def __init__(self, path):
        self.b = b = open(path, "rb").read()
        at, = struct.unpack_from("<Q", b, 40); size, n, names = struct.unpack_from("<HHH", b, 58)
        self.s = [struct.unpack_from("<IIQQQQIIQQ", b, at + i * size) for i in range(n)]
        text = lambda k, o: b[self.s[k][4] + o:b.index(b"\0", self.s[k][4] + o)].decode()
        self.sec = {text(names, s[0]): b[s[4]:s[4] + s[5]] if s[1] != 8 else b"" for s in self.s}
        self.syms = []  # name, section, value
        for i, s in enumerate(self.s):
            if s[1] == 2:
                for k in range(24, s[5], 24):
                    n, info, _, shn, v, _ = struct.unpack_from("<IBBHQQ", b, s[4] + k); self.syms.append((text(s[6], n), shn, v))
        ph, = struct.unpack_from("<Q", b, 32); n, = struct.unpack_from("<H", b, 56)
        self.load = [p for p in (struct.unpack_from("<IIQQQQQQ", b, ph + 56 * i) for i in range(n)) if p[0] == 1]


def up(n, a): return (n + a - 1) & -a
def sx(v, n): return v - (1 << n) if v >> n - 1 else v


def table(b):
    at = 0
    def num():
        nonlocal at
        v = up = 0
        while True:
            x = b[at]; at += 1; v |= (x & 127) << up; up += 7
            if x < 128: return v
    unit, n = num(), num(); end, parts = 0x400, []
    for _ in range(n):
        a = end + num(); size, al, refs = num(), 1 << num(), num(); end = a + size; parts.append([a, size, al, refs, []])
    for p in parts:
        stop, off = at + p[3], 0
        while at < stop:
            h = num(); off += (h >> 4) * unit; to = num(); p[4].append((off, h & 15, to, num() if h & 15 > 2 else 0))
    assert at == len(b)
    return parts


def meant(kind, w, at):
    """What the instruction w at the address says: an address, a page, or the last 12 bits."""
    if kind == 0: return at + sx(w, 32)
    if kind == 1: return at + 4 * sx(w & 0x3ffffff, 26)
    if kind in (2, 3):
        v = sx((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21); return at + v if kind == 2 else (at & ~4095) + (v << 12)
    return (w >> 10 & 0xfff) << kind - 4


MASK = {0: 0, 1: 0xfc000000, 2: 0x9f00001f, 3: 0x9f00001f}  # the bits that stay


def where(img, parts, obj, b, darwin):
    """What the program needs and where it has to be: {part: place}, the part at an address, and where the image starts in the file."""
    data = img.load[1][3]; n = len(parts)
    addr = {s[0]: s[2] for s in img.syms if s[1]}; mine = {s[0] for s in obj.syms if s[1]}
    at_part = lambda a: next((i for i, p in enumerate(parts) if p[0] <= a < p[0] + p[1]), n if a >= data else None)
    todo = [at_part(addr["rt_start"])] + [at_part(addr[s[0]]) for s in obj.syms if s[1] == 0 and s[0] in addr and s[0] not in mine]; keep = set()
    while todo:
        i = todo.pop()
        if i == n or i in keep: continue
        keep.add(i); todo += [r[2] for r in parts[i][4]]
    new, end = {}, 0x400
    for i in sorted(keep): new[i] = up(end, parts[i][2]); end = new[i] + parts[i][1]
    zero = 0
    if darwin:  # a part that has no references says where offset 0 of the image is
        i = next(i for i in sorted(keep) if not parts[i][4] and parts[i][1] > 40); zero = b.index(img.b[parts[i][0]:parts[i][0] + parts[i][1]]) - new[i]
        assert zero % 4096 == 0, "the image is not at the start of a page"
    new[n] = up(end, 64) + 0x10000
    return new, at_part, zero


def check(img, parts, obj, path, darwin):
    b = open(path, "rb").read(); data = img.load[1][3]; n = len(parts)
    new, _, zero = where(img, parts, obj, b, darwin); keep = set(new) - {n}; size = {i: parts[i][1] for i in keep}
    src = lambda i: img.b[parts[i][0]:parts[i][0] + parts[i][1]]  # the image stands in its file as in memory
    end = max(new[i] + size[i] for i in keep)
    refs = 0
    for i in sorted(keep):
        old, now = bytearray(src(i)), bytearray(b[zero + new[i]:zero + new[i] + size[i]])
        for off, kind, to, more in parts[i][4]:
            w, = struct.unpack_from("<I", old, off); v, = struct.unpack_from("<I", now, off); refs += 1
            was, told = meant(kind, w, parts[i][0] + off), meant(kind, v, new[i] + off)
            old_to = data if to == n else parts[to][0]
            if kind < 3: ok = told - new[to] == was - old_to
            elif kind == 3: ok = was == old_to + more & ~4095 and told == new[to] + more & ~4095
            else: ok = was == old_to + more & 4095 and told == new[to] + more & 4095
            assert ok, f"{path}: part {i}+{off:#x} means {told:#x}"
            m = MASK.get(kind, 0xffc003ff); assert w & m == v & m, f"{path}: part {i}+{off:#x} is another instruction"
            old[off:off + 4] = now[off:off + 4] = b"\0" * 4
        assert old == now, f"{path}: part {i} is not what it was"
    return len(keep), refs, end


def names(pkg, source, out, target):
    """Builds a release program as `zepto build` does and prints address and name of the functions of the runtime in it."""
    arch = target.split("/")[1]; img = Elf(f"{pkg}/lib/zepto/rt_{arch}.elf"); parts = table(img.sec[".parts"]); obj, wrap = out + ".o", out + ".clang"
    with open(wrap, "w") as f: f.write('#!/bin/sh\n"${CLANG:-clang}" "$@" | tee "$KEEP_OBJECT"\n')
    os.chmod(wrap, 0o755)
    try:
        subprocess.run([f"{pkg}/bin/zepto", "build", "--release", source, "-o", out, "--target", target], check=True, env={**os.environ, "ZEPTO_CLANG": os.path.abspath(wrap), "KEEP_OBJECT": obj})
        new, at_part, zero = where(img, parts, Elf(obj), open(out, "rb").read(), target.startswith("darwin"))
    finally:
        for f in (wrap, obj):
            if os.path.exists(f): os.remove(f)
    base = zero + (0x100000000 if target.startswith("darwin") else 0x400000); data = img.load[1][3]
    for v, name in sorted((v, n) for n, shn, v in img.syms if shn and v < data and not n.startswith(("$", ".L", "ret8$"))):
        i = at_part(v)
        if i in new: print(f"{base + new[i] + v - parts[i][0]:016x} t {name}")


if sys.argv[1] == "--names": sys.exit(names(*sys.argv[2:5], sys.argv[5] if len(sys.argv) > 5 else "darwin/arm64"))
pkg, work = sys.argv[1], sys.argv[2]; lib = f"{pkg}/lib/zepto"; os.makedirs(work, exist_ok=True); clang = os.environ.get("CLANG", "clang")
images = {}
for t in os.environ.get("TARGETS", "linux/arm64 linux/amd64 darwin/arm64").split():
    arch = t.split("/")[1]
    if arch not in images: i = Elf(f"{lib}/rt_{arch}.elf"); images[arch] = i, table(i.sec[".parts"])
    done = left = refs = 0; sizes = []
    for p in sys.argv[3:]:
        ll, o, out = (f"{work}/p.{x}" for x in ("ll", "o", "out")); rt = ["--rt", f"{lib}/rt_{arch}.elf"]
        if subprocess.run([f"{lib}/zc", "build", "--release", "--inline", f"{lib}/rt_inline.ll", p, "-o", ll, "--target", t, *rt], capture_output=True).returncode: left += 1; continue
        cpu = ["--target=aarch64-linux-gnu", "-ffixed-x18"] if arch == "arm64" else ["--target=x86_64-linux-gnu"]
        subprocess.run([clang, *cpu, "-O2", "-w", "-g", "-fno-pic", "-mcmodel=small", "-x", "ir", "-c", ll, "-o", o], check=True)
        subprocess.run([f"{lib}/zc", "link", "--release", o, "-o", out, "--target", t, *rt, "--tls", f"{lib}/tls_{arch}.elf"], check=True)
        k, r, e = check(*images[arch], Elf(o), out, t.startswith("darwin")); done += 1; refs += r; sizes.append(e)
    print(f"{t}: {done} programs, {refs} references right; {left} do not compile; the runtime in them {min(sizes) >> 10} to {max(sizes) >> 10} KB of {images[arch][1][-1][0] >> 10}")
