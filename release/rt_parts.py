#!/usr/bin/env python3
"""The parts of a runtime image and what each of them refers to, for native/x86/build.sh: rt_parts.py RT.o RT.map RT.elf OUT

RT.o is the runtime with every function and constant in a section of its own, RT.map what the linker did with it, RT.elf the
image. OUT becomes the section .parts of the image. `zc link --release` (compiler/native/shrink.zepto) takes from the image only
the parts that a program can reach, moves them together and corrects their references. All numbers are LEB128, 7 bits each,
the low ones first:
  unit          the references stand at multiples of it: 4 for ARM64, 1 for x86-64
  n             the number of parts; part n is the data, which stays one piece
  n times       bytes between the part before (at first 0x400) and this one, size, log2 of the alignment, bytes of its references
  then for each part, for each reference:
                (distance from the one before, at first from the start, in units) * 16 + kind, number of the part that is meant,
                and for kinds from PAGE on the offset in that part
Every reference is checked against the image here, and so is that no byte of the code and constants is outside of a part.
"""
import re, struct, sys

ADD32, CALL26, ADR21, PAGE, LO12 = range(5)  # LO12 + n: scaled by 1 << n
KINDS = {("a", 261): ADD32, ("a", 282): CALL26, ("a", 283): CALL26, ("a", 274): ADR21, ("a", 275): PAGE, ("a", 277): LO12, ("a", 278): LO12,
         ("a", 284): LO12 + 1, ("a", 285): LO12 + 2, ("a", 286): LO12 + 3, ("a", 299): LO12 + 4, ("x", 2): ADD32, ("x", 4): ADD32}


def bad(s): sys.exit(f"rt_parts.py: {s}")


class Elf:
    def __init__(self, path):
        self.b = b = open(path, "rb").read()
        self.machine = struct.unpack_from("<H", b, 18)[0]
        at, = struct.unpack_from("<Q", b, 40); size, n, names = struct.unpack_from("<HHH", b, 58)
        self.s = [struct.unpack_from("<IIQQQQIIQQ", b, at + i * size) for i in range(n)]
        self.names = [self.text(self.s[names][4] + s[0]) for s in self.s]

    def text(self, at): return self.b[at:self.b.index(b"\0", at)].decode()

    def data(self, i): return self.b[self.s[i][4]:self.s[i][4] + self.s[i][5]]

    def symbols(self):
        i = next(i for i, s in enumerate(self.s) if s[1] == 2)
        return [struct.unpack_from("<IBBHQQ", self.data(i), k) for k in range(0, self.s[i][5], 24)]


def leb(v):
    r = bytearray()
    while v > 127: r.append(v & 127 | 128); v >>= 7
    r.append(v)
    return r


obj, img = Elf(sys.argv[1]), Elf(sys.argv[3])
arch = {183: "a", 62: "x"}[obj.machine]; unit = 4 if arch == "a" else 1
sec = {n: i for i, n in enumerate(img.names)}
space = {n: (img.s[sec[n]][3], img.s[sec[n]][5]) for n in (".text", ".rodata", ".data", ".bss")}  # address, size
image = bytearray(space[".data"][0] + space[".data"][1])
for n in (".text", ".rodata", ".data"): image[space[n][0]:space[n][0] + space[n][1]] = img.data(sec[n])

# Where the linker has put the sections of the object. Equal constants of many places are one section in the image.
place, out = {}, None
for l in open(sys.argv[2]):
    f = l.split(None, 4)
    if len(f) < 5 or not re.fullmatch(r"[0-9a-f]+", f[0]): continue
    if m := re.match(r"\S+:\((.+)\)$", l.rstrip()[l.index(f[4]):].strip()): place.setdefault((out, m[1]), []).append((int(f[0], 16), int(f[2], 16), int(f[3])))
    elif f[4].strip() in space: out = f[4].strip()
def home(name): return next((o for o in space if name == o or name.startswith(o + ".")), ".data" if name.startswith((".data.rel.ro", ".got")) else None)

parts, of = [], {}  # (address, size, alignment, section of the object)
for i, n in enumerate(obj.names):
    s = obj.s[i]
    if not s[2] & 2 or not s[5]: continue  # not in memory, or empty
    o = home(n)
    if o is None: bad(f"the section {n} is in no part of the image")
    if o in (".data", ".bss"):
        if s[8] > 64 or space[".data"][0] % 64: bad(f"{n} is aligned to more than the 64 bytes by which the data moves")
        of[i] = "data"; continue
    p = place.get((o, n), [])
    if len(p) != 1: bad(f"{n} stands {len(p)} times in the map")
    of[i] = p[0][0]; parts.append((*p[0], i))
parts.sort(); starts = {p[0]: k for k, p in enumerate(parts)}
if len(starts) != len(parts): bad("two parts at one place")
end = 0x400
for a, n, al, i in parts:
    if a < end or a % al or image[end:a].strip(b"\0\xcc"): bad(f"bytes that are no part before {obj.names[i]}")
    end = a + n
if any(image[end:space[".rodata"][0] + space[".rodata"][1]]): bad("bytes behind the last part")


def sx(v, n): return v - (1 << n) if v >> n - 1 else v
def page(at, w): return (at & ~4095) + (sx((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21) << 12)


syms = obj.symbols(); refs = {a: [] for a in starts}; found = []
for i, s in enumerate(obj.s):
    if s[1] != 4 or s[7] not in of: continue
    name = obj.names[s[7]]; base = of[s[7]]
    if base == "data" or obj.s[s[7]][2] & 0x10: bad(f"{name} refers to something: only code and tables may")
    size = parts[starts[base]][1]; table = obj.s[s[7]][2] & 4 == 0
    for k in range(0, s[5], 24):
        off, info, add = struct.unpack_from("<QQq", obj.data(i), k)
        kind = KINDS.get((arch, info & 0xffffffff)); y = syms[info >> 32]; to = of.get(y[3]); at = base + off
        if kind is None: bad(f"a relocation of kind {info & 0xffffffff} in {name}")
        if to is None: bad(f"{name} refers to something outside: {y}")
        if off % unit or off + 4 > size: bad(f"{name}+{off:#x}: a strange place")
        found.append((base, off, kind, y, add, to, struct.unpack_from("<I", image, at)[0], name, size if table else 8 if arch == "x" else 0))
# In a merged section only the image knows the place: its page is in the adrp, the rest in the instruction after it.
low = {}
for base, off, kind, y, add, to, w, *_ in found:
    if kind >= PAGE and obj.s[y[3]][2] & 0x10:
        k = y[3], y[4] + add; v = low.setdefault(k, [None, None]); n = page(base + off, w) if kind == PAGE else (w >> 10 & 0xfff) << kind - LO12; j = kind != PAGE
        if v[j] not in (None, n): bad(f"two places for one constant {k}")
        v[j] = n
for base, off, kind, y, add, to, w, name, slack in found:
    at = base + off
    lo, hi = (space[".data"][0], space[".bss"][0] + space[".bss"][1]) if to == "data" else (to, to + parts[starts[to]][1])
    if kind < PAGE:  # the distance to what is meant; a table counts from its start, and on x86-64 up to 4 more bytes follow
        t = at + (sx(w, 32) + (4 if arch == "x" and not slack > 8 else 0) if kind == ADD32 else 4 * sx(w & 0x3ffffff, 26) if kind == CALL26 else sx((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21))
        if not lo - slack <= t < hi + slack: bad(f"{name}+{off:#x} means {t:#x}, not {lo:#x}..{hi:#x}")
        refs[base].append((off, kind, to, 0)); continue
    if obj.s[y[3]][2] & 0x10: t = sum(low[y[3], y[4] + add])
    else:
        o = obj.names[y[3]]; p = place[home(o), o]
        if len(p) != 1: bad(f"{o} stands {len(p)} times in the map")
        t = p[0][0] + y[4] + add
        if page(at, w) != t & ~4095 if kind == PAGE else (w >> 10 & 0xfff) << kind - LO12 != t & 4095: bad(f"{name}+{off:#x} does not mean {t:#x}")
    if not lo <= t <= hi: bad(f"{name}+{off:#x} means {t:#x}, not {lo:#x}..{hi:#x}")
    refs[base].append((off, kind, to, t - lo))

blocks = []
for a, n, al, i in parts:
    b, was = bytearray(), 0
    for off, kind, to, more in sorted(refs[a]):
        b += leb((off - was) // unit * 16 + kind) + leb(len(parts) if to == "data" else starts[to]); was = off
        if kind >= PAGE: b += leb(more)
    blocks.append(b)
r, end = leb(unit) + leb(len(parts)), 0x400
for (a, n, al, i), b in zip(parts, blocks):
    r += leb(a - end) + leb(n) + leb(al.bit_length() - 1) + leb(len(b)); end = a + n
r += b"".join(blocks)
open(sys.argv[4], "wb").write(r)
print(f"{len(parts)} parts, {len(found)} references, {len(r)} bytes")
