#!/usr/bin/env python3
"""The small functions of the runtime as LLVM IR, for release/rt_inline.sh: rt_inline.py ARM64 AMD64 OUT.ll

ARM64.ll is the runtime as one module, ARM64.module the symbols of its object file with their sizes, ARM64.image those of
native/rt/rt_arm64.elf; the same for AMD64. OUT.ll has the functions that are the same text for both processors.

It is read by zc (compiler/llvm/inline.zepto): blocks that start with `;;NAME USES...`, where USES are the blocks that this one
needs. A function that programs can call is `available_externally`: LLVM inlines it or calls the one of the image. What
such a function uses must be in the image too:
  - a function that other files can call, and data whose name stands once there and has the same size: by its name. A static
    function may have got another signature in the image, and data that a compiler has split or shrunk has another name;
  - a static function: as a copy in the program, `rt.NAME`, if it is small or never returns;
  - a string and other small constants without addresses: as a copy, named by its content.
Every clang from version 18 on has to understand the text, so it is written with what LLVM 18 knows: a newer hint is left
out, and a function that needs something newer is not offered.
"""
import hashlib, re, sys

LIMIT = 25  # instructions: more made programs slower to compile and not faster to run (wt/handoff/build-time.md)
LONGER = {"rt_alloc", "strSlice", "strSlice_at", "strSub_at", "list_new_in", "map_new_at", "list_for"}  # little is left of them with the constants that programs give them
CONSTANT = 256  # bytes of a constant that is copied
INTRINSICS = re.compile(r"llvm\.(memcpy|memmove|memset|[su](add|sub|mul)\.with\.overflow|[su](min|max)|abs|ct[lt]z|ctpop|bswap|fsh[lr]|"
                        r"fabs|sqrt|floor|ceil|trunc|copysign|fma|minimum|maximum|expect)\.")
NAME = re.compile(r"@([\w.$]+)")
KEEP = {"alwaysinline", "cold", "nofree", "noreturn", "nosync", "nounwind", "norecurse", "willreturn", "nomerge", "noalias", "nonnull", "noundef", "zeroext", "signext"}
NOT18 = (" asm ", "splat (", "ptrtoaddr", "musttail", "blockaddress", "returns_twice", "align 536870912")


def bracket(s, at):
    """The place after the bracket that closes the one at s[at - 1]."""
    d = 1
    while d: d += {"(": 1, "[": 1, "{": 1, "<": 1, ")": -1, "]": -1, "}": -1, ">": -1}.get(s[at], 0); at += 1
    return at


def plain(s):
    """Without the hints that LLVM 18 does not know, and those that say nothing here."""
    for a in ("captures(", "initializes(", "range(", "nofpclass("):
        while a in s: k = s.index(a); s = s[:k] + s[bracket(s, k + len(a)):].lstrip(" ")
    s = re.sub(r"\b(dead_on_return|dead_on_unwind|samesign|local_unnamed_addr|unnamed_addr|dso_local|tail|fastcc|noundef) ", "", s)
    s = re.sub(r"\bnocreateundeforpoison\b", "", s)
    s = re.sub(r"\b(getelementptr)( inbounds)?( nusw| nuw)*", r"\1\2", s)
    if re.search(r"\bcall\b|^define|^declare", s) and "(" in s:  # see head()
        at = s.index("(", s.index("@") if "@" in s else 0)
        s = re.sub(r"\b(zero|sign)ext ", "", s[:at]) + s[at:]
    return re.sub(r"\b(trunc|uitofp)( nuw| nsw| nneg)+", r"\1", s)


def symbols(path):
    """The names of llvm-nm -S that stand there once, with their sizes."""
    r = {}
    for l in open(path):
        f = l.split()
        if len(f) == 4: r.setdefault(f[3], []).append(int(f[1], 16))
    return {n: s[0] for n, s in r.items() if len(s) == 1}


class Runtime:
    def __init__(self, path):
        self.funcs, self.globs, self.types, self.groups, self.mds, self.decls = {}, {}, {}, {}, {}, {}
        cur = None
        for l in open(path + ".ll").read().split("\n"):
            if cur is not None:
                cur.append(l)
                if l == "}": cur = None
            elif l.startswith("define "): cur = self.funcs[NAME.search(l).group(1)] = [l]
            elif l.startswith("declare "): self.decls[NAME.search(l).group(1)] = l
            elif m := re.match(r"attributes (#\d+) = \{(.*)\}$", l): self.groups[m.group(1)] = m.group(2)
            elif m := re.match(r"(!\d+) = (?:distinct )?(.*)$", l): self.mds[m.group(1)] = m.group(2)
            elif m := re.match(r"@([\w.$]+) = (.*)$", l): self.globs[m.group(1)] = m.group(2)
            elif m := re.match(r"(%[\w.]+) = type .*$", l): self.types[m.group(1)] = l
        self.module, self.image = symbols(path + ".module"), symbols(path + ".image")
        self.blocks = {}  # name: (text, uses)
        self.known = {}  # what a name becomes, or None

    def memory(self, l):
        """What the function of this line does with memory, `memory(...)` or nothing. Without it a loop loads everything again behind
        every call that only reads. LLVM 18 does not know every kind: one that is touched less than the rest is left out, with
        one that is touched more nothing is said."""
        g = re.search(r"#\d+", l); m = g and re.search(r"\bmemory\(([^()]*)\)", self.groups[g.group(0)])
        if not m: return ""
        rank = {"none": 0, "read": 1, "write": 1, "readwrite": 2}
        rest, kinds = "none", []
        for x in m.group(1).split(", "):
            if ": " not in x: rest = x; continue
            kind, how = x.split(": ")
            if kind in ("argmem", "inaccessiblemem"): kinds.append(x)
            elif how != rest and rank[how] >= rank[rest]: return ""
        return "memory(" + ", ".join(([rest] if rest != "none" or not kinds else []) + kinds) + ")"

    def group(self, m): return " ".join(a for a in re.sub(r'"[^"]*"(="[^"]*")?|\w+\([^()]*\)', " ", self.groups[m.group(0)]).split() if a in KEEP)

    def static(self, n): return re.match(r"define (dso_local )?internal ", self.funcs[n][0])

    def head(self, n):
        """Result, parameters and attributes. The caller extends a bool, as argument and as result: the image for ARM64 is
        made by GCC, and there neither side may expect it of the other; for x86-64 the callee expects it."""
        h = plain(re.sub(r"#\d+", self.group, self.funcs[n][0]))
        at = h.index("@" + n + "(") + len(n) + 2; end = bracket(h, at)
        attrs = [a for a in h[end:].split() if a in KEEP] + [self.memory(self.funcs[n][0])]
        return h[:h.index("@")].split()[-1], h[at:end], " ".join(attrs).strip()

    def body(self, n):
        ls = []
        for l in self.funcs[n][1:]:
            if "@llvm.lifetime." in l or "@llvm.assume" in l: continue
            prof = re.search(r", !prof (!\d+)", l)
            l = re.sub(r"(, | )![\w.]+ ![\d{}]+", "", l)
            if prof and self.mds[prof.group(1)].startswith('!{!"branch_weights"'): l += ", !prof " + self.mds[prof.group(1)].replace('!"expected", ', "")
            l = plain(re.sub(r"#\d+", self.group, l)).rstrip()
            # as the calls that compiler/llvm/llgen.zepto writes: one that fails says from which line it was made, and a function
            # of the runtime is not the one of the C library with the same name
            if m := re.search(r"\bcall [^@]*@(?!llvm\.)[\w.$]+\(", l):
                at = bracket(l, m.end())
                l = l[:at] + " nobuiltin nomerge" + l[at:].replace(" nomerge", "")
            ls.append(l)
        return "\n".join(ls)

    def size(self, n): return sum(1 for l in self.funcs[n][1:-1] if l.startswith("  ") and not re.match(r"\s+(\]|i\d+ -?\d+, label)", l))

    def take(self, n):
        """Makes the block of a function with its body, if all that it uses can be had; what it is called, or None."""
        name = "rt." + n if self.static(n) else n
        if name in self.blocks: return name
        t = self.body(n)
        if any(x in t for x in NOT18) or re.search(r"<\d+ x ", t): return None
        if "noinline" in self.groups[re.search(r"#\d+", self.funcs[n][0]).group(0)] and not self.static(n): return None
        new = {}
        for u in dict.fromkeys(NAME.findall(t)):
            new[u] = name if u == n else self.use(u)
            if new[u] is None: return None
        result, params, attrs = self.head(n)
        t = NAME.sub(lambda m: "@" + new[m.group(1)], t)
        kind = "internal" if self.static(n) else "available_externally hidden"
        if n in LONGER: attrs = attrs.replace("alwaysinline", "")  # LLVM sees what is left of it, and decides
        # #0 is the group of the program's own functions in compiler/llvm/llgen.zepto: each keeps a frame record, also one that never
        # returns, or the calls that led to an error could not be named
        self.add(name, f"define {kind} {result} @{name}({params} {attrs.replace('nounwind', '')}".rstrip() + " #0 {\n" + t)
        return name

    def add(self, name, t):
        self.blocks[name] = t, sorted({"@" + n for n in NAME.findall(t)} | set(re.findall(r"%struct\.[\w.]+", t)) - {"@" + name})
        for s in re.findall(r"%struct\.[\w.]+", t): self.type(s)

    def type(self, s):
        if s in self.blocks: return
        inner = sorted(set(re.findall(r"%struct\.[\w.]+", self.types[s])) - {s})
        self.blocks[s] = self.types[s], inner
        for i in inner: self.type(i)

    def use(self, n):
        """The name under which a block can use n, or None."""
        if n not in self.known:
            self.known[n] = None  # a circle of static functions is not taken
            self.known[n] = self.find(n)
        return self.known[n]

    def find(self, n):
        if n.startswith("llvm."):
            if not INTRINSICS.match(n): return None
            d = self.decls[n]; self.add(n, plain(d[:bracket(d, d.index("(") + 1)]))
            return n
        if n in self.funcs:
            if self.static(n):
                return self.take(n) if self.size(n) <= LIMIT or "noreturn" in self.head(n)[2] else None
            if n not in self.image: return None
            self.known[n] = n
            if (self.size(n) <= LIMIT or n in LONGER) and self.take(n): return n
            result, params, attrs = self.head(n)
            params = re.sub(r" %[\w.]+(?=[,)])", "", params)
            self.add(n, f"declare hidden {result} @{n}({params} {attrs}".rstrip())
            return n
        if n in self.decls:  # written in assembly
            if n not in self.image: return None
            d = plain(re.sub(r"#\d+", self.group, self.decls[n])); at = bracket(d, d.index("(") + 1)
            result = d[:d.index("@")].split()[-1]
            self.add(n, f"declare hidden {result} {d[d.index('@'):at]} {' '.join(a for a in d[at:].split() if a in KEEP)} {self.memory(self.decls[n])}".rstrip())
            return n
        rest = re.sub(r"^((internal|private|common|hidden|dso_local|local_unnamed_addr|unnamed_addr) )*", "", self.globs[n])
        kind, rest = rest.split(" ", 1)
        align = m.group(0) if (m := re.search(r", align (\d+)", rest)) else ""
        if kind == "constant" and "@" not in rest and self.module.get(n, 0) <= CONSTANT:
            name = "rt." + hashlib.sha256(re.sub(r", align \d+", "", rest).encode()).hexdigest()[:12]
            self.add(name, f"@{name} = private unnamed_addr constant {rest}")
            return name
        if n not in self.image or self.image[n] != self.module.get(n): return None
        self.add(n, f"@{n} = external hidden {kind} [{self.image[n]} x i8]{align}")
        return n


a, b = Runtime(sys.argv[1]), Runtime(sys.argv[2])
sigs = [l.split("\t")[0] for l in open("native/release_test/sigs.txt")]
for r in a, b:
    for n in sigs:
        if n in r.funcs and not r.static(n): r.use(n)
ALIGN = re.compile(r"align (\d+)")
def bare(t): return re.sub(r"align \d+| (zero|sign)ext\b", "", t)
for n in a.blocks:  # what only one of them says: that the caller extends (x86-64), more about an address (then the less counts)
    if n in b.blocks and a.blocks[n] != b.blocks[n] and bare(a.blocks[n][0]) == bare(b.blocks[n][0]):
        least = iter([min(x, y, key=int) for x, y in zip(ALIGN.findall(a.blocks[n][0]), ALIGN.findall(b.blocks[n][0]))])
        a.blocks[n] = b.blocks[n] = ALIGN.sub(lambda m: "align " + next(least), b.blocks[n][0]), b.blocks[n][1]
keep = {n for n in a.blocks if b.blocks.get(n) == a.blocks[n]}
while bad := {n for n in keep if any(u.lstrip("@") not in keep for u in a.blocks[n][1])}: keep -= bad
with open(sys.argv[3], "w") as f:
    for n in sorted(keep):
        t, uses = a.blocks[n]
        name = n if n.startswith("%") else "@" + n
        f.write(";;" + " ".join([name, *(u for u in uses if u != name)]) + "\n" + t + "\n")
if len(sys.argv) > 4:  # why the functions named are not there
    for n in sys.argv[4:]:
        for r in a, b:
            x = r.blocks.get(n, ("",))[0]
            print("---", n, r.size(n), "kept" if n in keep else "", "\n" + x, [u for u in set(NAME.findall("\n".join(r.funcs[n]))) if r.use(u) is None])
got = [n for n in sigs if n in keep and a.blocks[n][0].startswith("define")]
print(f"{len(got)} functions to inline; small and left out: " + " ".join(n for n in sigs if n not in got and n in a.funcs and not a.static(n) and a.size(n) <= LIMIT))
