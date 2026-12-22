"""What the compiler makes of a program, read from its intermediate representation (`zc emit-ir`), for tests of
things that no output of the program shows: which routes only read, what a program declares about stored data,
which functions and texts are in it, and whether two sources are the same program.

    python3 tests/ir.py path/to/zepto PROGRAM.zepto       prints the module in the form in which `same` compares it
"""
import bisect, re, subprocess, sys, tempfile
from pathlib import Path


class Failed(Exception):
    """The compiler refused the program: the exit status and what it said."""
    def __init__(self, code, err):
        super().__init__(f"exit status {code}\n{err}")
        self.code, self.err = code, err


def emit(zepto, path, test=False, timeout=60):
    """The module of a program (a file or a folder); test: with its tests, as `zepto test` compiles it."""
    lib = Path(zepto).resolve().parent.parent / "lib/zepto"
    with tempfile.TemporaryDirectory(prefix="ir-") as d:
        cmd = [lib / "zc", "emit-ir", *(["--test"] if test else []), path, "-o", f"{d}/ir", "--rt", lib / "rt_arm64.elf"]
        r = subprocess.run([str(x) for x in cmd], capture_output=True, timeout=timeout)
        if r.returncode:
            raise Failed(r.returncode, r.stderr.decode("utf-8", "replace"))
        return Module(Path(d, "ir").read_text())


class Module:
    """data is one block of bytes; syms names places in it; rels says which words hold the address of a name."""
    def __init__(self, text):
        self.data, self.syms, self.rels, self.funcs = bytearray(), {}, {}, {}
        lines = iter(text.split("\n"))
        assert next(lines) == "zepto-ir 1", "another version of the text of a module"
        for l in lines:
            key, _, rest = l.partition(" ")
            if key == "x": self.data += bytes.fromhex(rest)
            elif key == "sym":
                name, at = rest.split(" ")
                self.syms[name] = int(at)
            elif key == "rel":
                at, name, add = rest.split(" ")
                self.rels[int(at)] = (name, int(add))
            elif key == "func":
                body = self.funcs[rest] = []
                for l in lines:
                    if l == "end": break
                    body.append(l)
        self.starts = sorted(set(self.syms.values()))
        self.name_at = {at: name for name, at in self.syms.items()}

    def word(self, at): return int.from_bytes(self.data[at:at + 8], "little")

    def place(self, at):
        """Where the address stored at `at` leads in the data, or None for 0."""
        if at not in self.rels: return None
        name, add = self.rels[at]
        return self.syms[name] + add

    def function(self, at): return self.rels[at][0] if at in self.rels else None

    def text_at(self, at):
        """The str that stands at a place: {length, address of the bytes, the bytes}."""
        return self.data[at + 16:at + 16 + self.word(at)].decode("utf-8", "replace")

    def text(self, at, none=""):
        """The str whose address is stored at `at`."""
        to = self.place(at)
        return none if to is None else self.text_at(to)

    def is_text(self, at):
        name, add = self.rels.get(at + 8, ("", 0))
        return add == 16 and self.syms.get(name) == at

    def texts(self):
        """Every text of the program."""
        return [self.text_at(a) for a in self.starts if self.is_text(a)]

    def calls(self, name):
        """How often the code calls a function whose name matches the regular expression."""
        return sum(1 for f in self.funcs.values() for l in f if l.startswith("call ") and re.fullmatch(name, l.split(" ")[11]))

    # --- the tables that the runtime reads (native/rt/web.c and table.h) ---

    def routes(self):
        """{"GET /path": "reads" (runs with memory of its own, changes nothing), "events" or ""}"""
        at = self.syms["routes"]
        return {self.text(r) + " " + self.text(r + 8): ["", "reads", "events"][self.word(r + 24)] for r in range(at + 8, at + 8 + 32 * self.word(at), 32)}

    def everys(self):
        """The places of the `every` blocks, each with its two functions in the program."""
        at = self.syms["everys"]
        rs = range(at + 8, at + 8 + 24 * self.word(at), 24)
        assert all(self.function(r + k) in self.funcs for r in rs for k in (8, 16))
        return [self.text(r) for r in rs]

    def columns(self, at, n):
        out = []
        for c in range(at or 0, (at or 0) + 56 * n, 56):
            col = {"name": self.text(c), "type": self.text(c + 8), "at": self.text(c + 24)}
            if self.text(c + 16): col["was"] = self.text(c + 16)
            if self.word(c + 32) & 1: col["default"] = True
            if self.word(c + 32) & 2: col["unique"] = True
            out.append(col)
        return out

    def stored(self):
        """What the program declares about stored data: tables, migrates, drops and types."""
        p = self.syms["program_tables"]
        lists = lambda k, size: range(self.place(p + 32 + 8 * k) or 0, (self.place(p + 32 + 8 * k) or 0) + size * self.word(p + 8 * k), size)
        tables, migrates = [], []
        for t in (self.place(x) for x in lists(0, 8)):
            tables.append({"name": self.text(t + 8), "was": self.text(t + 16), "at": self.text(t + 24), "columns": self.columns(self.place(t + 48), self.word(t + 40))})
        for m in (self.place(x) for x in lists(1, 8)):
            table, old = self.place(m + 8), self.place(m + 16)
            strs = lambda n, a: [self.text((self.place(m + a) or 0) + 8 * i) for i in range(self.word(m + n))]
            migrates.append({"name": self.text(m), "table": "" if table is None else self.text(table + 8), "old": "" if old is None else self.text(old + 16),
                             "columns": self.columns(self.place(m + 24), self.word(m + 32)), "hash": self.text(m + 40), "at": self.text(m + 48),
                             "sets": strs(56, 80), "names": strs(64, 88), "changes": strs(72, 96), "run": self.function(m + 104)})
        drops = [(self.text(d), self.text(d + 8), self.text(d + 16)) for d in lists(2, 24)]
        return {"tables": tables, "migrates": migrates, "drops": drops, "types": {self.text(t): self.text(t + 8) for t in lists(3, 16)}}

    # --- comparing ---

    def same(self, moved=False):
        """The module as a text that two sources of the same program share: without the lines of the instructions, and
        with the data numbered as the code first uses it. moved: also without the places and the texts of asserts that
        the program carries, which change when `zepto fmt` moves or rewrites a line."""
        names, order = {}, []       # the start of a piece of data -> its number

        def number(name):
            if name not in self.syms: return name
            at = self.syms[name]
            if at not in names:
                names[at] = f"@{len(names)}"
                order.append(at)
            return names[at]

        out = []
        for f, body in self.funcs.items():
            out.append(f"func {f}")
            for l in body:
                p = l.split(" ")
                if len(p) > 13:         # op dst a b c imm cond size hdr LINE FILE symbol then else arguments
                    p[9] = p[10] = "."
                    p[11] = number(p[11])
                out.append(" ".join(p))
        done = 0
        for start in [None, *self.starts]:      # what the code names, then the rest in its own order
            if start is not None: number(self.name_at[start])
            while done < len(order):            # grows while the pieces name others
                at = order[done]; done += 1
                if self.is_text(at):
                    s = self.text_at(at)
                    if moved: s = "assert ..." if s.startswith("assert ") else re.sub(r"\.zepto:\d+", ".zepto:N", s)
                    out.append(f"{names[at]} {s!r}")
                    continue
                i = bisect.bisect_right(self.starts, at)
                end = self.starts[i] if i < len(self.starts) else len(self.data)
                words = [f"{number(self.rels[a][0])}+{self.rels[a][1]}" if a in self.rels else self.data[a:min(a + 8, end)].hex() for a in range(at, end, 8)]
                out.append(f"{names[at]} " + " ".join(words))
        return "\n".join(out)


if __name__ == "__main__":
    try:
        print(emit(sys.argv[1], sys.argv[2]).same())
    except Failed as e:
        sys.exit(str(e))
