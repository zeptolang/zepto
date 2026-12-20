"""Random programs for the differential test of the native backend.

usage: rand.py ZEPTO N [--seed S] [--bundle K] [--jobs J] [--keep DIR] [--print I]

Makes N random programs from the seed, built only from what the finished stages of the native backend
translate, and compares the Go build with the native build of each (stdout, exit status, error message).
Building through Go takes a quarter of a second, so K programs (default 50) share one file: every
program is a set of functions and globals with its own prefix, and the file's main runs them one after
the other, each in its own try. When a file differs, its programs are run again one by one, each as a
file of its own (then an uncaught error ends the process), and the first that differs is shown and,
with --keep, saved. --bundle 1 tests every program as its own file from the start.
--print I writes program I of the seed to stdout and stops.
The last line is RANDOM OK or RANDOM FAILED."""
import concurrent.futures, importlib.util, os, random, sys, tempfile

argv = sys.argv[1:]
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("zdiff", os.path.join(here, "diff.py"))
zdiff = importlib.util.module_from_spec(spec)
spec.loader.exec_module(zdiff)

INTS = ["0", "1", "2", "3", "5", "7", "10", "63", "64", "100", "255", "1000", "65536", "1000003", "2147483647", "4294967296",
        "4611686018427387904", "9223372036854775807", "-1", "-2", "-7", "-100", "-9223372036854775807"]
FLOATS = ["0.0", "0.5", "1.0", "1.5", "2.0", "0.1", "0.2", "0.3", "3.7", "2.675", "1e-3", "1e3", "123.456", "0.001", "7.0", "1e10", "3.14159",
          "1e-9", "33.33", "0.7", "9.99", "1e15", "-0.5", "-2.5", "-1.0"]


class Gen:
    def __init__(self, rnd, prefix):
        self.r = rnd
        self.p = prefix
        self.n = 0
        self.scopes = []      # lists of (name, type)
        self.fns = []         # (name, [param types], result type)
        self.globals = []
        self.lines = []
        self.depth = 0
        self.loops = 0
        self.ret = None
        self.fuel = 0

    def name(self, kind="v"):
        self.n += 1
        return "%s%s%d" % (self.p, kind, self.n)

    def emit(self, s):
        self.lines.append("    " * self.depth + s)

    def vars(self, t):
        return [n for sc in self.scopes for n, vt in sc if vt == t] + [n for n, vt in self.globals if vt == t]

    def typ(self):
        return self.r.choice(["int", "int", "float", "float", "bool"])

    # --- expressions ---
    def expr(self, t, d=0):
        r = self.r
        self.fuel -= 1
        leaf = d >= 4 or self.fuel < 0 or r.random() < 0.25
        vs = self.vars(t)
        if leaf:
            if vs and r.random() < 0.7:
                return r.choice(vs)
            return self.lit(t)
        return getattr(self, "e_" + t)(d + 1)

    def lit(self, t):
        r = self.r
        if t == "int":
            return r.choice(INTS) if r.random() < 0.5 else str(r.randint(-20, 20))
        if t == "float":
            return r.choice(FLOATS) if r.random() < 0.7 else "%s.%s" % (r.randint(0, 99), r.randint(0, 999))
        return r.choice(["true", "false"])

    def call(self, t, d):
        fs = [f for f in self.fns if f[2] == t]
        if not fs:
            return None
        f = self.r.choice(fs)
        return "%s(%s)" % (f[0], ", ".join(self.expr(pt, d) for pt in f[1]))

    def e_int(self, d):
        r = self.r
        e = lambda: self.expr("int", d)
        f = lambda: self.expr("float", d)
        k = r.randint(0, 27)
        if k < 8:
            return "(%s %s %s)" % (e(), r.choice(["+", "-", "*", "+", "-", "*", "//", "%"]), e())
        if k < 10:
            return "(%s %s %s)" % (e(), r.choice(["//", "%"]), r.choice(["2", "3", "7", "10", "16", "1000", "65536", "2147483648"]))
        if k == 10:
            return "(%s %s %s)" % (e(), r.choice(["&", "|", "^"]), e())
        if k == 11:
            return "(%s %s %s)" % (e(), r.choice(["<<", ">>"]), r.choice(["0", "1", "3", "7", "31", "62", "63", "64", "70", "-1", e()]))
        if k == 12:
            return "(%s ** %s)" % (e(), r.choice(["0", "1", "2", "3", "5", "10", "62", "63", "64", "(0 + %s)" % e()]))
        if k == 13:
            return "(-%s)" % e()
        if k == 14:
            return "(~%s)" % e()
        if k == 15:
            return "%s(%s)" % (r.choice(["abs", "isqrt"]), e())
        if k == 16:
            return "%s(%s)" % (r.choice(["min", "max"]), ", ".join(e() for _ in range(r.randint(2, 4))))
        if k == 17:
            return "%s(%s, (0 + %s))" % (r.choice(["trunc_div", "trunc_mod", "gcd", "lcm", "pow"]), e(), e())
        if k == 18:
            return "pow(%s, %s, %s)" % (e(), e(), e())
        if k == 19:
            return "%s(%s)" % (r.choice(["int", "round", "floor", "ceil"]), f())
        if k == 20:
            return "int(%s)" % self.expr("bool", d)
        if k == 21:
            return "(if %s { %s } else { %s })" % (self.expr("bool", d), e(), e())
        if k < 25:
            c = self.call("int", d)
            if c:
                return c
        return "(%s %s %s)" % (e(), r.choice(["+", "-", "*"]), e())

    def e_float(self, d):
        r = self.r
        e = lambda: self.expr("float", d)
        k = r.randint(0, 26)
        if k < 9:
            return "(%s %s %s)" % (e(), r.choice(["+", "-", "*", "+", "-", "*", "/"]), e())
        if k < 13:  # products next to sums: Go fuses them
            form = r.choice(["({} * {} + {})", "({} + {} * {})", "({} * {} - {})", "({} - {} * {})", "(-({} * {}) + {})", "({} * {} + {} * {})",
                             "({} * {} - {} * {})", "(-{} * {} - {})"])
            return form.format(e(), e(), e(), e())
        if k == 13:
            return "(%s %s %s)" % (e(), r.choice(["//", "%", "**"]), r.choice([e(), "2.0", "0.5", "3.0", "-1.0"]))
        if k == 14:
            return "(-%s)" % e()
        if k == 15:
            return "float(%s)" % self.expr("int", d)
        if k == 16:
            return "%s(%s)" % (r.choice(["abs", "sqrt", "sin", "cos", "tan", "exp", "log", "atan", "asin", "acos", "log2", "log10"]), e())
        if k == 17:
            return "%s(%s)" % (r.choice(["min", "max"]), ", ".join(e() for _ in range(r.randint(2, 3))))
        if k == 18:
            return "round(%s, %s)" % (e(), r.choice(["0", "1", "2", "3", "6", "-1", "-2", "10"]))
        if k == 19:
            return r.choice(["pi", "atan2(%s, %s)" % (e(), e()), "log(%s, %s)" % (e(), e()), "pow(%s, %s)" % (e(), e())])
        if k == 20:
            return "(if %s { %s } else { %s })" % (self.expr("bool", d), e(), e())
        if k < 24:
            c = self.call("float", d)
            if c:
                return c
        return "(%s %s %s)" % (e(), r.choice(["+", "-", "*"]), e())

    def e_bool(self, d):
        r = self.r
        k = r.randint(0, 12)
        t = r.choice(["int", "int", "float"])
        if k < 5:
            return "(%s %s %s)" % (self.expr(t, d), r.choice(["==", "!=", "<", "<=", ">", ">="]), self.expr(t, d))
        if k == 5:
            return "(%s %s %s %s %s)" % (self.expr(t, d), r.choice(["<", "<=", "=="]), self.expr(t, d), r.choice(["<", "<=", ">", "!="]), self.expr(t, d))
        if k < 8:
            return "(%s %s %s)" % (self.expr("bool", d), r.choice(["and", "or"]), self.expr("bool", d))
        if k == 8:
            return "(not %s)" % self.expr("bool", d)
        if k == 9:
            return "(%s %s %s)" % (self.expr("bool", d), r.choice(["==", "!=", "&", "|", "^"]), self.expr("bool", d))
        if k == 10:
            return "bool(%s)" % self.expr(r.choice(["int", "float"]), d)
        c = self.call("bool", d)
        return c or "(%s < %s)" % (self.expr("int", d), self.expr("int", d))

    # --- statements ---
    def block(self, n):
        self.scopes.append([])
        self.depth += 1
        for _ in range(n):
            self.stmt()
        self.depth -= 1
        self.scopes.pop()

    def stmt(self):
        r = self.r
        self.fuel = 12
        k = r.randint(0, 22)
        nest = self.depth < 5
        if k < 5:
            t = self.typ()
            e = self.expr(t)
            v = self.name()
            self.emit("let %s = %s" % (v, e))
            self.scopes[-1].append((v, t))
        elif k < 9:
            t = self.typ()
            vs = self.vars(t)
            if not vs:
                return self.emit("print(%s)" % self.expr(t))
            v = r.choice(vs)
            if t == "bool" or r.random() < 0.4:
                self.emit("%s = %s" % (v, self.expr(t)))
            elif t == "int":
                self.emit("%s %s %s" % (v, r.choice(["+=", "-=", "*=", "//=", "%=", "+=", "-="]), self.expr(t)))
            else:
                self.emit("%s %s %s" % (v, r.choice(["+=", "-=", "*=", "/=", "+=", "+="]), r.choice([self.expr(t), "%s * %s" % (self.expr(t), self.expr(t))])))
        elif k < 13:
            self.emit("print(%s)" % ", ".join(self.expr(self.typ()) for _ in range(r.randint(1, 3))))
        elif k < 15 and nest:
            self.emit("if %s {" % self.expr("bool"))
            self.block(r.randint(1, 3))
            for _ in range(r.randint(0, 2) if r.random() < 0.3 else 0):
                self.emit("} elif %s {" % self.expr("bool"))
                self.block(r.randint(1, 2))
            if r.random() < 0.5:
                self.emit("} else {")
                self.block(r.randint(1, 3))
            self.emit("}")
        elif k < 17 and nest and self.loops < 2:
            v = self.name("i")
            form = r.randint(0, 3)
            if form == 0:
                head = "range(%d)" % r.randint(0, 6)
            elif form == 1:
                head = "range(%d, %d)" % (r.randint(-3, 3), r.randint(-3, 8))
            elif form == 2:
                head = "range(%d, %d, %s)" % (r.randint(-5, 10), r.randint(-5, 10), r.choice(["1", "2", "3", "-1", "-2"]))
            else:
                head = "range(%d, %d, (%s) %% 4)" % (r.randint(-5, 10), r.randint(-5, 10), self.expr("int", 3))
            self.emit("for %s in %s {" % (v, head))
            self.scopes.append([(v, "int")])
            self.loops += 1
            self.block(r.randint(1, 3))
            self.loops -= 1
            self.scopes.pop()
            self.emit("}")
        elif k == 17 and nest and self.loops < 2:
            v = self.name("k")
            self.emit("let %s = 0" % v)
            self.scopes[-1].append((v, "int"))
            self.emit("while %s < %d and %s {" % (v, r.randint(1, 5), self.expr("bool")))
            self.loops += 1
            self.depth += 1
            self.emit("%s += 1" % v)
            self.depth -= 1
            self.block(r.randint(1, 3))
            self.loops -= 1
            self.emit("}")
        elif k == 18 and self.loops > 0:
            self.emit("if %s { %s }" % (self.expr("bool"), r.choice(["break", "continue"])))
        elif k == 19 and nest:
            self.emit("try {")
            self.block(r.randint(1, 3))
            e = self.name("e")
            self.emit("} catch %s {" % e)
            self.depth += 1
            self.emit('print("caught", %s)' % e)
            self.depth -= 1
            self.block(r.randint(0, 2))
            self.emit("}")
        elif k == 20 and self.ret is not None:
            self.emit("if %s { return %s }" % (self.expr("bool"), self.expr(self.ret) if self.ret != "void" else ""))
        elif k == 21:
            self.emit('if %s { fail("f%d") }' % (self.expr("bool"), r.randint(0, 9)))
        else:
            # A product kept in a variable and used in a sum: Go fuses these too.
            a, b = self.expr("float", 3), self.expr("float", 3)
            v = self.name()
            self.emit("let %s = %s * %s" % (v, a, b))
            self.scopes[-1].append((v, "float"))
            self.emit("print(%s %s %s)" % (r.choice([v, self.expr("float", 3)]), r.choice(["+", "-"]), r.choice([v, self.expr("float", 3)])))

    def function(self):
        r = self.r
        name = self.name("f")
        ps = [(self.name("a"), self.typ()) for _ in range(r.randint(0, 4))]
        ret = r.choice(["int", "float", "bool", "void"])
        self.emit("fn %s(%s)%s {" % (name, ", ".join("%s: %s" % q for q in ps), "" if ret == "void" else " -> " + ret))
        self.scopes = [list(ps)]
        self.ret = ret
        self.depth = 1
        if r.random() < 0.3 and ps and ps[0][1] == "int" and ret != "void":  # bounded recursion on the first parameter
            self.emit("if %s <= 0 or %s > 12 { return %s }" % (ps[0][0], ps[0][0], self.lit(ret)))
            rest = ", ".join(self.expr(t, 3) for _, t in ps[1:])
            v = self.name()
            self.emit("let %s = %s(%s - 1%s)" % (v, name, ps[0][0], ", " + rest if rest else ""))
            self.scopes[-1].append((v, ret))
        for _ in range(r.randint(1, 5)):
            self.stmt()
        if ret != "void":
            self.emit("return %s" % self.expr(ret))
        self.depth = 0
        self.emit("}")
        self.fns.append((name, [t for _, t in ps], ret))
        self.scopes, self.ret = [], None

    def program(self):
        r = self.r
        for _ in range(r.randint(0, 3)):
            t = self.typ()
            g = self.name("g")
            self.emit("let %s = %s" % (g, self.lit(t)))
            self.globals.append((g, t))
        for _ in range(r.randint(0, 3)):
            self.function()
        self.emit("fn %smain() {" % self.p)
        self.scopes = [[]]
        self.depth = 1
        self.ret = None
        for _ in range(r.randint(3, 10)):
            self.stmt()
        for n, t in self.scopes[0] + self.globals:
            self.emit("print(%s)" % n)
        self.depth = 0
        self.emit("}")
        return "\n".join(self.lines) + "\n"


def program(seed, i, prefix):
    return Gen(random.Random("%s/%d" % (seed, i)), prefix).program()


def bundle(seed, ids):
    text = "".join(program(seed, i, "p%d_" % i) for i in ids)
    text += "fn main() {\n"
    for i in ids:
        text += '    try {\n        print("== %d")\n        p%d_main()\n    } catch e {\n        print("error:", e)\n    }\n' % (i, i)
    return text + "}\n"


def main():
    if len(argv) < 2:
        sys.exit(__doc__)
    zepto, n = os.path.abspath(argv[0]), int(argv[1])
    seed, k, jobs, keep, show = "1", 50, 3, None, None
    i = 2
    while i < len(argv):
        if argv[i] == "--seed": seed = argv[i + 1]
        elif argv[i] == "--bundle": k = int(argv[i + 1])
        elif argv[i] == "--jobs": jobs = int(argv[i + 1])
        elif argv[i] == "--keep": keep = argv[i + 1]
        elif argv[i] == "--print": show = int(argv[i + 1])
        i += 2
    if show is not None:
        print(program(seed, show, ""), end="")
        return
    ctx = zdiff.context(zepto, 1, [], [], None, jobs)
    tmp = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    count = zdiff.collections.Counter()
    why = zdiff.collections.Counter()
    failed = []

    def check(ids):
        path = os.path.join(tmp, "r%d.zepto" % ids[0])
        open(path, "w").write(bundle(seed, ids) if k > 1 else program(seed, ids[0], ""))
        _, kind, detail = zdiff.one(path, ctx)
        os.remove(path)
        if kind == "same" or len(ids) == 1:
            return [(ids, kind, detail)]
        out = []  # which of them?
        for i in ids:
            path = os.path.join(tmp, "s%d.zepto" % i)
            open(path, "w").write(program(seed, i, ""))
            _, kind1, detail1 = zdiff.one(path, ctx)
            os.remove(path)
            out.append(([i], kind1, detail1))
        if all(x[1] == "same" for x in out):  # only together
            out.append((ids, kind, "the programs differ only when run together in one file\n" + detail))
        return out

    groups = [list(range(a, min(a + k, n))) for a in range(0, n, k)]
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for res in ex.map(check, groups):
            for ids, kind, detail in res:
                count[kind] += len(ids)
                if kind == "unsupported": why[detail] += len(ids)
                if kind == "different": failed.append((ids, detail))
    os.rmdir(tmp)
    for ids, detail in failed[:5]:
        print("DIFFERENT: program %s of seed %s (rand.py ZEPTO 0 --seed %s --print %d)\n%s" % (ids if len(ids) > 1 else ids[0], seed, seed, ids[0], detail))
        if keep and len(ids) == 1:
            os.makedirs(keep, exist_ok=True)
            open(os.path.join(keep, "seed%s-%d.zepto" % (seed, ids[0])), "w").write(program(seed, ids[0], ""))
    if len(failed) > 5: print("... and %d more: %s" % (len(failed) - 5, " ".join(str(ids[0]) for ids, _ in failed[5:60])))
    if why: print("unsupported because:", ", ".join("%s (%d)" % kv for kv in why.most_common(8)))
    print("random programs %d (seed %s, %d per file): same %d, different %d, unsupported %d, refused %d, reference broken %d" % (
        n, seed, k, count["same"], count["different"], count["unsupported"], count["refused"], count["reference broken"]))
    print("RANDOM OK" if not failed and count["same"] > 0 else "RANDOM FAILED")
    sys.exit(1 if failed or count["same"] == 0 else 0)


if __name__ == "__main__":
    main()
