"""Random programs for the differential test of the native backend.

usage: rand.py ZEPTO N [--noopt] [--ref ZEPTO2] [--seed S] [--bundle K] [--jobs J] [--keep DIR] [--print I]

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
STRS = ['""', '"a"', '"abc"', '"Hello, World"', '"  x y  "', '"42"', '"-7"', '"3.5"', '"a,b,,c"', '"héllo"', '"日本"', '"UPPER lower"', '"tab\\there"',
        '"line\\nbreak"', '"it\'s"', '"q\\"q"', '"ab" ', '"aaa"', '"x"', '" "']
KEYS = ['"a"', '"b"', '"abc"', '"x"', '"key"']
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
        self.iterating = 0

    def name(self, kind="v"):
        self.n += 1
        return "%s%s%d" % (self.p, kind, self.n)

    def emit(self, s):
        self.lines.append("    " * self.depth + s)

    def vars(self, t):
        return [n for sc in self.scopes for n, vt in sc if vt == t] + [n for n, vt in self.globals if vt == t]

    def typ(self):
        return self.r.choice(["int", "int", "int", "float", "float", "bool", "str", "str", "[int]", "[int]", "[str]", "[float]", "(int, str)", "int?",
                              "Rec", "Kind", "{str: int}", "{int}", "fn(int) -> int"])

    def shown(self):  # a type whose values can be printed
        while True:
            t = self.typ()
            if not t.startswith("fn"):
                return t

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
        if t in ("int", "float", "bool", "str", "[int]") and r.random() < 0.2:
            e = self.from_objects(t, d + 1)
            if e:
                return e
        if t in ("int", "float", "bool") and r.random() < 0.3:
            return self.from_data(t, d + 1)
        return {"int": self.e_int, "float": self.e_float, "bool": self.e_bool, "str": self.e_str, "[int]": self.e_ints, "[str]": self.e_strs,
                "[float]": self.e_floats, "(int, str)": self.e_pair, "int?": self.e_opt, "Rec": self.e_rec, "Kind": self.e_kind,
                "{str: int}": self.e_map, "{int}": self.e_set, "fn(int) -> int": self.e_fn}[t](d + 1)

    def lit(self, t):
        r = self.r
        if t == "int":
            return r.choice(INTS) if r.random() < 0.5 else str(r.randint(-20, 20))
        if t == "float":
            return r.choice(FLOATS) if r.random() < 0.7 else "%s.%s" % (r.randint(0, 99), r.randint(0, 999))
        if t == "str":
            return r.choice(STRS)
        if t == "[int]":
            return "[%s]" % ", ".join(str(r.randint(-9, 99)) for _ in range(r.randint(1, 5)))
        if t == "[str]":
            return "[%s]" % ", ".join(r.choice(STRS) for _ in range(r.randint(1, 4)))
        if t == "[float]":
            return "[%s]" % ", ".join(r.choice(FLOATS) for _ in range(r.randint(1, 4)))
        if t == "(int, str)":
            return "(%d, %s)" % (r.randint(-5, 50), r.choice(STRS))
        if t == "int?":
            return r.choice(["none", str(r.randint(-5, 50)), 'parse_int("12")', 'parse_int("x")'])
        if t == "Rec":
            return "%sRec(%d, %s)" % (self.p, r.randint(-3, 30), r.choice(KEYS))
        if t == "Kind":
            return r.choice(["%sA" % self.p, "%sB(%d)" % (self.p, r.randint(-3, 30)), "%sC(%s, %s)" % (self.p, r.choice(KEYS), r.choice(FLOATS))])
        if t == "{str: int}":
            return "{%s}" % ", ".join("%s: %d" % (k, r.randint(-5, 50)) for k in r.sample(KEYS, r.randint(1, 3)))
        if t == "{int}":
            return "{%s}" % ", ".join(str(r.randint(-3, 9)) for _ in range(r.randint(1, 4)))
        if t == "fn(int) -> int":
            return "(x => x * %d + %d)" % (r.randint(-3, 3), r.randint(-9, 9))
        return r.choice(["true", "false"])

    # --- structs, enums, maps, sets, function values ---
    def from_objects(self, t, d):
        r = self.r
        R, K, M, S, F = (lambda: self.expr("Rec", d)), (lambda: self.expr("Kind", d)), (lambda: self.expr("{str: int}", d)), (lambda: self.expr("{int}", d)), (lambda: self.expr("fn(int) -> int", d))
        I, key = (lambda: self.expr("int", d)), (lambda: r.choice(KEYS + (self.vars("str") or KEYS)))
        A, B, C = self.p + "A", self.p + "B", self.p + "C"
        if t == "int":
            return r.choice([lambda: "%s.id" % R(), lambda: "%s.total(%s)" % (R(), I()), lambda: "len(%s.tags)" % R(), lambda: "%s.rank()" % K(),
                             lambda: "%s[%s]" % (M(), key()), lambda: "%s.get(%s, %s)" % (M(), key(), I()), lambda: "len(%s)" % M(), lambda: "len(%s)" % S(),
                             lambda: "%s(%s)" % (F(), I()), lambda: "(%s.get(%s) ?? %s)" % (M(), key(), I()), lambda: "sum(%s.values())" % M(),
                             lambda: "(match %s { %s => 1, %s(n) => n, %s(s, _) => len(s) })" % (K(), A, B, C),
                             lambda: "(match %s { 0 => 10, 1 | 2 => 20, n if n < 0 => (0 - n), _ => 30 })" % I(),
                             lambda: "max(%s, key=x => (x %% 5, x), default=0)" % self.expr("[int]", d), lambda: "len(%s | %s)" % (S(), S())])()
        if t == "float":
            return r.choice([lambda: "%s.score" % R(), lambda: "(match %s { %s(_, f) => f, _ => 0.5 })" % (K(), C)])()
        if t == "str":
            return r.choice([lambda: "%s.name" % R(), lambda: "str(%s)" % R(), lambda: "str(%s)" % K(), lambda: "str(%s)" % M(), lambda: "str(%s)" % S(),
                             lambda: "(match %s { %s => \"a\", %s(n) => str(n), %s(s, _) => s })" % (K(), A, B, C), lambda: "\",\".join(%s.keys())" % M()])()
        if t == "bool":
            return r.choice([lambda: "(%s in %s)" % (key(), M()), lambda: "(%s in %s)" % (r.choice(self.vars("int") or ["3"]), S()), lambda: "(%s == %s)" % (K(), K()),
                             lambda: "(%s == %s)" % (S(), S()), lambda: "(%s == %s)" % (M(), M()), lambda: "%s.issubset(%s)" % (S(), S()),
                             lambda: "(%s != %s)" % (K(), A), lambda: "(%s.name < %s)" % (R(), key())])()
        if t == "[int]":
            return r.choice([lambda: "sorted(%s.values())" % M(), lambda: "list(%s)" % S(), lambda: "%s.tags" % R(), lambda: "sorted(%s, key=x => (0 - x))" % self.expr("[int]", d),
                             lambda: "map(%s, %s)" % (F(), self.expr("[int]", d)), lambda: "filter(x => (x %% 2 == 0), %s)" % self.expr("[int]", d),
                             lambda: "sorted(%s, key=x => (x %% 3, x), reverse=true)" % self.expr("[int]", d)])()
        return None

    def e_rec(self, d):
        r = self.r
        k = r.randint(0, 3)
        if k == 0:
            return "%sRec(%s, %s)" % (self.p, self.expr("int", d), self.expr("str", d))
        if k == 1:
            return "%sRec(%s, score=%s, tags=%s)" % (self.p, self.expr("int", d), self.expr("float", d), self.expr("[int]", d))
        if k == 2:
            return "%s.copy()" % self.expr("Rec", d)
        return "%sRec(%s)" % (self.p, self.expr("int", d))

    def e_kind(self, d):
        r = self.r
        return r.choice([lambda: self.p + "A", lambda: "%sB(%s)" % (self.p, self.expr("int", d)), lambda: "%sC(%s, %s)" % (self.p, self.expr("str", d), self.expr("float", d)),
                         lambda: "(if %s { %sA } else { %sB(%s) })" % (self.expr("bool", d), self.p, self.p, self.expr("int", d))])()

    def e_map(self, d):
        r = self.r
        k = r.randint(0, 3)
        if k == 0:
            return "{%s}" % ", ".join("%s: %s" % (key, self.expr("int", d)) for key in r.sample(KEYS, r.randint(1, 3)))
        if k == 1:
            v = self.name("c")
            self.scopes.append([(v, "int")])
            e = "{str(%s): %s for %s in range(%d)}" % (v, self.expr("int", d), v, r.randint(0, 4))
            self.scopes.pop()
            return e
        if k == 2:
            return "%s.copy()" % self.expr("{str: int}", d)
        return "{x: len(x) for x in %s}" % self.expr("[str]", d)

    def e_set(self, d):
        r = self.r
        k = r.randint(0, 4)
        if k == 0:
            return "{%s}" % ", ".join(self.expr("int", d) for _ in range(r.randint(1, 3)))
        if k == 1:
            return "set(%s)" % self.expr("[int]", d)
        if k == 2:
            return "(%s %s %s)" % (self.expr("{int}", d), r.choice(["|", "&", "-", "^"]), self.expr("{int}", d))
        if k == 3:
            return "{(x %% %d) for x in %s}" % (r.randint(2, 5), self.expr("[int]", d))
        return "%s.copy()" % self.expr("{int}", d)

    def e_fn(self, d):
        r = self.r
        v = self.name("q")
        self.scopes.append([(v, "int")])
        body = self.expr("int", d + 1)
        self.scopes.pop()
        return "(%s => %s)" % (v, body)

    def object_stmt(self, nest):
        r = self.r
        k = r.randint(0, 13)
        recs, maps, sets, kinds, ints = self.vars("Rec"), self.vars("{str: int}"), self.vars("{int}"), self.vars("Kind"), self.vars("int")
        key = lambda: r.choice(KEYS + (self.vars("str") or KEYS))
        if k < 2 and recs:
            v = r.choice(recs)
            self.emit(r.choice(["%s.id = %s" % (v, self.expr("int")), "%s.id += %s" % (v, self.expr("int")), "%s.tags.append(%s)" % (v, self.expr("int")),
                                "%s.name += %s" % (v, self.expr("str") if self.loops == 0 else r.choice(STRS)), "%s.score *= %s" % (v, self.expr("float")),
                                "print(%s, %s.total(2))" % (v, v)]))
        elif k < 5 and maps:
            v = r.choice(maps)
            grow = ["%s[%s] = %s" % (v, key(), self.expr("int")), "%s.update(%s)" % (v, self.expr("{str: int}")), "print(%s.setdefault(%s, %s))" % (v, key(), self.expr("int"))]
            other = ["%s[%s] += %s" % (v, key(), self.expr("int")), "print(%s.pop(%s))" % (v, key()), "print(%s.pop(%s, %s))" % (v, key(), self.expr("int")),
                     "print(%s.keys(), %s.values(), %s.items())" % (v, v, v), "print(%s[%s])" % (v, key()), "print(%s.get(%s))" % (v, key())]
            self.emit(r.choice(other if self.iterating else grow + other))
        elif k < 7 and sets:
            v = r.choice(sets)
            grow = ["%s.add(%s)" % (v, self.expr("int")), "%s.update(%s)" % (v, self.expr("[int]")), "%s |= %s" % (v, self.expr("{int}"))]
            other = ["%s.discard(%s)" % (v, self.expr("int")), "%s.remove(%s)" % (v, self.expr("int")), "print(sorted(list(%s)), %s)" % (v, v)]
            self.emit(r.choice(other if self.iterating else grow + other))
        elif k < 10 and nest and self.loops < 2 and (maps or sets):
            x = self.name("x")
            if maps and r.random() < 0.6:
                m = r.choice(maps)
                if r.random() < 0.5:
                    y = self.name("y")
                    head, binds = "%s, %s in %s.items()" % (x, y, m), [(x, "str"), (y, "int")]
                else:
                    head, binds = "%s in %s" % (x, m), [(x, "str")]
            else:
                head, binds = "%s in %s" % (x, r.choice(sets or ["{1, 2}"])), [(x, "int")]
            self.emit("for %s {" % head)
            self.scopes.append(binds)
            self.loops += 1
            self.iterating += 1
            self.block(r.randint(1, 3))
            self.iterating -= 1
            self.loops -= 1
            self.scopes.pop()
            self.emit("}")
        elif k == 10 and kinds and nest:
            v = r.choice(kinds)
            n, t, f = self.name("n"), self.name("t"), self.name("f")
            self.emit("match %s {" % v)
            self.depth += 1
            self.emit("%sA => print(\"A\")" % self.p)
            self.emit("%sB(%s) if %s > 3 => print(\"big\", %s)" % (self.p, n, n, n))
            self.emit("%sB(%s) => print(%s + 1)" % (self.p, n, n))
            self.emit("%sC(%s, %s) => {" % (self.p, t, f))
            self.scopes.append([(t, "str"), (f, "float")])
            self.block(r.randint(1, 2))
            self.scopes.pop()
            self.emit("}")
            self.depth -= 1
            self.emit("}")
        elif k == 11 and ints:
            v, f, a = r.choice(ints), self.name("h"), self.name("a")
            if self.is_local(v):
                self.emit("let %s = (%s: int) => {" % (f, a))
                self.depth += 1
                self.emit("%s += %s" % (v, a))
                self.emit("return %s * 2" % v)
                self.depth -= 1
                self.emit("}")
                self.emit("print(%s(%s), %s(1), %s)" % (f, self.expr("int", 3), f, v))
                self.scopes[-1].append((f, "fn(int) -> int"))
        elif k == 12 and self.vars("[int]"):
            v = r.choice(self.vars("[int]"))
            self.emit(r.choice(["%s.sort(key=x => (x %% 4, x))" % v, "%s.sort(key=x => (0 - x), reverse=true)" % v, "print(min(%s, key=x => abs(x - 3), default=-1))" % v]))
        else:
            self.emit("print(%s)" % ", ".join(self.expr(r.choice(["Rec", "Kind", "{str: int}", "{int}"])) for _ in range(r.randint(1, 2))))

    def is_local(self, v):
        return any(v == n for sc in self.scopes for n, _ in sc)

    # --- strings, lists, tuples, optionals ---
    def small(self):
        return self.r.choice(["0", "1", "2", "3", "-1", "-2", "5", "10"])

    def from_data(self, t, d):
        r = self.r
        S, I, L, F = (lambda: self.expr("str", d)), (lambda: self.expr("int", d)), (lambda: self.expr("[int]", d)), (lambda: self.expr("[float]", d))
        if t == "int":
            return r.choice([lambda: "len(%s)" % S(), lambda: "len(%s)" % L(), lambda: self.item("[int]", "0"), lambda: "sum(%s)" % L(),
                             lambda: "%s(%s)" % (r.choice(["min", "max"]), L()), lambda: "%s.index(%s)" % (L(), I()), lambda: "%s.count(%s)" % (L(), I()),
                             lambda: "%s.find(%s)" % (S(), S()), lambda: "%s.count(%s)" % (S(), S()), lambda: "ord(%s[%s])" % (S(), self.small()),
                             lambda: "int(%s)" % r.choice(['"42"', '"-7"', '" 13 "', S()]), lambda: "(parse_int(%s) ?? %s)" % (S(), I()),
                             lambda: "%s[0]" % self.expr("(int, str)", d), lambda: "len(%s)" % self.expr("[str]", d), lambda: "parse_int(%s)!" % r.choice(['"5"', S()]),
                             lambda: "max(%s, default=%s)" % (L(), I()), lambda: "%s.rfind(%s)" % (S(), S())])()
        if t == "float":
            return r.choice([lambda: "sum(%s)" % F(), lambda: self.item("[float]", "0.5"), lambda: "%s(%s)" % (r.choice(["min", "max"]), F()),
                             lambda: "float(%s)" % r.choice(['"2.5"', '"1e3"', '" 7 "', S()]), lambda: "(parse_float(%s) ?? %s)" % (S(), self.expr("float", d))])()
        return r.choice([lambda: "(%s in %s)" % (r.choice(self.vars("int") or ["3"]), L()), lambda: "(%s %s %s)" % (r.choice(self.vars("str") or ['"a"']), r.choice(["in", "not in"]), S()),
                         lambda: "%s.%s(%s)" % (S(), r.choice(["startswith", "endswith"]), S()), lambda: "(%s == %s)" % (L(), L()),
                         lambda: "(%s %s %s)" % (S(), r.choice(["==", "!=", "<", "<=", ">", ">="]), S()), lambda: "%s.%s()" % (S(), r.choice(["isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower"])),
                         lambda: "(%s %s none)" % (r.choice(self.vars("int?") or ["parse_int(%s)" % S()]), r.choice(["==", "!="])), lambda: "(%s < %s)" % (L(), L()),
                         lambda: "%s([(x > %s) for x in %s])" % (r.choice(["any", "all"]), I(), L()), lambda: "(%s == %s)" % (self.expr("(int, str)", d), self.expr("(int, str)", d)),
                         lambda: "(%s == %s)" % (self.expr("[str]", d), self.expr("[str]", d)), lambda: "bool(%s)" % r.choice([S(), L()])])()

    def item(self, t, default):
        # An element of a list inside a larger expression is guarded: Go checks an index after it has made the
        # calls of the whole expression, so a bad index next to a failing call is reported second by the Go build
        # (notes/findings/big-interp-go-constant-index.md). Bad indices are tried in statements of their own.
        vs = self.vars(t)
        if not vs:
            return default
        v = self.r.choice(vs)
        return "(if len(%s) > 2 { %s[%s] } else { %s })" % (v, v, self.r.choice(["0", "1", "2", "-1", "-2"]), default)

    def spec(self, t):
        r = self.r
        if t == "int":
            return r.choice([">5", "<5", "^7", "05", "+", ",", "x", "#x", "X", "b", "#b", "o", "08.3f", "+,", "_", "3", "*>6", "=+6", "e", ".1%", "c"])
        if t == "float":
            return r.choice([".2f", ".0f", "8.3f", "e", ".3e", "%", ".1%", "g", ".4g", ">10.2f", "+.1f", ",.2f", "010.3f", "E", "G", ".3", "<9", "^9.1f", " .2f", ".10g"])
        return r.choice([">8", "<8", "^8", "*^9", ".2", "5.1", "8", "-<6"])

    def e_str(self, d):
        r = self.r
        S, I = (lambda: self.expr("str", d)), (lambda: self.expr("int", d))
        k = r.randint(0, 23)
        if k < 3:
            return "(%s + %s)" % (S(), S())
        if k == 3:
            return "(%s * %s)" % (S(), r.choice(["0", "1", "2", "3", "-1"]))
        if k == 4:
            return "%s[%s]" % (S(), self.small())
        if k < 7:
            a, b = r.choice(["", self.small()]), r.choice(["", self.small()])
            return "%s[%s:%s%s]" % (S(), a, b, r.choice(["", "", "", ":2", ":-1", ":3", ":-2"]))
        if k < 10:
            return "%s.%s()" % (S(), r.choice(["upper", "lower", "strip", "lstrip", "rstrip", "capitalize"]))
        if k == 10:
            return "%s.replace(%s, %s)" % (S(), S(), S())
        if k == 11:
            return "%s.join(%s)" % (S(), self.expr("[str]", d))
        if k < 15:
            t = r.choice(["int", "float", "bool", "[int]", "[str]", "[float]", "(int, str)", "int?", "str"])
            return "str(%s)" % self.expr(t, d)
        if k < 19:
            parts = []
            for _ in range(r.randint(1, 3)):
                t = r.choice(["int", "int", "float", "float", "str", "bool", "[int]"])
                e = self.expr(t, d + 1)
                if '"' in e or "{" in e or "}" in e or "\\" in e or "'" in e:
                    e = r.choice(self.vars(t) or [{"int": "7", "float": "2.5", "bool": "true"}.get(t, "0")]) if t != "str" and t != "[int]" else (self.vars(t) or ["1"])[0]
                    t = t if self.vars(t) or t in ("int", "float", "bool") else "int"
                sp = ":" + self.spec(t) if t in ("int", "float", "str") and r.random() < 0.7 else ""
                parts.append(r.choice(["", "a", " ", "x="]) + "{" + e + sp + "}")
            return 'f"' + r.choice(["", "<"]) + "".join(parts) + r.choice(["", ">"]) + '"'
        if k == 19:
            return "%s(%s)" % (r.choice(["chr", "hex", "bin", "oct"]), r.choice([I(), "65", "955", "128512"]))
        if k == 20:
            return "%s.%s(%s%s)" % (S(), r.choice(["ljust", "rjust", "center", "zfill"]), r.choice(["0", "3", "6", "9"]), "")
        if k == 21:
            return "%s.%s(%s)" % (S(), r.choice(["removeprefix", "removesuffix", "strip", "lstrip", "rstrip"]), S())
        if k == 22:
            return "%s[1]" % self.expr("(int, str)", d)
        return "(if %s { %s } else { %s })" % (self.expr("bool", d), S(), S())

    def e_ints(self, d):
        r = self.r
        L, I = (lambda: self.expr("[int]", d)), (lambda: self.expr("int", d))
        k = r.randint(0, 13)
        if k < 3:
            return "[%s]" % ", ".join(I() for _ in range(r.randint(1, 4)))
        if k == 3:
            v = self.name("c")
            self.scopes.append([(v, "int")])
            e = "[%s for %s in range(%d)%s]" % (I(), v, r.randint(0, 5), r.choice(["", " if %s" % self.expr("bool", d)]))
            self.scopes.pop()
            return e
        if k == 4:
            return "(%s + %s)" % (L(), L())
        if k == 5:
            return "(%s * %s)" % (L(), r.choice(["0", "1", "2", "-1"]))
        if k < 8:
            return "%s[%s:%s%s]" % (L(), r.choice(["", self.small()]), r.choice(["", self.small()]), r.choice(["", "", ":2", ":-1"]))
        if k == 8:
            return "%s(%s%s)" % ("sorted", L(), r.choice(["", ", reverse=true", ", reverse=false"]))
        if k == 9:
            return "reversed(%s)" % L()
        if k == 10:
            return "list(range(%d, %d%s))" % (r.randint(-3, 3), r.randint(-3, 9), r.choice(["", ", 2", ", -1"]))
        if k == 11:
            return r.choice(["[len(x) for x in %s]" % self.expr("[str]", d), "%s.bytes()" % self.expr("str", d), "[ord(x) for x in %s]" % self.expr("str", d)])
        if k == 12:
            return "%s.copy()" % L()
        return "(if %s { %s } else { %s })" % (self.expr("bool", d), L(), L())

    def e_strs(self, d):
        r = self.r
        S = lambda: self.expr("str", d)
        k = r.randint(0, 8)
        if k < 2:
            return "[%s]" % ", ".join(S() for _ in range(r.randint(1, 3)))
        if k == 2:
            return "%s.split(%s)" % (S(), r.choice(['" "', '","', '"a"', '"ab"', S()]))
        if k == 3:
            return "%s.split()" % S()
        if k == 4:
            return "list(%s)" % S()
        if k == 5:
            return "sorted(%s)" % self.expr("[str]", d)
        if k == 6:
            return "[str(x) for x in %s]" % self.expr("[int]", d)
        if k == 7:
            return "%s[%s:%s]" % (self.expr("[str]", d), r.choice(["", self.small()]), r.choice(["", self.small()]))
        return "(%s + %s)" % (self.expr("[str]", d), self.expr("[str]", d))

    def e_floats(self, d):
        r = self.r
        k = r.randint(0, 4)
        if k < 2:
            return "[%s]" % ", ".join(self.expr("float", d) for _ in range(r.randint(1, 3)))
        if k == 2:
            return "[float(x) * %s for x in %s]" % (self.expr("float", d), self.expr("[int]", d))
        if k == 3:
            return "sorted(%s%s)" % (self.expr("[float]", d), r.choice(["", ", reverse=true"]))
        return "(%s + %s)" % (self.expr("[float]", d), self.expr("[float]", d))

    def e_pair(self, d):
        return "(%s, %s)" % (self.expr("int", d), self.expr("str", d))

    def e_opt(self, d):
        r = self.r
        return r.choice([lambda: "parse_int(%s)" % self.expr("str", d), lambda: self.expr("int", d), lambda: "none",
                         lambda: "(if %s { %s } else { none })" % (self.expr("bool", d), self.expr("int", d))])()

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
            # The first operand is a plain name or literal: the Go build evaluates the middle operand of a chain
            # before the first (notes/findings/native-02-chain-order.md), which shows when both can fail.
            # The last operand may fail but calls nothing with arguments: Python does not evaluate it when the first
            # comparison is false, and the Go build agrees only for the parts it does not move into temporaries.
            last = "(%s %s %s)" % (self.expr(t, 9), r.choice(["//", "%", "+", "*"] if t == "int" else ["/", "+", "*"]), self.expr(t, 9))
            return "(%s %s %s %s %s)" % (self.expr(t, 9), r.choice(["<", "<=", "=="]), self.expr(t, d), r.choice(["<", "<=", ">", "!="]), last)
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
    def narrow_stmt(self):
        """An optional list, string, map or struct that is none on some runs, narrowed inside and outside a
        loop (if, and, continue, break, while, match, ??, !), in a function value called both with none and
        with a value; and guards of an index, a divisor and a variant inside loops. These are the facts on
        one path that native/opt.go must not carry to another (tests/native/opt_facts.zepto)."""
        r = self.r
        e = self.emit
        t, a, b = r.choice([("[int]", self.expr("[int]", 3), "len(o) + o[0]"), ("str", self.expr("str", 3), "len(o) + len(o.upper())"),
                            ("{str: int}", self.expr("{str: int}", 3), "len(o) + (o.get(\"a\") ?? 1)"), ("%sRec" % self.p, self.expr("Rec", 3), "len(o.tags) + o.id")])
        f, t_, n = self.name("f"), self.name(), r.choice(["0", "1", "3", "5"])
        guard = r.choice(["i > 100", "i == 1", "i < 2", "true", "false"])
        use = r.choice([
            "if o != none { t += %s }" % b,
            "if o == none { continue }\n        t += %s" % b,
            "if o == none { break }\n        t += %s" % b,
            "if %s and o != none { t += %s }" % (guard, b),
            "if o != none and %s { t += %s }" % (guard, b),
            "t += len(o ?? %s)" % {"[int]": "[1, 2]", "str": '"xy"', "{str: int}": '{"k": 1}'}.get(t, "[1]") if t != "%sRec" % self.p else "t += (o ?? %sRec(7)).id" % self.p,
            "t += match o { none => 0, v => %s }" % b.replace("o.", "v.").replace("(o", "(v").replace("len(o)", "len(v)").replace("o[", "v["),
            "if %s { t += %s }" % (guard, b.replace("o", "o!", 1) if not b.startswith("len(o)") else b.replace("len(o)", "len(o!)", 1)),
        ])
        loop = r.choice(["for", "while"])
        e("let %s = (o: %s?) => {" % (f, t))
        e("    let t = 0")
        if r.random() < 0.3:
            e("    if o != none { t += %s }" % b)
        if loop == "for":
            e("    for i in range(%s) {" % n)
            e("        " + use)
        else:
            e("    let i = 0")
            e("    while i < %s {" % n)
            e("        i += 1")
            e("        " + use)
        e("    }")
        e("    return t")
        e("}")
        e("print(%s(none), %s(%s), %s(none))" % (f, f, a, f))
        # guards of an index, a divisor and a variant inside loops
        xs, d, kd = self.expr("[int]", 3), self.expr("int", 3), self.expr("Kind", 3)
        g = self.name()
        e("let %s = %s" % (g, xs))
        e("let %s = 0" % t_)
        e("for i in range(%s) {" % r.choice(["3", "6"]))
        e("    " + r.choice(["if i < len(%s) and %s[i] != 0 { %s += 100 // %s[i] }" % (g, g, t_, g),
                             "if len(%s) > 4 { %s += %s[4] }" % (g, t_, g),
                             "if %s != 0 { %s += i // %s }" % (d, t_, d),
                             "%s += match %s { %sB(m) => (if m != 0 { 10 // m } else { 0 }), %sC(s, _) => len(s), _ => 1 }" % (t_, kd, self.p, self.p)]))
        e("}")
        e("print(%s)" % t_)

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
        k = r.randint(0, 36)
        nest = self.depth < 5
        if k > 33:
            return self.narrow_stmt()
        if k > 27:
            return self.object_stmt(nest)
        if k > 22:
            return self.data_stmt(nest)
        if k < 5:
            t = self.typ()
            e = self.expr(t)
            v = self.name()
            self.emit("let %s%s = %s" % (v, ": " + t if t in ("int?", "fn(int) -> int") else "", e))
            self.scopes[-1].append((v, t))
        elif k < 9:
            t = self.typ()
            vs = self.vars(t)
            if not vs:
                return self.emit("print(%s)" % self.expr(self.shown()))
            v = r.choice(vs)
            if t not in ("int", "float") or r.random() < 0.4:
                self.emit("%s = %s" % (v, self.expr(t)))
            elif t == "int":
                self.emit("%s %s %s" % (v, r.choice(["+=", "-=", "*=", "//=", "%=", "+=", "-="]), self.expr(t)))
            else:
                self.emit("%s %s %s" % (v, r.choice(["+=", "-=", "*=", "/=", "+=", "+="]), r.choice([self.expr(t), "%s * %s" % (self.expr(t), self.expr(t))])))
        elif k < 13:
            self.emit("print(%s)" % ", ".join(self.expr(self.shown()) for _ in range(r.randint(1, 3))))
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

    def data_stmt(self, nest):
        r = self.r
        k = r.randint(0, 13)
        ls = self.vars("[int]")
        if k < 4 and ls:
            v = r.choice(ls)
            grow = ["%s.append(%s)" % (v, self.expr("int")), "%s.insert(%s, %s)" % (v, self.small(), self.expr("int"))]
            if self.loops == 0:  # in a loop these could double the list every time round
                grow += ["%s.extend(%s)" % (v, self.expr("[int]")), "%s += %s" % (v, self.expr("[int]"))]
            other = ["print(%s.pop())" % v, "print(%s.pop(%s))" % (v, self.small()), "%s.remove(%s)" % (v, self.expr("int")), "%s.sort()" % v, "%s.sort(reverse=true)" % v,
                     "%s.reverse()" % v, "%s[%s] = %s" % (v, self.small(), self.expr("int")), "%s[%s] %s %s" % (v, self.small(), r.choice(["+=", "-=", "*="]), self.expr("int")),
                     "%s.clear()" % v, "print(%s[%s])" % (v, self.small()), "print(%s[%s])" % (v, self.expr("int", 3)),
                     # indices far from the length, constant or not, on the list and on a copy from sorted()
                     "print(%s[%s])" % (v, r.choice(["999", "-99", "7", "-8"])), "print(sorted(%s)[%s])" % (v, r.choice(["999", "-99", "4"])),
                     "%s[%s] = %s" % (v, r.choice(["999", "-99"]), self.expr("int"))]
            self.emit(r.choice(other if self.iterating else grow + other))
        elif k < 6 and self.vars("str"):
            self.emit("%s += %s" % (r.choice(self.vars("str")), self.expr("str") if self.loops == 0 else r.choice(STRS)))
        elif k == 6 and self.vars("[str]"):
            v = r.choice(self.vars("[str]"))
            self.emit(r.choice(["%s.sort()" % v, "print(%s.pop())" % v, "%s[%s] = %s" % (v, self.small(), self.expr("str"))] +
                               ([] if self.iterating else ["%s.append(%s)" % (v, self.expr("str"))])))
        elif k < 10 and nest and self.loops < 2:
            form = r.randint(0, 3)
            v = self.name("x")
            if form == 0:
                head, binds = "%s in %s" % (v, self.expr("[int]")), [(v, "int")]
            elif form == 1:
                head, binds = "%s in %s" % (v, self.expr("str")), [(v, "str")]
            elif form == 2:
                i = self.name("i")
                head, binds = "%s, %s in enumerate(%s%s)" % (i, v, self.expr("[str]"), r.choice(["", ", 1", ", start=5"])), [(i, "int"), (v, "str")]
            else:
                head, binds = "%s in %s" % (v, self.expr("[float]")), [(v, "float")]
            self.emit("for %s {" % head)
            self.scopes.append(binds)
            self.loops += 1
            self.iterating += 1
            self.block(r.randint(1, 3))
            self.iterating -= 1
            self.loops -= 1
            self.scopes.pop()
            self.emit("}")
        elif k == 10:
            a, b = self.name(), self.name()
            self.emit("let %s, %s = %s" % (a, b, self.expr("(int, str)")))
            self.scopes[-1] += [(a, "int"), (b, "str")]
        elif k == 11 and len(self.vars("int")) >= 2:
            a, b = r.sample(self.vars("int"), 2)
            self.emit("%s, %s = %s, %s" % (a, b, b, self.expr("int")))
        elif k == 12 and self.vars("int?"):
            v = r.choice(self.vars("int?"))
            self.emit("if %s != none { print(%s + 1) } else { print(\"none\") }" % (v, v))
        else:
            self.emit("print(%s)" % ", ".join(self.expr(r.choice(["str", "[int]", "[str]", "[float]", "(int, str)", "int?"])) for _ in range(r.randint(1, 2))))

    def function(self):
        r = self.r
        name = self.name("f")
        ps = [(self.name("a"), self.typ()) for _ in range(r.randint(0, 4))]
        ret = r.choice(["int", "float", "bool", "void", "str", "[int]", "int?", "Rec", "Kind", "{str: int}"])
        tn = lambda t: self.p + t if t in ("Rec", "Kind") else t
        self.emit("fn %s(%s)%s {" % (name, ", ".join("%s: %s" % (n, tn(t)) for n, t in ps), "" if ret == "void" else " -> " + tn(ret)))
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
        p = self.p
        self.emit("struct %sRec {" % p)
        self.emit("    id: int")
        self.emit("    name: str = \"n\"")
        self.emit("    score: float = 0.5")
        self.emit("    tags: [int] = []")
        self.emit("    fn total(self, k: int) -> int { return self.id * k + len(self.tags) }")
        self.emit("}")
        self.emit("enum %sKind {" % p)
        self.emit("    %sA" % p)
        self.emit("    %sB(n: int)" % p)
        self.emit("    %sC(s: str, f: float)" % p)
        self.emit("    fn rank(self) -> int {")
        self.emit("        return match self {")
        self.emit("            %sA => 0" % p)
        self.emit("            %sB(n) => n" % p)
        self.emit("            %sC(s, _) => len(s)" % p)
        self.emit("        }")
        self.emit("    }")
        self.emit("}")
        for _ in range(r.randint(0, 3)):
            t = self.typ()
            g = self.name("g")
            self.emit("let %s%s = %s" % (g, ": " + t if t in ("int?", "fn(int) -> int") else "", self.lit(t)))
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
            if not t.startswith("fn"):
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
    seed, k, jobs, keep, show, ref = "1", 50, 3, None, None, os.environ.get("ZEPTO_REF")
    i = 2
    while i < len(argv):
        if argv[i] == "--seed": seed = argv[i + 1]
        elif argv[i] == "--bundle": k = int(argv[i + 1])
        elif argv[i] == "--jobs": jobs = int(argv[i + 1])
        elif argv[i] == "--keep": keep = argv[i + 1]
        elif argv[i] == "--print": show = int(argv[i + 1])
        elif argv[i] == "--ref": ref = argv[i + 1]
        elif argv[i] == "--noopt": zdiff.NOOPT = True; i -= 1
        i += 2
    if show is not None:
        print(program(seed, show, ""), end="")
        return
    ctx = zdiff.context(zepto, 1, [], [], None, jobs, ref)
    tmp = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    count = zdiff.collections.Counter()
    why = zdiff.collections.Counter()
    failed = []

    def split(out):  # what each program of a file printed, by the "== N" lines of its main
        parts, cur = {}, None
        for line in out.split("\n"):
            if line.startswith("== "): cur = line
            parts.setdefault(cur, []).append(line)
        return parts

    def check(ids):
        path = os.path.join(tmp, "r%d.zepto" % ids[0])
        open(path, "w").write(bundle(seed, ids) if k > 1 else program(seed, ids[0], ""))
        _, kind, detail, info = zdiff.one(path, ctx)
        os.remove(path)
        if kind == "known" and len(ids) > 1:  # count the programs whose own output differs
            want, got = split(info[0][0][0]), split(info[1][0][0])
            bad = [i for i in ids if want.get("== %d" % i) != got.get("== %d" % i)]
            out = []
            for i in bad:  # which known difference: each program alone (it is rare)
                path = os.path.join(tmp, "s%d.zepto" % i)
                open(path, "w").write(program(seed, i, ""))
                _, kind1, detail1, _ = zdiff.one(path, ctx)
                os.remove(path)
                out.append(([i], kind1, detail1 if kind1 == "known" else "together with the others of its file"))
            return out + [([0] * (len(ids) - len(bad)), "same", "")]
        if kind in ("same", "known") or len(ids) == 1:
            return [(ids, kind, detail)]
        out = []  # which of them?
        for i in ids:
            path = os.path.join(tmp, "s%d.zepto" % i)
            open(path, "w").write(program(seed, i, ""))
            _, kind1, detail1, _ = zdiff.one(path, ctx)
            os.remove(path)
            out.append(([i], kind1, detail1))
        if all(x[1] in ("same", "known") for x in out):  # only together?
            knownids = {x[0][0] for x in out if x[1] == "known"}
            parts = info and info[0] and info[1] and None not in info[1] and (split(info[0][0][0]), split(info[1][0][0]))
            if parts and (info[0][0][1:] == info[1][0][1:] or knownids) and \
                    all(parts[0].get("== %d" % i) == parts[1].get("== %d" % i) for i in ids if i not in knownids):
                return out  # the file differs only in the parts of programs that differ alone in a known way
            out.append((ids, kind, "the programs differ only when run together in one file\n" + detail))
        return out

    groups = [list(range(a, min(a + k, n))) for a in range(0, n, k)]
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for done, res in enumerate(ex.map(check, groups)):
            for ids, kind, detail in res:
                count[kind] += len(ids)
                if kind == "unsupported": why[detail] += len(ids)
                if kind == "different": failed.append((ids, detail))
                if kind == "known": print("KNOWN %s: programs %s of seed %s" % (detail or "difference", ids, seed), flush=True)
            if (done + 1) % 100 == 0:
                print("... %d programs so far: same %d, different %d, known %d" % ((done + 1) * k, count["same"], count["different"], count["known"]), flush=True)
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
    if count["known"]: print("known differences (see KNOWN in diff.py): %d" % count["known"])
    print("RANDOM OK" if not failed and count["same"] > 0 else "RANDOM FAILED")
    sys.exit(1 if failed or count["same"] == 0 else 0)


if __name__ == "__main__":
    main()
