"""What a Zepto program declares about its stored data, for harness_schema.c:  declarations(source, output of `zepto emit`)

The names, types, places, old names, hashes, drops and what a migrate assigns, names and changes are taken from the Go code
that the compiler writes. Defaults, rules, references, unique(a, b) and the bodies of the migrates are read from the
source, by a parser for the part of the language that the tests use; the harness runs the bodies as trees:
["st", line, expression], ["bin", "+", a, b], ["call", "len", [args], {"named": arg}], ...
"""
import json, re

TOKEN = re.compile(r'''(?P<space>[ \t]+|\#[^\n]*)|(?P<nl>\n)|(?P<num>\d+\.\d+(?:e[+-]?\d+)?|\d+(?!\.\d))|(?P<str>f?"(?:[^"\\\n]|\\.)*"|f?'(?:[^'\\\n]|\\.)*')'''
                   r'''|(?P<name>[A-Za-z_]\w*)|(?P<op>\.\.|==|!=|<=|>=|\+=|-=|\*=|/=|->|\?\?|\*\*|//|=>|[-+*/%<>=(){}\[\],:.?!|&;])''')
ESC = {"n": "\n", "t": "\t", "r": "\r", "0": "\0"}


def unescape(s):
    s = re.sub(r"\\u\{?([0-9a-fA-F]{4})\}?", lambda m: chr(int(m[1], 16)), s)
    return re.sub(r"\\(.)", lambda m: ESC.get(m[1], m[1]), s)


class Parser:
    def __init__(self, src, line=1):
        self.t, self.i = [], 0
        at, depth = 0, 0
        while at < len(src):
            m = TOKEN.match(src, at)
            if not m: raise SyntaxError(f"line {line}: {src[at:at + 20]!r}")
            kind, text = m.lastgroup, m.group(); at = m.end()
            if kind == "nl":
                line += 1; kind = "op"
            if kind != "space": self.t.append((kind, text, line - (text == "\n")))
        self.t.append(("end", "", line))

    # --- tokens ---
    def skip(self):
        while self.t[self.i][1] in ("\n", ";") and self.t[self.i][0] == "op": self.i += 1
    def at(self, *xs): return self.t[self.i][0] in ("op", "name") and self.t[self.i][1] in xs
    def eat(self, x):
        if self.at(x): self.i += 1; return True
        return False
    def need(self, x):
        if not self.eat(x): raise SyntaxError(f"line {self.t[self.i][2]}: expected {x!r}, found {self.t[self.i][1]!r}")
    def name(self):
        k, s, l = self.t[self.i]
        if k != "name": raise SyntaxError(f"line {l}: expected a name, found {s!r}")
        self.i += 1; return s
    def many(self, end, one):
        out = []; self.skip()
        while not self.eat(end): out.append(one()); self.skip(); self.eat(","); self.skip()
        return out

    # --- expressions ---
    def expr(self):
        a = self.both()
        while self.eat("or"): a = ["or", a, self.both()]
        return a
    def both(self):
        a = self.neg()
        while self.eat("and"): a = ["and", a, self.neg()]
        return a
    def neg(self): return ["not", self.neg()] if self.eat("not") else self.compare()
    def compare(self):
        a = self.sum()
        while True:
            for op in ("==", "!=", "<=", ">=", "<", ">", "in", "??"):
                if self.eat(op): a = ["bin", op, a, self.sum()]; break
            else:
                if self.at("not") and self.t[self.i + 1][1] == "in": self.i += 2; a = ["not", ["bin", "in", a, self.sum()]]; continue
                return a
    def sum(self):
        a = self.product()
        while self.at("+", "-"): op = self.t[self.i][1]; self.i += 1; a = ["bin", op, a, self.product()]
        return a
    def product(self):
        a = self.unary()
        while self.at("*", "/", "//", "%"): op = self.t[self.i][1]; self.i += 1; a = ["bin", op, a, self.unary()]
        return a
    def unary(self): return ["neg", self.unary()] if self.eat("-") else self.postfix()
    def args(self):
        pos, named = [], {}
        def one():
            if self.t[self.i][0] == "name" and self.t[self.i + 1][1] == "=": n = self.name(); self.need("="); named[n] = self.expr()
            else: pos.append(self.expr())
        self.many(")", one); return pos, named
    def postfix(self):
        a = self.atom()
        while True:
            if self.eat("."):
                n = self.name()
                if self.eat("("): pos, named = self.args(); a = ["method", a, n, pos, named]
                else: a = ["get", a, n]
            elif self.eat("["): i = self.expr(); self.need("]"); a = ["index", a, i]
            elif self.at("!"): self.i += 1; a = ["bang", a]
            elif self.at("(") and a[0] == "name": self.i += 1; pos, named = self.args(); a = ["call", a[1], pos, named]
            else: return a
    def string(self, text):
        q = text[1:] if text[0] == "f" else text
        q = q[1:-1]
        if text[0] != "f": return ["lit", unescape(q)]
        parts = []
        for m in re.finditer(r"\{\{|\}\}|\{([^{}]*)\}|((?:[^{}\\]|\\.)+)", q):
            if m[1] is not None: parts.append(Parser(m[1], self.t[self.i - 1][2]).expr())
            else: parts.append(["lit", unescape(m[2]) if m[2] else m[0][0]])
        return ["text", *parts]
    def comp(self, kind, item, end):
        vs = [self.name()]
        while self.eat(","): vs.append(self.name())
        self.need("in"); it = self.expr()
        cond = self.expr() if self.eat("if") else ["lit", True]
        self.skip(); self.need(end)
        return ["comp", kind, item, vs, it, cond]
    def atom(self):
        kind, s, line = self.t[self.i]; self.i += 1
        if kind == "num": return ["float", s] if "." in s or "e" in s else ["lit", int(s)]
        if kind == "str": return self.string(s)
        if kind == "name":
            if s in ("true", "false", "none"): return ["lit", {"true": True, "false": False, "none": None}[s]]
            if s == "if": return self.cond()
            return ["name", s]
        if s == "(":
            xs = self.many(")", self.expr)
            return xs[0] if len(xs) == 1 else ["list", *xs]
        if s == "[":
            self.skip()
            if self.eat("]"): return ["list"]
            a = self.expr(); self.skip()
            if self.eat("for"): return self.comp("[", a, "]")
            self.eat(","); return ["list", a, *self.many("]", self.expr)]
        if s == "{":
            self.skip()
            if self.eat("}"): return ["map"]
            a = self.expr(); self.skip()
            if self.eat("for"): return self.comp("S", a, "}")
            if self.eat(":"):
                first = [a, self.expr()]; self.skip(); self.eat(",")
                def pair(): k = self.expr(); self.need(":"); return [k, self.expr()]
                return ["map", first, *self.many("}", pair)]
            self.eat(","); return ["set", a, *self.many("}", self.expr)]
        raise SyntaxError(f"line {line}: unexpected {s!r}")
    def cond(self):
        c = self.expr(); a = self.block(); save = self.i; self.skip()
        if self.eat("elif"): return ["if", c, a, ["do", ["st", self.t[self.i][2], self.cond()]]]
        if self.eat("else"):
            if self.eat("if"): return ["if", c, a, ["do", ["st", self.t[self.i][2], self.cond()]]]
            return ["if", c, a, self.block()]
        self.i = save; return ["if", c, a, ["do"]]

    # --- statements ---
    def block(self): self.need("{"); return ["do", *self.many("}", self.statement)]
    def statement(self): line = self.t[self.i][2]; return ["st", line, self.inner()]
    def inner(self):
        if self.eat("let"):
            n = self.name()
            if self.eat(":"): self.type()
            self.need("="); return ["let", n, self.expr()]
        if self.eat("for"):
            vs = [self.name()]
            while self.eat(","): vs.append(self.name())
            self.need("in"); it = self.expr(); return ["for", vs, it, self.block()]
        if self.eat("while"): c = self.expr(); return ["while", c, self.block()]
        if self.eat("return"): return ["return", ["lit", None] if self.at("\n", "}") else self.expr()]
        if self.eat("try"): b = self.block(); self.need("catch"); n = self.name(); return ["try", b, n, self.block()]
        a = self.expr()
        for op in ("=", "+=", "-=", "*=", "/="):
            if self.eat(op): return ["assign", a, op[:-1], self.expr()]
        return a

    # --- declarations ---
    def type(self):
        """The text of a type and its rule: [lowest, highest] or None."""
        def rule():
            if not self.eat("("): return None
            def bound():
                sign = -1 if self.eat("-") else 1; k, s, _ = self.t[self.i]
                if k != "num": return None
                self.i += 1; return ("-" if sign < 0 else "") + s
            lo = None if self.at("..") else bound(); self.need(".."); hi = bound(); self.need(")"); return [lo, hi]
        if self.eat("["): a = "[" + self.type()[0] + "]"; self.need("]"); r = rule()
        elif self.eat("{"):
            a = "{" + self.type()[0]
            if self.eat(":"): a += ": " + self.type()[0]
            self.need("}"); a += "}"; r = rule()
        elif self.eat("("): a = "(" + ", ".join(t[0] for t in self.many(")", self.type)) + ")"; r = None
        else:
            a = self.name()
            if self.at(".") and self.t[self.i + 1][1] == "id": self.i += 2; a += ".id"
            r = rule()
        while self.eat("?"): a += "?"
        return a, r

    def fields(self):
        """name -> {type, rule, ref, cascade, default}; and the lists of unique(a, b)."""
        out, sets = {}, []
        def one():
            if self.at("fn"): self.function(); return
            n = self.name()
            if n == "unique" and self.eat("("): sets.append(self.many(")", self.name)); return
            self.need(":"); t, r = self.type(); f = out[n] = {"rule": r, "ref": None, "cascade": False, "default": None}
            if ".id" in t: f["ref"] = t.split(".id")[0]
            self.eat("unique"); f["cascade"] = self.eat("cascade")
            if self.eat("was"): self.name()
            if self.eat("="): f["default"] = self.expr()
        self.need("{"); self.many("}", one); return out, sets

    def function(self):
        self.need("fn"); n = self.name(); self.need("(")
        ps = self.many(")", lambda: (self.name(), self.eat(":") and self.type())[0])
        if self.eat("->"): self.type()
        return n, {"params": ps, "body": self.block()}


def source_parts(src):
    """Tables, structs, functions and migrates of a source; what else there is (routes, main) is passed over."""
    out = {"tables": {}, "structs": {}, "fns": {}, "migrates": {}}
    starts = [(m.start(), m[1]) for m in re.finditer(r"^(table|struct|fn|migrate|route|enum|drop|test|let|every)\b", src, re.M)]
    for k, (at, what) in enumerate(starts):
        end = starts[k + 1][0] if k + 1 < len(starts) else len(src)
        if what not in ("table", "struct", "fn", "migrate"): continue
        p = Parser(src[at:end], 1 + src.count("\n", 0, at))
        if what == "fn":
            if p.t[1][1] != "main": n, f = p.function(); out["fns"][n] = f
        elif what == "migrate":
            p.name(); name = p.string(p.t[p.i][1])[1]; p.i += 1; ps = []
            if p.eat("("): ps = p.many(")", lambda: (p.name(), p.eat(":") and p.type())[0])
            out["migrates"][name] = {"params": ps, "body": p.block()}
        else:
            p.name(); n = p.name()
            if what == "table" and p.eat("was"): p.name()
            fs, sets = p.fields(); out["tables" if what == "table" else "structs"][n] = {"fields": fs, "sets": sets}
    return out


STR = r'"((?:[^"\\]|\\.)*)"'
def strings(s): return [json.loads('"' + x + '"') for x in re.findall(STR, s)]


def go_cols(s):
    out = []
    for m in re.finditer(r'\{name: ' + STR + ', typ: ' + STR + ', at: ' + STR + r'((?:, was: ' + STR + r')?)(, def: true)?(, unique: true)?\}', s):
        name, typ, at = (json.loads(f'"{x}"') for x in m.group(1, 2, 3))
        out.append({"name": name, "type": typ, "at": at, "was": json.loads(f'"{m[5]}"') if m[5] else None, "def": bool(m[6]), "unique": bool(m[7])})
    assert len(out) == s.count("{name: "), s
    return out


def declarations(sources, go):
    parts = {"tables": {}, "structs": {}, "fns": {}, "migrates": {}}
    for src in sources:
        for k, v in source_parts(src).items(): parts[k].update(v)
    d = {"tables": [], "migrates": [], "drops": [], "types": [], "fns": parts["fns"], "structs": {}}
    for n, s in parts["structs"].items(): d["structs"][n] = s["fields"]
    for line in go.splitlines():
        if m := re.match(r'func init\(\) \{ declared\.tables = append\(declared\.tables, &schemaTable\{name: ' + STR + ', was: ' + STR + ', at: ' + STR + r', cols: \[\]schemaCol\{(.*)\}\}\) \}$', line):
            t = {"name": m[1], "was": m[2] or None, "at": json.loads(f'"{m[3]}"'), "cols": go_cols(m[4])}
            mine = parts["tables"][m[1]]
            for c in t["cols"][1:]: c.update(mine["fields"][c["name"]])
            names = [c["name"] for c in t["cols"]]
            t["sets"] = [[names.index(c) for c in u] for u in mine["sets"]]; d["tables"].append(t)
        elif m := re.match(r'func init\(\) \{ declared\.drops = append\(declared\.drops, schemaDrop\{table: ' + STR + ', col: ' + STR + ', at: ' + STR + r'\}\) \}$', line):
            d["drops"].append({"table": m[1], "col": m[2] or None, "at": m[3]})
        elif m := re.match(r'func init\(\) \{ declared\.types\[' + STR + r'\] = ' + STR + r' \}$', line):
            d["types"].append({"name": m[1], "text": json.loads(f'"{m[2]}"')})
        elif m := re.match(r'func init\(\) \{ declared\.migrates = append\(declared\.migrates, &schemaMigrate\{name: ' + STR + ', table: ' + STR + ', old: ' + STR + ', hash: ' + STR + ', at: ' + STR +
                           r', sets: \[\]string\{(.*?)\}, names: \[\]string\{(.*?)\}, changes: \[\]string\{(.*?)\}, oldCols: \[\]schemaCol\{(.*)\}, run: func', line):
            name = json.loads(f'"{m[1]}"')
            d["migrates"].append({"name": name, "table": m[2] or None, "old": m[3] or None, "hash": m[4], "at": json.loads(f'"{m[5]}"'), "sets": strings(m[6]), "names": strings(m[7]),
                                  "changes": strings(m[8]), "oldcols": go_cols(m[9]), **parts["migrates"][name]})
        else: assert "declared." not in line or not line.startswith("func init") or "declared.serves" in line, line
    assert len(d["tables"]) == len(parts["tables"]) and len(d["migrates"]) == len(parts["migrates"]), (len(d["tables"]), len(d["migrates"]))
    return d


if __name__ == "__main__":
    import subprocess, sys
    print(json.dumps(declarations([open(sys.argv[2]).read()], subprocess.run([sys.argv[1], "emit", sys.argv[2]], capture_output=True, text=True, check=True).stdout), indent=1))
