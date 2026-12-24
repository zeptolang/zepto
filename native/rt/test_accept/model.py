"""Random transactions for acc.c, and what they must do by SPEC.md: a model that copies everything before a transaction.
  model.py gen SEED N OUT [plain|notry|crash|go|mem]     writes a script (mem: without what only the data file refuses)
  model.py check SCRIPT OUTPUT                    compares what `sim script` (or the Go service) printed with the model"""
import copy, json, math, random, re, sys

REFS = {"Person": {"team": ("Team", True), "boss": ("Person", False)}, "Pair": {"a": ("Team", False), "b": ("Person", True)}, "Team": {}, "Wide": {}}
COLS = {"Team": ["name", "note"], "Person": ["email", "team", "boss", "nick", "age", "score", "level", "tags", "by", "addr", "shape", "js", "pos"], "Pair": ["a", "b"],
        "Wide": ["f", "g", "b", "lb", "si", "of", "tt", "mi", "oo", "os", "ls", "mj"]}
OPT = {"note", "boss", "nick", "b?", "of", "tt", "os"}
UNIQUE = {"Team": [["name"]], "Person": [["email"], ["team", "nick"], ["level", "age", "pos"]], "Pair": [["a", "b"]], "Wide": [["f"]]}
BAD = "\ue000"  # a byte that is not UTF-8


class Fail(Exception):
    def __init__(self, msg, status=500): super().__init__(msg); self.msg, self.status = msg, status


def same(a, b):  # == of the language
    if isinstance(a, list) and isinstance(b, list): return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b if not (isinstance(a, float) and isinstance(b, float) and (math.isnan(a) or math.isnan(b))) else False


def value(t, c, v):  # as the column holds it
    if c in ("f", "of", "score") and v is not None: return float(v)
    if t == "Wide" and c == "tt" and v is not None: return [float(v[0]), v[1]]
    if c in ("si", "os") and v is not None: return list(dict.fromkeys(v))
    if c == "mi": return {str(int(k)): x for k, x in v.items()}
    if c == "addr": return {"city": v["city"], "zips": list(v.get("zips", [])), "floor": v.get("floor", 0)}
    if c == "shape" : return shape(v)
    return copy.deepcopy(v)


def shape(v):
    if isinstance(v, dict) and "Circle" in v: return {"Circle": {"r": float(v["Circle"]["r"])}}
    if isinstance(v, dict) and "Tree" in v: return {"Tree": {"kids": [shape(k) for k in v["Tree"]["kids"]]}}
    return copy.deepcopy(v)


def unwritable(v):
    if isinstance(v, float) and (math.isnan(v) or math.isinf(v)): return Fail("JSON has no " + ("nan" if math.isnan(v) else "inf" if v > 0 else "-inf"))
    if isinstance(v, str) and BAD in v: return Fail("a table keeps only text, and this str is not UTF-8: save bytes with `write_file`", 400)
    if isinstance(v, dict):
        for k, x in v.items():
            if (e := unwritable(k) or unwritable(x)): return e
    if isinstance(v, list):
        for x in v:
            if (e := unwritable(x)): return e


class Model:
    def __init__(self): self.rows, self.last, self.open, self.good, self.held = {t: {} for t in COLS}, {t: 0 for t in COLS}, {}, {}, {}

    def wrong(self, t, r):
        for c, (to, _) in REFS[t].items():
            if r[c] is not None and r[c] not in self.rows[to]: raise Fail(f"{c}: there is no {to} {r[c]}", 409)
        if t == "Person" and not 0 <= r["age"] <= 150: raise Fail("age must be from 0 to 150", 409)
        if t == "Person" and not 0 <= r["addr"]["floor"] <= 50: raise Fail("addr.floor must be from 0 to 50", 409)
        for cs in UNIQUE[t]:
            for o in self.rows[t].values():
                if o["id"] != r["id"] and all(same(o[c], r[c]) for c in cs):
                    raise Fail(f"this {cs[0]} is already taken" if len(cs) == 1 else f"this {' and '.join(cs)} are already taken together", 409)

    def put(self, t, r, new, replaced=()):  # stores a changed row or nothing; a list or struct that is changed stays the same one
        self.wrong(t, new)
        for c in new:
            if c in replaced or type(new[c]) not in (list, dict) or type(r[c]) != type(new[c]): r[c] = new[c]
            elif c in ("tags",): r[c][:] = new[c]
            elif c in ("by", "addr"): self.same_object(r[c], new[c])

    def same_object(self, old, new):
        for k in [k for k in old if k not in new]: del old[k]
        for k, v in new.items():
            if isinstance(v, list) and isinstance(old.get(k), list): old[k][:] = v
            else: old[k] = v

    def row(self, o):
        r = self.rows[o["t"]].get(o["id"])
        if r is None: raise Fail("the value is none")
        return r

    def change(self, t, r, body, ends=False):  # table_before, body, table_after. ends: the body changes the row itself, put() was not asked
        key = (t, r["id"]); inside = self.open.get(key, 0)
        if inside: self.wrong(t, r)  # what the outer change has done so far
        self.good[key], self.held[key], self.open[key] = copy.deepcopy(r), dict(r), inside + 1  # held: the objects that the row had then
        there = lambda: self.rows[t].get(r["id"]) is r
        def check():
            try: self.wrong(t, r)
            except Fail:  # the program's own lists and structs again, not copies of them
                for c, v in self.good[key].items():
                    v, r[c] = copy.deepcopy(v), self.held[key][c]
                    if canon(r[c]) == canon(v): pass
                    elif c == "tags": r[c][:] = v
                    elif c in ("by", "addr"): r[c].clear(), r[c].update(v)
                    else: r[c] = v
                raise
        try: out = body()
        except Fail:
            if not inside and there():  # the outermost change has failed on its way: the row keeps what it may keep
                try: check()
                except Fail: pass
            raise
        finally: self.open[key] -= 1
        if there():
            if ends: check()
            self.good[key], self.held[key] = copy.deepcopy(r), dict(r)
        return out

    def touch(self, t, i):
        if (t, i) not in self.touched: self.touched.append((t, i))

    def delete(self, t, r):
        gone, seen = [(t, r["id"])], {(t, r["id"])}
        order = [("Person", "team"), ("Person", "boss"), ("Pair", "a"), ("Pair", "b")]
        for x in gone:
            for ft, c in order:
                to, cascade = REFS[ft][c]
                if to == x[0] and cascade:
                    for i in sorted(self.rows[ft]):
                        if self.rows[ft][i][c] == x[1] and (ft, i) not in seen: seen.add((ft, i)), gone.append((ft, i))
        for x in gone:
            for ft, c in order:
                to, cascade = REFS[ft][c]
                if to == x[0] and not cascade:
                    for i in sorted(self.rows[ft]):
                        if self.rows[ft][i][c] == x[1] and (ft, i) not in seen: raise Fail(f"{x[0]} {x[1]} cannot be deleted: {ft} {i} refers to it", 409)
        for x in reversed(gone): self.touch(*x); del self.rows[x[0]][x[1]]

    def nest(self, r, o):
        f, x = o["f"], o["x"]
        if f == "tags": r["tags"].append(x)
        elif f == "tag0":
            if not r["tags"]: raise Fail("index out of range [0] with length 0")
            r["tags"][0] = x
        elif f == "by": r["by"].setdefault(x, []).append(1)
        elif f == "city": r["addr"]["city"] = x
        elif f == "zips": r["addr"]["zips"].append(x)
        elif f == "floor": r["addr"]["floor"] = x

    def op(self, o):
        k, t = o["k"], o.get("t")
        if k == "fail": raise Fail("undone", 418)
        if k == "boom": raise Fail("boom")
        if k == "add":
            r = {"id": self.last[t] + 1} | {c: value(t, c, o["v"].get(c)) for c in COLS[t]}
            self.wrong(t, r)
            self.rows[t][r["id"]] = r; self.last[t] += 1; self.touch(t, r["id"])
            return str(r["id"])
        if k in ("all", "find", "count"):
            hits = [i for i in sorted(self.rows[t]) if all(same(self.rows[t][i][c], value(t, c, v)) for c, v in o["v"].items())]
            return " ".join(map(str, hits)) if k == "all" else str(len(hits)) if k == "count" else str(hits[0]) if hits else "none"
        r = self.row(o)
        if k == "share":
            q = self.rows["Person"].get(o["id2"])
            if q is None: raise Fail("the value is none")
            for z in (r, q): self.touch(t, z["id"]); self.change(t, z, lambda: z.update(tags=[o["x"]]), True)
            self.change(t, r, lambda: r["by"].update({o["x"]: [7]}), True)
            return "ok"
        if k == "del": self.delete(t, r); return "ok"
        if k == "stale": self.delete(t, r); raise Fail(f"this row of {t} was deleted")
        self.touch(t, r["id"])
        def half(): self.nest(r, o); raise Fail("half")
        if k == "half": return self.change(t, r, half)
        def inside():
            me, out = r["addr"], []
            me["city"] = o["x"]
            if "floor" in o: me["floor"] = o["floor"]
            for i in o["in"]:
                if i.get("try"):
                    try: out.append(self.op(i))
                    except Fail as e: out.append("caught " + e.msg)
                else: out.append(self.op(i))
            if "age" in o: r["age"] = o["age"]
            else: me["zips"].append(77); me["floor"] += 1
            return f"ok ({' & '.join(out)})"
        if k == "inside": return self.change(t, r, inside, True)
        def one():
            new = copy.deepcopy(r)
            if k == "set": new[o["c"]] = value(t, o["c"], o["v"])
            elif k == "multi":
                for c, v in o["v"].items(): new[c] = value(t, c, v)
            elif k == "nest": self.nest(new, o)
            self.put(t, r, new, (o["c"],) if k == "set" else o["v"] if k == "multi" else ())
            return "ok"
        return self.change(t, r, one)

    def run(self, ops):
        before, self.touched, out = (copy.deepcopy(self.rows), dict(self.last)), [], []
        self.open, self.good = {}, {}
        try:
            for o in ops:
                if o.get("try"):
                    try: out.append(self.op(o))
                    except Fail as e: out.append("caught " + e.msg)
                else: out.append(self.op(o))
            for t, i in self.touched:
                if i in self.rows[t] and (e := unwritable(self.rows[t][i])): raise e
            return 200, " | ".join(out)
        except Fail as e:
            self.rows, self.last = before
            return e.status, e.msg

    def dump(self): return [[self.last[t]] + [self.rows[t][i] for i in sorted(self.rows[t])] for t in COLS]


def canon(v): return json.dumps(v, ensure_ascii=True)  # -0.0, 1 and 1.0 stay different; the order of maps counts


TEXTS = ["", "a", "b", "ann", "Ünï", "\u2028\u2029", "\x00\x01\x1f", "\"\\/", "\U0001F600", "\ufffd", "<&>\x7f", "e\u0301", "a\nb", "x" * 300]
FLOATS = [0.0, -0.0, 1.0, 1.5, 5e-324, 2.2250738585072009e-308, 1.7976931348623157e308, -1e21, 1e20, 123456789012345680.0, 1e-7, 0.1, 9007199254740993.0]
INTS = [0, 1, -1, 2**63 - 1, -2**63, 2**53 + 1, 7]


class Gen:
    def __init__(self, seed, mode): self.r, self.m, self.mode = random.Random(seed), Model(), mode

    def text(self): return self.r.choice(TEXTS) + self.r.choice(["", "", str(self.r.randint(0, 9))])
    def few(self): return self.r.choice(["a", "b", "c", "\u00e9", ""])
    def id(self, t): l = list(self.m.rows[t]); return self.r.choice(l) if l and self.r.random() < .95 else self.r.randint(0, 30)
    def flt(self): return self.r.choice(FLOATS) if self.r.random() < .5 else self.r.uniform(-1, 1) * 10 ** self.r.randint(-300, 300)
    def js(self, d=3):
        r = self.r; k = r.randint(0, 7 if d else 5)
        return [None, True, r.choice(INTS), self.flt(), self.text(), False][k] if k < 6 else [self.js(d - 1) for _ in range(r.randint(0, 3))] if k == 6 else {self.text(): self.js(d - 1) for _ in range(r.randint(0, 3))}
    def shape(self, d=2):
        r = self.r; k = r.randint(0, 3 if d else 2)
        return ["Dot", {"Circle": {"r": self.flt()}}, {"Many": [[r.choice(INTS) for _ in range(r.randint(0, 3))]]}][k] if k < 3 else {"Tree": {"kids": [self.shape(d - 1) for _ in range(r.randint(0, 3))]}}

    def val(self, t, c):
        r = self.r
        o = lambda f: None if r.random() < .3 else f()
        if t == "Wide" and c == "b": return r.random() < .5
        x = {"name": lambda: r.choice(["red", "blue", "green", "pink", self.text(), self.text()]), "note": lambda: o(self.few), "email": lambda: self.few() + str(r.randint(0, 40)),
             "team": lambda: self.id("Team"), "boss": lambda: o(lambda: self.id("Person")), "nick": lambda: o(self.few), "age": lambda: r.choice([1, 2, 3, 150, 0, r.randint(0, 150), 151 if r.random() < .2 else 5, -1 if r.random() < .2 else 6]),
             "score": self.flt, "level": lambda: r.choice(["Low", "Mid", "High"]), "tags": lambda: [self.text() for _ in range(r.randint(0, 3))],
             "by": lambda: {self.text(): [r.choice(INTS) for _ in range(r.randint(0, 2))] for _ in range(r.randint(0, 3))},
             "addr": lambda: {"city": self.text()} | ({"zips": [r.randint(0, 9)]} if r.random() < .5 else {}) | ({"floor": r.randint(0, 50)} if r.random() < .5 else {}),
             "shape": self.shape, "js": self.js, "pos": lambda: [r.randint(0, 3), self.few()], "a": lambda: self.id("Team"), "b": lambda: o(lambda: self.id("Person")),
             "f": lambda: r.choice([self.flt(), self.flt(), 0.0, -0.0, 1]), "g": lambda: r.choice([0, -1, 10**40, -10**r.randint(1, 200), 2**63, -2**63]), "lb": lambda: [r.random() < .5 for _ in range(r.randint(0, 5))],
             "si": lambda: [r.randint(-3, 3) for _ in range(r.randint(0, 5))], "of": lambda: o(self.flt), "tt": lambda: o(lambda: [self.flt(), r.random() < .5]),
             "mi": lambda: {str(r.choice(INTS)): self.text() for _ in range(r.randint(0, 3))}, "oo": lambda: [o(lambda: r.choice(INTS)) for _ in range(r.randint(0, 3))],
             "os": lambda: o(lambda: [self.text() for _ in range(r.randint(0, 3))]), "ls": lambda: [[self.text() for _ in range(r.randint(0, 2))] for _ in range(r.randint(0, 2))],
             "mj": lambda: {self.text(): self.js(1) for _ in range(r.randint(0, 2))}}[c]()
        if self.mode not in ('go', 'mem') and r.random() < .004: x = {"score": "nan", "f": "inf", "of": "-inf", "name": BAD, "nick": "x" + BAD}.get(c, x)
        return x

    def op(self, inside=None):  # inside: the id of the Person whose change goes on
        r = self.r; n = sum(map(len, self.m.rows.values()))
        if inside and r.random() < .25:  # the same part is changed through the row, refused and caught, and the method goes on
            o = {"t": "Person", "id": inside, "try": True, "tr": True}
            return o | r.choice([{"k": "nest", "f": "floor", "x": 54}, {"k": "inside", "x": self.text(), "age": 151, "in": []}, {"k": "inside", "x": self.text(), "floor": 60, "in": []}])
        t = r.choice(["Team", "Person", "Person", "Pair", "Pair", "Wide"])
        k = r.choices(["add", "set", "multi", "nest", "half", "share", "del", "stale", "all", "find", "count", "boom", "inside"],
                      [10 if n < 60 else 3, 10, 4, 5, 1.5, 1, 4 if n > 10 else 1, .3, 1, 1, 1, .3, 0 if self.mode == "go" else 3])[0]
        if self.mode == "go" and k in ("multi", "half", "stale", "all", "find", "count"): k = "set"
        o = {"k": k, "t": t}
        if k == "add": o["v"] = {c: self.val(t, c) for c in COLS[t]}
        elif k == "boom": o = {"k": k}
        elif k in ("all", "find", "count"):
            cs = [c for c in COLS[t] if c not in ("tags", "by", "addr", "shape", "js", "g", "lb", "si", "mi", "oo", "os", "ls", "mj")]
            row = r.choice(list(self.m.rows[t].values())) if self.m.rows[t] and r.random() < .7 else None
            o["v"] = {c: copy.deepcopy(row[c]) if row else self.val(t, c) for c in r.sample(cs, r.randint(1, min(3, len(cs))))}
            if any(unwritable(v) for v in o["v"].values()): o["v"] = {}
        else:
            if k in ("nest", "half", "share", "inside"): o["t"] = t = "Person"
            if inside and r.random() < .7: o["t"] = t = "Person"
            o["id"] = inside if inside and t == "Person" and r.random() < .8 else self.id(t)
            if k == "set": o["c"] = r.choice(COLS[t]); o["v"] = self.val(t, o["c"])
            if k == "multi": o["v"] = {c: self.val(t, c) for c in r.sample(COLS[t], r.randint(1, min(4, len(COLS[t]))))}
            if k in ("nest", "half"): o["f"] = r.choice(["tags", "tag0", "by", "city", "zips"] + ["floor"] * (self.mode != "go")); o["x"] = r.randint(0, 60) if o["f"] in ("zips", "floor") else self.text()
            if k == "share": o["id2"] = self.id(t); o["x"] = self.text()
            if k == "inside" and r.random() < .2: o["age"] = r.choice([3, 151, 151])
            elif k == "inside" and r.random() < .3: o["floor"] = r.choice([0, 20, 49, 50, 51, 60])
            if k == "inside": o["x"] = self.text(); o["in"] = [self.op(o["id"]) for _ in range(r.randint(0, 3))]
            if inside and t == "Person" and o["id"] == inside and k in ("set", "multi") and r.random() < .3:  # one that is refused, alone or with a new addr
                o |= {"k": "multi", "v": {"age": 151} | ({"addr": self.val(t, "addr")} if r.random() < .5 else {}) | ({"tags": []} if r.random() < .3 else {}), "try": True, "tr": True}; o.pop("c", 0)
        if self.mode in ("plain", "go", "mem") and r.random() < .35: o["try"] = o["tr"] = True
        return o

    def tx(self):
        while True:
            ops, trial = [], copy.deepcopy(self.m)  # operations see the ids that those before them made
            keep = self.m; self.m = trial; trial.touched = []
            for _ in range(self.r.choice([1, 1, 2, 3, 5, 9])):
                o = self.op(); ops.append(o)
                try: trial.op(o)
                except Fail:
                    if not o.get("try"): break
            self.m = keep
            if self.mode == "crash" and self.r.random() < .9 and (copy.deepcopy(self.m).run(ops)[0] != 200 or not trial.touched): continue
            if self.mode != "crash" and self.r.random() < .12: ops.append({"k": "fail"})
            return ops


def lines(path): return [l for l in open(path, encoding="utf-8", errors="surrogateescape").read().split("\n") if l]


def main():
    if sys.argv[1] == "gen":
        g = Gen(int(sys.argv[2]), sys.argv[5] if len(sys.argv) > 5 else "plain")
        with open(sys.argv[4], "wb") as f:
            for _ in range(int(sys.argv[3])):
                ops = g.tx(); g.m.run(ops)
                f.write(json.dumps(ops, ensure_ascii=g.r.random() < .5).replace("\\ue000", BAD).encode().replace(BAD.encode(), b"\xff") + b"\n")
        return
    m, out, bad, st = Model(), lines(sys.argv[3]), 0, {}
    at = 0; anyone = "anyone" in sys.argv[4:] # without an index the first row found that keeps another one from going may be a different one
    same = lambda s: re.sub(r"\w+ \d+ cannot be deleted: \w+ \d+ refers to it", "NO DELETE", s) if anyone else s
    for n, l in enumerate(lines(sys.argv[2])):
        status, text = m.run(json.loads(l.replace("\udcff", BAD)))
        st[status] = st.get(status, 0) + 1
        got, dump = (out[at], out[at + 1]) if at + 1 < len(out) else ("", "null"); at += 2
        while at < len(out) and out[at].startswith("FOUND"): print(f"line {n + 1}:", out[at][:400]); bad += 1; at += 1
        want = f"{status} {text}"
        if same(got) != same(want): print(f"line {n + 1}: answer\n  got  {got[:300]}\n  want {want[:300]}\n  {l[:600]}"); bad += 1
        if canon(json.loads(dump)) != canon(m.dump()):
            a, b = canon(json.loads(dump)), canon(m.dump()); i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), 0)
            print(f"line {n + 1}: rows\n  got  ...{a[max(0, i - 80):i + 120]}\n  want ...{b[max(0, i - 80):i + 120]}\n  {l[:600]}"); bad += 1
        if bad > 5: break
    print(f"{n + 1} transactions {dict(sorted(st.items()))}: " + ("MODEL OK" if not bad else f"MODEL: {bad} DIFFERENCES")); sys.exit(bad != 0)


if __name__ == "__main__": main()
