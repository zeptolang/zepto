#!/usr/bin/env python3
"""parse_json and to_json against Python's json and between the builds. usage: json_check.py SEED CASES"""
import json, math, random, sys
from drive import outputs, compare
sys.setrecursionlimit(30000)
r = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
INTS = ["0", "-0", "1", "-1", "7", "9007199254740991", "9007199254740993", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "18446744073709551616",
        "922337203685477580", "9223372036854775800", "92233720368547758070", "999999999999999999", "1000000000000000000", "00", "01", "-", "+1", "1.", ".5", "0x10", "--1", "1_000"]
FLTS = ["0.0", "-0.0", "0.1", "1e5", "1E5", "1e+5", "1e-5", "1.5e308", "1.7976931348623157e308", "1.7976931348623159e308", "1e309", "-1e309", "4.9e-324", "2.4703282292062327e-324", "2.4703282292062328e-324", "1e-400", "2.2250738585072011e-308", "9007199254740993.0", "9007199254740992.5",
        "0.000001", "123456789012345678901234567890.0", "0.1234567890123456789012345", "1e22", "1e23", "8.5e22", "5e-5", "0.00001", "0e0", "0e999", "1e00005", "1.e5", "1e", "1e+", "1.5.2", "1e5e5", "100000000000000000.0", "999999999999999.9", "99999999999999.99", "1e16", "1e15", "123456.789e3", "0.30000000000000004"]


def num(fl=None):
    k = r.random()
    if fl is None: fl = r.random() < .5
    if not fl:
        if k < .4: return str(r.randint(-20, 200))
        if k < .6: return r.choice(INTS)
        return str(r.randint(-2 ** r.randint(1, 66), 2 ** r.randint(1, 66)))
    if k < .3: return r.choice(FLTS)
    if k < .6: return repr(math.ldexp(r.random() - .5, r.randint(-1080, 1024)))
    if k < .8: return f"{r.randint(-99, 99)}.{r.randint(0, 10 ** r.randint(1, 25))}"
    return f"{r.choice(['', '-'])}{r.randint(0, 10 ** r.randint(0, 22))}.{r.randint(0, 10 ** r.randint(1, 22)):0{r.randint(1, 24)}d}{r.choice(['', 'e', 'E'])}".rstrip("eE") + r.choice(["", f"e{r.randint(-330, 310)}", f"E+{r.randint(0, 40)}"])


CH = ["a", "b", " ", "/", "\u00e9", "\u65e5", "\U0001f600", "\x7f", "\u2028", "<", "&", "0", "\ufffd", "\u0100"]  # to_json writes U+2028 as an escape, as Go does
ESC = ["\\n", "\\t", "\\\\", '\\"', "\\/", "\\b", "\\f", "\\r", "\\u0041", "\\u00e9", "\\u0000", "\\ud83d\\ude00", "\\uD83D\\uDE00", "\\uffff", "\\u2028", "\\u001f"]
BADESC = ["\\ud800", "\\udc00", "\\ud83dx", "\\ud83d\\u0041", "\\ude00\\ud83d", "\\x41", "\\u12", "\\u12g4", "\\", "\\U0041", "\t", "\n", "\x02", "\\ufffd", "\\uD800\\uD800"]


def string(bad=.02):
    s = "".join(r.choice(ESC) if r.random() < .2 else r.choice(BADESC) if r.random() < bad else r.choice(CH) if r.random() < .4 else r.choice("abcdefghij") for _ in range(r.choice([0, 1, 2, 3, 5, 7, 8, 9, 15, 16, 17, 40, 130])))
    return '"' + s + '"'


def ws(): return r.choice(["", "", "", " ", "  ", "\n", "\t", " \r\n ", "\n        "])
def arr(f, a=0, b=6): return "[" + ws() + ("," + ws()).join(f() + ws() for _ in range(r.randint(a, b))) + "]"


def obj(items):
    items = list(items)
    if r.random() < .3: r.shuffle(items)
    if r.random() < .15 and items: items.append(r.choice(items))
    if r.random() < .15: items.insert(r.randint(0, len(items)), (string(), lambda: anyv(2)))
    if r.random() < .1 and items: items.pop(r.randrange(len(items)))
    return "{" + ws() + ("," + ws()).join((k if k[0] == '"' else keyt(k)) + ws() + ":" + ws() + f() + ws() for k, f in items) + "}"


def keyt(k):
    if r.random() < .06: i = r.randrange(len(k)); k = k[:i] + "\\u%04x" % ord(k[i]) + k[i + 1:]
    if r.random() < .02: k = k + "x"
    return f'"{k}"'


def anyv(d):
    k = r.random()
    if d <= 0 or k < .5: return r.choice([num, num, string, lambda: "true", lambda: "false", lambda: "null"])()
    if k < .75: return arr(lambda: anyv(d - 1))
    return "{" + ws() + ",".join(string() + ws() + ":" + ws() + anyv(d - 1) + ws() for _ in range(r.randint(0, 5))) + "}"


def oddly(f): return lambda: f() if r.random() > .01 else anyv(1)
B = oddly(lambda: r.choice(["true", "false"]))
I, F, S = oddly(lambda: num(False)), oddly(num), oddly(string)
okint = oddly(lambda: str(r.randint(-5, 105)))
def pt(): return obj([("x", okint), ("y", okint)])
def inn(): return obj([("id", I), ("name", S), ("price", F), ("on", B)])


def dfl():
    fs = [("a", I), ("b", S), ("c", lambda: arr(okint)), ("d", msi), ("e", F), ("f", lambda: r.choice(["null", okint()])), ("g", B)]
    return obj(x for x in fs if r.random() < .6)


def msi(): return "{" + ws() + ",".join(string() + ":" + ws() + okint() for _ in range(r.randint(0, 12))) + ws() + "}"
def mis(): return "{" + ",".join('"' + r.choice([str(r.randint(-9, 9)), str(r.randint(-10 ** 19, 10 ** 19)), "+5", "007", " 1", "1.0", "", "-0", "\\u0031"] if r.random() < .2 else [str(r.randint(-99, 99))]) + '":' + string() for _ in range(r.randint(0, 9))) + "}"
def shape(): return r.choice([lambda: '"Dot"', lambda: '{"Dot": null}', lambda: obj([("Circle", lambda: obj([("r", F)]))]), lambda: '{"Pair":[' + I() + "," + S() + "]}", lambda: '{"Box": ' + obj([("p", pt), ("tags", lambda: arr(S))]) + "}", lambda: r.choice(['"Nope"', '"Pair"', '{"Dot":[1]}', '{"Circle":[1.5]}', '{"Pair":{"0":1}}', "{}", '{"Dot":1,"Dot":2}'])])()
def nest(): return obj([("id", I), ("in_", lambda: r.choice(["null", inn()])), ("defs", lambda: arr(dfl, 0, 3)), ("m", lambda: "{" + ",".join(string() + ":" + arr(inn, 0, 2) for _ in range(r.randint(0, 3))) + "}"), ("t", lambda: "[" + I() + "," + S() + "," + B() + "]"), ("s", shape), ("big_", lambda: num(False))])
def ruled(): return obj(x for x in [("n", okint), ("s", lambda: r.choice(['"abc"', '""', '"\u00e9\u00e9\u00e9\u00e9\u00e9"', '"abcdef"'])), ("r", lambda: r.choice(["0.5", "1", "1.0000001", "-0.0", "0"])), ("k", lambda: r.choice(['"a"', '"b"', '"c"'])), ("l", lambda: arr(okint, 0, 4))] if r.random() < .8)


KINDS = {"json": lambda: anyv(r.randint(0, 5)), "int": lambda: num(False), "float": num, "str": lambda: string(.05), "bool": B, "big": lambda: num(False), "ints": lambda: arr(I, 0, 12), "floats": lambda: arr(F, 0, 9), "strs": lambda: arr(S, 0, 9),
         "optints": lambda: arr(lambda: r.choice(["null", okint()]), 0, 9), "msi": msi, "mis": mis, "tup": lambda: "[" + I() + "," + F() + "," + S() + "]", "in": inn, "ins": lambda: arr(inn, 0, 7), "def": dfl, "defs": lambda: arr(dfl), "nest": nest, "shape": shape, "shapes": lambda: arr(shape), "ruled": ruled}


def mutate(s):
    for _ in range(r.randint(1, 2)):
        i = r.randint(0, len(s))
        s = r.choice([lambda: s[:i] + s[i + 1:], lambda: s[:i] + r.choice(list('{}[]:,"\\0-.eE+tfn \n') + ["\u00a0", "\x00", "//", "NaN", "Infinity", "'"]) + s[i:], lambda: s[:i], lambda: s + r.choice([" ", "x", "}", "]", "1", "\n\n", "\x00"]), lambda: s[:i] + s[i:i + 5] + s[i:]])()
    return s


cases = []
for d in (1, 5, 510, 511, 512, 513, 514, 600, 9998, 9999, 10000, 10001, 10002):
    for a, b in (("[", "]"), ('{"a":', "}")):
        cases += [("json", a * d + ("1" if a != "[" else "") + b * d), ("json", a * d), ("def", '{"zz":' + a * d + ("1" if a != "[" else "") + b * d + "}"), ("nest", '{"id":1,"zz":' + a * d + ("0" if a != "[" else "") + b * d + ',"defs":[],"m":{},"t":[1,"",true]}')]
for k in INTS + FLTS:
    for t in ("json", "int", "float", "big"): cases += [(t, k), (t, " " + k + " "), (t, "-" + k)]
    cases += [("ints", f"[{k}]"), ("floats", f"[{k},{k}]"), ("defs", f'[{{"a":{k}}}]'), ("defs", f'[{{"e":{k}}}]'), ("defs", f'[{{"zz":{k}}}]')]
while len(cases) < N:
    k = r.choice(list(KINDS))
    s = KINDS[k]()
    if r.random() < .15: s = mutate(s)
    cases.append((k, s))
cases = [(k, s) for k, s in cases if "\x01" not in s]
data = "\x01".join(k + "\t" + s for k, s in cases).encode("utf-8", "surrogatepass") + b"\x01"
outs = outputs("json_drv", data)
inp = [f"{k}\t{s}" for k, s in cases] + [""]
recs, bad = compare("json", outs, b"\x01", inp)

# Python as the judge, for the kinds whose meaning it shares.
def every(ps):  # nor does it take half a surrogate or a float too large in a value that a later duplicate replaces
    if len(dict(ps)) != len(ps) and not all(clean(v) for _, v in ps): raise ValueError('duplicate')
    return dict(ps)
def pairs(ps):  # Zepto checks the type of every value, also of one that a later duplicate replaces
    if len(dict(ps)) != len(ps) and any(type(v) is not int for _, v in ps): raise ValueError('duplicate')
    return dict(ps)
def const(s): raise ValueError(s)
def clean(v):  # what Zepto refuses and Python takes: lone surrogates, floats too large, ints outside of 64 bits
    if isinstance(v, str): return not any(0xD800 <= ord(c) < 0xE000 for c in v)
    if isinstance(v, bool): return True
    if isinstance(v, int): return -2 ** 63 <= v < 2 ** 63
    if isinstance(v, float): return math.isfinite(v)
    if isinstance(v, list): return all(map(clean, v))
    if isinstance(v, dict): return all(map(clean, v)) and all(map(clean, v.values()))
    return True
pybad = judged = 0
TYPE = {"json": lambda v: True, "int": lambda v: type(v) is int, "str": lambda v: type(v) is str, "bool": lambda v: type(v) is bool, "ints": lambda v: type(v) is list and all(type(x) is int for x in v), "strs": lambda v: type(v) is list and all(type(x) is str for x in v),
        "msi": lambda v: type(v) is dict and all(type(x) is int for x in v.values()), "float": lambda v: type(v) in (int, float), "floats": lambda v: type(v) is list and all(type(x) in (int, float) for x in v), "optints": lambda v: type(v) is list and all(x is None or type(x) is int for x in v)}
for (k, s), out in zip(cases, recs):
    if k not in TYPE: continue
    judged += 1
    try:
        if s.count("[") + s.count("{") > 9000: continue
        fl = k in ("float", "floats")
        v = json.loads(s, parse_constant=const, parse_int=float if fl else None, object_pairs_hook=pairs if k == "msi" else every)  # -0 as a float is -0.0
        if k in ("float", "floats") and TYPE[k](v): v = float(v) if k == "float" else [float(x) for x in v]
        ok = clean(v) and TYPE[k](v)
        want = "ok " + json.dumps(v, ensure_ascii=False).replace("\u2028", "\\u2028") + (f" {len(v.encode())}" if k == "str" else "") if ok else "ERR"
    except (ValueError, OverflowError): want = "ERR"
    out = out.decode("utf-8", "replace")
    if want == "ERR" and out.startswith("ERR") or out == want: continue
    pybad += 1
    if pybad <= 15: print(f"PYTHON {k} {s[:200]!r}\n    zepto  {out[:200]!r}\n    python {want[:200]!r}")
print(f"{len(cases)} cases, {len(outs)} builds, {sum(x.startswith(b'ok') for x in recs)} accepted; {bad} differ between builds; Python judged {judged}: {pybad} differ")
print("JSON OK" if not bad and not pybad else "JSON DIFFERENCES")
