"""Broken and extreme JSON, values at the edges of field rules, and query parameters: 400 (or 413),
never 500, and values inside the rules are accepted exactly.

    python3 tests/web/hunt_json.py path/to/zepto [--quick]

SPEC: "Whole numbers in requests are limited to 2^53. A missing, mistyped or forbidden value is
answered with 400, a body over 1 MB with 413"; the field rules str(1..200), int(0..100),
str(date), str(datetime), str("a" | "b"), [T](1..50); "All errors have the body {"error": message}".
"""
import json
from urllib.parse import quote
from hunt_lib import Checks, args, build, start

zepto, opt = args()
c = Checks("hunt_json")
s = start(build(zepto, "hunt.zepto"))
L = dict(small=0, big=1, ratio=0.5, day="2024-02-29", at="2026-05-01T12:30:00Z", word="a", name="ab", many=[1])


def post(path, data, want, what):
    a = s.post(path, data=data, headers={"Content-Type": "application/json"}, timeout=30)
    ok = a.status in want if isinstance(want, set) else a.status == want
    c(ok, f"{what}: {want}", f"{a.status} {a.text[:200]}")
    if a.status >= 400:
        try: c(isinstance(a.json().get("error"), str), f"{what}: the body is {{\"error\": ...}}", a.text[:200])
        except Exception: c(False, f"{what}: the body is JSON", a.text[:200])
    return a


def lim(want, what, raw=None, **kw):
    a = post("/limits", raw if raw is not None else json.dumps({**L, **kw}), want, what)
    if want == 200 and a.status == 200 and raw is None:
        back = a.json()
        for k, v in kw.items():
            if isinstance(v, (int, float)) and not isinstance(v, bool) and v == v:
                c(back[k] == v, f"{what}: the value comes back the same", (back[k], v))
            elif k in ("name", "day", "at", "word"):
                c(back[k] == v, f"{what}: the text comes back the same", (back[k], v))


lim(200, "all inside the rules")
for v, want in [(-5, 200), (5, 200), (6, 400), (-6, 400), (5.0, 200), (5.5, 400), ("5", 400), (True, 400), (None, 400), ([], 400)]:
    lim(want, f"int(-5..5) = {v!r}", small=v)
for v, want in [(2**53 - 1, 200), (-(2**53 - 1), 200), (2**53, 400), (-(2**53), 400), (2**53 + 1, 400), (2**63, 400), (2**64, 400), (10**400, 400)]:
    lim(want, f"int = {v}", big=v)
for text, want in [("9007199254740991.0", 200), ("1e15", 200), ("1e300", 400), ("-0", 200), ("01", 400), ("1.", 400), (".5", 400),
                   ("NaN", 400), ("Infinity", 400), ("-Infinity", 400), ("0x10", 400), ("1_000", 400), ("+1", 400), ("1e", 400), ("--1", 400)]:
    lim(want, f"int written {text}", raw=json.dumps(L).replace('"big": 1', '"big": ' + text))
for v, want in [(1.0, 200), (0.0, 200), (-0.0, 200), (0, 200), (1, 200), (1.0000001, 400), (-1e-300, 400), (2, 400)]:
    lim(want, f"float(0.0..1.0) = {v!r}", ratio=v)
for text, want in [("1e-400", 200), ("1e400", 400), ("-1e400", 400), ("0." + "1" * 1000, 200)]:
    lim(want, f"float written {text[:20]}", raw=json.dumps(L).replace('"ratio": 0.5', '"ratio": ' + text))
for v, want in [("2026-02-29", 400), ("2026-02-30", 400), ("2026-04-31", 400), ("0000-01-01", 400), ("0001-01-01", 200), ("9999-12-31", 200),
                ("10000-01-01", 400), ("2026-1-1", 400), (" 2026-01-01", 400), ("2026-01-01 ", 400), ("2026-01-01T00:00", 400), ("", 400), ("2026-13-01", 400)]:
    lim(want, f"str(date) = {v!r}", day=v)
for v, want in [("2026-05-01T24:00", 400), ("2026-05-01T23:59", 200), ("2026-05-01T23:59:59", 200), ("2026-05-01T12:30Z", 200), ("2026-05-01T12:30:00Z", 200),
                ("2026-05-01 12:30", 400), ("2026-05-01T12:30:00+01:00", 400), ("2026-05-01T12:30:00.5Z", 400), ("2026-05-01T12:60", 400), ("2026-05-01", 400)]:
    lim(want, f"str(datetime) = {v!r}", at=v)
for v, want in [("a", 200), ("b", 200), ("A", 400), ("a\u0000", 400), ("a ", 400), ("", 400), ("ab", 400)]:
    lim(want, f"str(\"a\" | \"b\") = {v!r}", word=v)
for v, want in [("日本", 200), ("e\u0301", 200), ("\U0001F600\U0001F600", 200), ("abcd", 200), ("abcde", 400), ("a", 400), ("\u0000\u0000", 200), ("ab\ufeff", 200)]:
    lim(want, f"str(2..4) = {v!r} (characters, not bytes)", name=v)
for v, want in [([], 400), ([1, 2, 3], 200), ([1, 2, 3, 4], 400), (None, 400), ([1.5], 400), ([2**53], 400), ([[1]], 400)]:
    lim(want, f"[int](1..3) = {v!r}", many=v)
for v, want in [(None, 200), (2**53, 400), (3, 200), ("3", 400)]:
    lim(want, f"int? = {v!r}", maybe=v)
lim(200, "a missing optional field", raw=json.dumps({k: v for k, v in L.items()}))
lim(400, "a missing field", raw=json.dumps({k: v for k, v in L.items() if k != "day"}))
lim(200, "an unknown field is ignored", raw=json.dumps({**L, "zzz": [1, {"a": None}]}))
lim(200, "duplicate key, the last counts", raw='{"small": 9, ' + json.dumps(L)[1:])
lim(400, "duplicate key, the last is checked", raw=json.dumps(L)[:-1] + ', "small": 9}')

for text, want in [("[]", 400), ("null", 400), ("", 400), (" ", 400), ("{}x", 400), ('{"a":1}{"b":2}', 400), ("{", 400), ('{"small"}', 400),
                   ('{"small":}', 400), ("{,}", 400), ('{"a":1,}', 400), ("[1,]", 400), ("'x'", 400), ('{a: 1}', 400), ("tru", 400), ("nul", 400),
                   ("truex", 400), ("/* */{}", 400), ("\ufeff" + json.dumps(L), {200, 400})]:
    post("/limits", text, want, f"body {text[:20]!r}")
for raw_str, want in [('"a\\ud800"', 400), ('"\\udc00\\ud800"', 400), ('"\\ud83d\\ude00b"', 200), ('"a\\u0000"', 200), ('"\\ud800\\u0041"', 400),
                      ('"a\\x41"', 400), ('"a\\u12"', 400), ('"a\\u+123"', 400), ('"a\\u-123"', 400), ('"a\\U00000041"', 400), ('"a\\"', 400)]:
    post("/limits", json.dumps(L).replace('"ab"', raw_str), want, f"string {raw_str}")
for raw_bytes, want in [(b'"a\x00"', 400), (b'"a\x1f"', 400), (b'"a\xff"', 400), (b'"\xc0\xaf"', 400), (b'"\xed\xa0\x80"', 400), (b'"a\x7f"', 200)]:
    post("/limits", json.dumps(L).encode().replace(b'"ab"', raw_bytes), want, f"bytes {raw_bytes!r}")

# deep, wide and long values (POST /json reads any JSON into the Json enum)
for text, want, what in [("[" * 10000 + "]" * 10000, {200, 400}, "10,000 nested lists"),
                         ('{"a":' * 9999 + "1" + "}" * 9999, {200, 400}, "9,999 nested objects"),
                         ("[" * 10001 + "]" * 10001, 400, "10,001 nested lists"),
                         ("[" * 500000, 400, "500,000 open brackets"),
                         ("[{" * 100000, 400, "100,000 open brackets and braces"),
                         ("1" * 1000, 400, "an int of 1,000 digits"),
                         ("-" + "1" * 1000, 400, "a negative int of 1,000 digits"),
                         ("1e99999", 400, "1e99999"),
                         ("[" + "1," * 300000 + "1]", 200, "a list of 300,001 numbers"),
                         ("{" + ",".join(f'"k{i}":1' for i in range(80000)) + "}", 200, "an object with 80,000 keys"),
                         ('{"' + "k" * 900000 + '": 1}', 200, "a key of 900 KB"),
                         ('{"a":1,"a":2}', 200, "duplicate keys")]:
    post("/json", text, want, what)
c(s.post("/json", data='{"a":1,"a":2}').json() == {"a": 2}, "duplicate keys: the last counts, as in Python")

# the limit of the body
body = json.dumps(L)
post("/limits", body + " " * (1000000 - len(body)), 200, "a body of exactly 1,000,000 bytes")
post("/limits", body + " " * (1000001 - len(body)), 413, "a body of 1,000,001 bytes")
post("/text", "é" * 500000, 200, "1,000,000 bytes of two-byte characters")
post("/text", "a" * 999999 + "é", 413, "a character across the limit")
a = s.post("/text", data=b"\xff\xfe\x00 not text")
c(a.status in (200, 400), "a body that is not UTF-8, read as text: 200 or 400", a.status)

# query and path parameters
for q, want in [("n=1", 200), ("n=10", 200), ("n=0", 400), ("n=11", 400), ("n=-1", 400), ("n=1.0", 400), ("n=", 400), ("n=%201", 400), ("n=1%20", 400),
                ("n=" + "9" * 30, 400), ("f=1e308", 200), ("f=1e309", {200, 400}), ("f=nan", {200, 400}), ("f=inf", {200, 400}), ("f=0x10", 400), ("f=1_0", 400),
                ("f=%201", 400), ("b=true", 200), ("b=True", 400), ("b=1", 400), ("b=", 400), ("s=12345", 200), ("s=123456", 400),
                ("s=" + quote("日本語五文"), 200), ("s=" + quote("日本語五文字"), 400), ("pick=x", 200), ("pick=z", 400), ("pick=", 400),
                ("day=2024-02-29", 200), ("day=2023-02-29", 400), ("day=", 400), ("s=%00", 200), ("s=%ff", 400), ("s=%zz", 400),
                ("s=" + "a" * 100000, 400), ("unknown=1", 200), ("n=1&n=2", {200, 400}), ("n=1;n=2", 400)]:
    a = s.get(f"/query?{q}")
    ok = a.status in want if isinstance(want, set) else a.status == want
    c(ok, f"GET /query?{q[:30]}: {want}", f"{a.status} {a.text[:150]}")
c(s.get("/query?s=" + quote("<&>")).json()["s"] == "<&>", "a query value comes back exactly")
c(s.get("/by-sku/" + quote("a/b", safe="")).status == 404, "an encoded slash in a path part does not match two parts")
c(s.alive(), "the service lives at the end", s.output())
s.close()
c.done()
