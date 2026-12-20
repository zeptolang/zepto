"""Mutations of real programs: delete, duplicate and swap tokens and lines, cut the file, swap types
and names, splice in lines of other programs. mutate(r, src, corpus) returns the bytes of a mutant."""
import re

TOKEN = re.compile(r'''
    (?P<str>(?:f|html)?(?:"""(?:\\.|[^\\])*?"""|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'))
  | (?P<com>\#[^\n]*)
  | (?P<num>\d[\d_]*(?:\.\d+)?(?:[eE][+-]?\d+)?|0x[0-9a-fA-F]+)
  | (?P<id>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<op>=>|->|\?\?|==|!=|<=|>=|//|\*\*|<<|>>|\+=|-=|\*=|/=|%=|\.\.|[-+*/%<>=!&|^~?:;,.(){}\[\]@$\\])
  | (?P<nl>\n)
  | (?P<sp>[ \t\r]+)
  | (?P<other>.)
''', re.X | re.S)

KEYWORDS = ("fn let if elif else while for in return break continue match struct enum type try catch fail "
            "and or not true false none self table route unique partial body").split()
TYPES = ["int", "str", "float", "big", "bool", "[int]", "[str]", "{str: int}", "{int}", "int?", "str?", "(int, str)",
         "fn(int) -> int", "fn() -> str", "Json", "Request", "Html", "Response", "[[int]]", "{str: [int]}", "(int,)",
         "[int?]", "Song", "T", "int??", "[]", "{}", "()"]
NUMS = ["0", "1", "-1", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "1e308", "1e309",
        "0.0", "-0.0", "1_000", "0x7fffffffffffffff", "0xffffffffffffffff", "99999999999999999999999", "1.5e-320",
        "3", "007", "1e", "0b1", "2.", ".5"]
STRS = ['""', '"x"', "'it''s'", '"\\u{1F600}"', '"\\xff"', '"\\x00"', 'f"{x}"', 'f"{"}', 'f"{{}}"', 'f"{x:>{w}}"',
        'f"{1:Z}"', '"""a\nb"""', 'html"<b>{x}</b>"', '"\\q"', '"\\u{110000}"', '"\\u{D800}"', 'f"{x!r}"',
        'f"{}"', 'f"{x:}"', 'f"{x:,.2f}"', '"{"', 'f"{"a" + "b"}"', "'\\''"]
OPS = ["=>", "->", "??", "==", "!=", "<=", ">=", "//", "**", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "..", "-", "+",
       "*", "/", "%", "<", ">", "=", "!", "&", "|", "^", "~", "?", ":", ";", ",", ".", "(", ")", "{", "}", "[", "]",
       "@", "\\"]
JUNK = [b"\xff", b"\xc3", b"\x00", b"\r", b"\t", b"\xe2\x80\xa8", b"\xef\xbb\xbf", "\u00a0".encode("utf-8", "surrogateescape"), b"\x7f", b"`", b'"',
        b"'", b'"""', b"#", b"\\"]


def tokens(src):
    return [(m.lastgroup, m.group()) for m in TOKEN.finditer(src)]


def significant(toks):
    return [i for i, (k, _) in enumerate(toks) if k not in ("sp", "nl")]


def _tok(r, toks, idents):
    c = r.random()
    if c < 0.25:
        return r.choice(KEYWORDS)
    if c < 0.45:
        return r.choice(OPS)
    if c < 0.6:
        return r.choice(TYPES)
    if c < 0.7:
        return r.choice(NUMS)
    if c < 0.8:
        return r.choice(STRS)
    if idents:
        return r.choice(idents)
    return "x"


def mutate_once(r, src, corpus):
    toks = tokens(src)
    sig = significant(toks)
    idents = sorted({t for k, t in toks if k == "id"})
    lines = src.split("\n")
    op = r.choice(["tdel", "tdel", "tdup", "tswap", "tins", "trepl", "trepl", "ldel", "ldup", "lswap", "lmove",
                   "cut", "junk", "brace", "type", "type", "rename", "splice", "num", "str"])
    if op.startswith("t") and not sig:
        op = "ldel"
    if op == "tdel":
        i = r.choice(sig)
        toks[i] = ("sp", "")
    elif op == "tdup":
        i = r.choice(sig)
        toks[i] = (toks[i][0], toks[i][1] + r.choice(["", " "]) + toks[i][1])
    elif op == "tswap":
        j = r.randrange(len(sig))
        k = min(j + 1 if r.random() < 0.7 else r.randrange(len(sig)), len(sig) - 1)
        a, b = sig[j], sig[k]
        toks[a], toks[b] = toks[b], toks[a]
    elif op == "tins":
        i = r.choice(sig)
        toks[i] = (toks[i][0], _tok(r, toks, idents) + " " + toks[i][1])
    elif op == "trepl":
        i = r.choice(sig)
        k = toks[i][0]
        new = {"id": lambda: r.choice(idents + KEYWORDS), "num": lambda: r.choice(NUMS),
               "str": lambda: r.choice(STRS), "op": lambda: r.choice(OPS)}.get(k, lambda: _tok(r, toks, idents))()
        toks[i] = (k, new)
    elif op in ("num", "str"):
        cand = [i for i in sig if toks[i][0] == op]
        if cand:
            i = r.choice(cand)
            toks[i] = (op, r.choice(NUMS if op == "num" else STRS))
    elif op == "brace":
        cand = [i for i in sig if toks[i][1] in "(){}[]"]
        if cand:
            i = r.choice(cand)
            toks[i] = ("op", r.choice(["", "", "{", "}", "(", ")", "[", "]", "{ }", "}}"]))
    elif op == "type":
        cand = [i for i in sig if toks[i][1] in ("int", "str", "float", "big", "bool") or
                (toks[i][0] == "id" and toks[i][1][:1].isupper())]
        if cand:
            i = r.choice(cand)
            toks[i] = ("id", r.choice(TYPES + [t for t in idents if t[:1].isupper()]))
    elif op == "rename":
        if len(idents) >= 2:
            a, b = r.sample(idents, 2)
            toks = [(k, b if k == "id" and t == a else t) for k, t in toks]
    else:
        if op == "ldel" and len(lines) > 1:
            del lines[r.randrange(len(lines))]
        elif op == "ldup":
            i = r.randrange(len(lines))
            lines.insert(i, lines[i])
        elif op == "lswap" and len(lines) > 1:
            i = r.randrange(len(lines) - 1)
            lines[i], lines[i + 1] = lines[i + 1], lines[i]
        elif op == "lmove" and len(lines) > 1:
            l = lines.pop(r.randrange(len(lines)))
            lines.insert(r.randrange(len(lines) + 1), l)
        elif op == "splice" and corpus:
            other = r.choice(corpus).split("\n")
            i = r.randrange(len(other))
            chunk = other[i:i + r.randint(1, 4)]
            j = r.randrange(len(lines) + 1)
            lines[j:j] = chunk
        elif op == "cut":
            b = src.encode("utf-8", "surrogateescape")
            return b[:r.randrange(len(b) + 1)]
        elif op == "junk":
            b = src.encode("utf-8", "surrogateescape")
            i = r.randrange(len(b) + 1)
            return b[:i] + r.choice(JUNK) + b[i:]
        return "\n".join(lines).encode("utf-8", "surrogateescape")
    return "".join(t for _, t in toks).encode("utf-8", "surrogateescape")


def mutate(r, src, corpus):
    """1 to 3 mutations of src (str); returns bytes."""
    out = src.encode("utf-8", "surrogateescape")
    for _ in range(r.choice([1, 1, 1, 2, 2, 3])):
        text = out.decode("utf-8", "surrogateescape")
        try:
            out = mutate_once(r, text, corpus)
        except UnicodeEncodeError:
            out = text.encode("utf-8", "surrogateescape")
        if isinstance(out, str):
            out = out.encode("utf-8", "surrogateescape")
    return out
