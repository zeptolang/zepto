#!/usr/bin/env python3
"""The names that may mean something inside Zepto, collected from the sources: names.py [hot|cold]   prints them.
hot   the built-in functions and types, every name in the hidden Zepto code that the compiler adds to a program (requests, dates,
      fetch, cookies, uploads, Json), the words that decide whether it is added, the words of the parser that are no keywords,
      the methods of the built-in types, and the texts in the checker and the generator that look like a name
cold  functions, types and variables of the runtime, its texts that look like a name, the words of the back ends and of LLVM"""
import glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
KEYWORDS = set("fn struct enum let if elif else while for in match return break continue try catch and or not true false none self".split())
NAME = r"[A-Za-z_][A-Za-z0-9_]*"


def read(p): return open(p, encoding="utf-8").read()


def texts(src):  # the string literals of a Zepto file, without comments
    src = re.sub(r'(?m)^\s*#.*$', '', src)
    return re.findall(r'"""(.*?)"""', src, re.S) + re.findall(r'"((?:[^"\\\n]|\\.)*)"', re.sub(r'""".*?"""', '', src, flags=re.S))


def hot():
    out = {}
    def add(why, names):
        for n in names:
            if re.fullmatch(NAME, n) and n not in KEYWORDS: out.setdefault(n, why)
    check, prog = read(ROOT + "/compiler/front/check.zepto"), read(ROOT + "/compiler/front/program.zepto")
    add("built-in", re.search(r'let builtin_names = """(.*?)"""', check, re.S)[1].split())
    for t in ("type_names", "type_hints"): add("type", re.findall(r'"(%s)"' % NAME, re.search(r"let %s = \{(.*?)\n?\}" % t, check, re.S)[1]))
    hidden = re.findall(r'let \w+_prelude = """(.*?)"""', prog, re.S) + re.findall(r'let json_enum = "(.*)"', prog)
    assert len(hidden) >= 6, "the hidden code has moved: look in compiler/front/program.zepto"
    for h in hidden: add("hidden code", re.findall(NAME, re.sub(r'(?<!f)"[^"]*"', '', h)))
    for u in re.findall(r'uses\(prog, \[(.*?)\]', prog): add("adds hidden code", re.findall(r'"(%s)"' % NAME, u))
    for f in sorted(glob.glob(ROOT + "/compiler/front/*.zepto") + glob.glob(ROOT + "/compiler/ir/*.zepto")):
        if os.path.basename(f) in ("html_entities.zepto", "dump.zepto", "regex.zepto"): continue
        for t in texts(read(f)):
            add("text in " + os.path.relpath(f, ROOT), [t] + (t.split() if re.fullmatch(r"[A-Za-z0-9_ \n]+", t) and len(t.split()) > 4 and "." not in t and t.lower() == t and len(max(t.split(), key=len)) < 25 and "_" in t else []))
            if "{" in t: add("put together in " + os.path.relpath(f, ROOT), [re.sub(r"\{[^{}]*\}", n, t) for n in "012"])  # f"arg{i}"
            m = re.match(r"(%s)[ .({]" % NAME, t)
            if m and len(t) < 14: add("start of a text in " + os.path.relpath(f, ROOT), [m[1]])
    return out


def cold():
    out, warm = {}, hot()
    def add(why, names):
        for n in names:
            if re.fullmatch(NAME, n) and n not in KEYWORDS and n not in warm and len(n) < 32: out.setdefault(n, why)
    for f in sorted(glob.glob(ROOT + "/native/rt/*.[ch]")):
        s = re.sub(r"/\*.*?\*/|//[^\n]*", "", read(f), flags=re.S); w = "runtime " + os.path.basename(f)
        add(w, re.findall(r"(?m)^(?!#)[A-Za-z_][\w \*]*?\b(%s)\(" % NAME, s))
        add(w, re.findall(r"(?m)^(?:static |extern |const )*(?:struct |union |enum )?%s[ \*]+(%s)\s*(?:=|;|\[)" % (NAME, NAME), s))
        add(w, re.findall(r"\b(?:struct|union|enum) (%s)" % NAME, s) + re.findall(r"\}\s*(%s);" % NAME, s))
        add("text in " + w, re.findall(r'"(%s)"' % NAME, s))
    for d in ("llvm", "native", "x86"):
        for f in sorted(glob.glob(f"{ROOT}/compiler/{d}/*.zepto")):
            for t in texts(read(f)): add("text in " + os.path.relpath(f, ROOT), [t] + (t.split() if d == "llvm" and len(t) < 60 else []))
    add("C", "main _main start _start _end memcpy memset memmove memcmp strlen malloc free write open errno environ stdin stdout printf abort exit _exit __stack_chk_fail i1 i8 i64 ptr void define declare label entry".split())
    return out


def hidden_plain():  # what a name in a program may mean without being declared there
    check, prog = read(ROOT + "/compiler/front/check.zepto"), read(ROOT + "/compiler/front/program.zepto")
    hidden = "\n".join(re.findall(r'let \w+_prelude = """(.*?)"""', prog, re.S) + re.findall(r'let json_enum = "(.*)"', prog))
    out = re.search(r'let builtin_names = """(.*?)"""', check, re.S)[1].split() + re.findall(r'"(%s)"' % NAME, re.search(r"let type_names = \{(.*?)\}", check, re.S)[1])
    return out + re.findall(r"(?m)^(?:struct|fn|enum) (%s)" % NAME, hidden) + "JNull JBool JInt JFloat JStr JList JMap Events pi inf min_int".split()


def first():  # the names with the most meaning: those above, the words that bring hidden code into a program, and names with a number
    prog = read(ROOT + "/compiler/front/program.zepto")
    words = [w for l in re.findall(r"uses\(prog, \[([^\]]*)\]", prog) for w in re.findall(r'"(%s)"' % NAME, l)]
    numbered = [n for n, why in hot().items() if why.startswith("put together") and n.endswith("0") and len(n) > 2]
    return sorted(set(hidden_plain() + words + numbered + "__fetch __fake_fetch __cookie __set_cookie Html body main_ route table test self_ none_ true_".split()))


if __name__ == "__main__":
    want = sys.argv[1] if len(sys.argv) > 1 else "hot"
    d = hot() if want == "hot" else cold()
    for n, w in d.items(): print(n, "\t", w)
    print(len(d), want, file=sys.stderr)
