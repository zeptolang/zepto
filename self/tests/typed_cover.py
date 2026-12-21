"""How well the corpus covers the facts of `zepto emit --typed`: for each kind of fact (each conversion, each
form of a built-in by name and kinds of arguments, each kind of name, of route parameter, of pattern, each
flag of a call...), in how many programs it occurs. Programs with errors and with `import go` say nothing.
    usage: typed_cover.py ZEPTO @LIST [MIN]   prints a Markdown table; facts in fewer than MIN (3) programs
    are marked, and the exit code is 1 if there are any."""
import collections, re, subprocess, sys

zepto, lst = sys.argv[1], sys.argv[2]
least = int(sys.argv[3]) if len(sys.argv) > 3 else 3
paths = open(lst[1:]).read().split("\n") if lst.startswith("@") else [lst]
paths = [p for p in paths if p]


def kind(t):  # a type by its kind: int, float, ..., list, map, set, tuple, opt, fn, html, partial, named
    t = t.strip()
    if t.endswith("?"):
        return "opt"
    if t.startswith("fn("):
        return "fn"
    if t.startswith("["):
        return "list"
    if t.startswith("{"):
        return "map" if ": " in t else "set"
    if t.startswith("("):
        return "tuple"
    if t.startswith("partial "):
        return "partial"
    if t in ("int", "float", "big", "bool", "str", "nothing", "none", "Html"):
        return t
    return "named"


def split_args(s):  # the argument types of a form, split at the commas outside brackets
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def split_argv(s):  # the operands of a=, split at commas outside strings and brackets
    out, depth, in_str, esc, cur = [], 0, False, False, ""
    for ch in s:
        if in_str:
            cur += ch
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def facts(text):
    found = set()
    for line in text.split("\n"):
        w = line.split(" ")
        if len(w) < 2 or not re.match(r"^(.*:)?\d+:\d+$", w[0]):
            if line in ("tables", "callbacks") or line.startswith(("init ", "early ")) and line not in ("init ", "early "):
                found.add(line.split(" ")[0])
            continue
        what = w[1]
        rest = " ".join(w[2:])
        if what == "fills":  # what fills the parameters of a function that computes a route parameter
            for a in (w[3].split(",") if len(w) > 3 and w[3] else ["nothing"]):
                found.add("fills " + a.split(":")[0])
                for c in (a.split(":")[2].split("+") if a.count(":") > 1 else []):
                    found.add("fills c=" + c.split(">")[0])
            continue
        if what in ("letpat", "param", "field", "pat", "fn", "route", "migrate", "block", "assign", "assert"):
            if what == "pat":
                found.add("pat " + w[2])
                for f in ("opt", "some"):
                    if f in w[3:]:
                        found.add("pat " + f)
                if " v=" in line:
                    found.add("pat v=")
            elif what == "letpat" and line.endswith(" looks"):
                found.add("letpat looks")
            elif what == "fn":
                found.add("fn")
                for f in ("owner=", "nested", "free=", "!"):
                    if f in rest:
                        found.add("fn " + f)
            elif what == "route":
                for b in w[2].split("=", 1)[1].split(","):
                    if b:
                        found.add("route " + b)
                if "events" in w[3:]:
                    found.add("route events")
            elif what in ("migrate", "block", "assign", "assert"):
                found.add(what)
            continue
        found.add("expr " + what)
        if " c=" in line:  # the conversions are the last thing on a line; their types may have spaces
            for m in re.finditer(r"(?:c=|,)(\w+)>", line[line.index(" c="):]):
                found.add("c=" + m.group(1))
        for m in re.finditer(r" n=(\S+)", line):
            found.add("n=" + m.group(1))
        for f in (" u", " b", " fv", " partial", " d="):
            if f + " " in line + " " or f == " d=" and f in line:
                found.add(f.strip())
        if " tuple=" in line:
            found.add("tuple= " + what)
        if " free=" in line:
            found.add("lambda free=")
        m = re.search(r" x=(\S+)", line)
        if m:
            for ch in m.group(1):
                found.add("x=" + ch)
        m = re.search(r" urls=(\S*)", line)
        if m and m.group(1):
            found.add("urls" + ("L" if "L" in m.group(1) else ""))
        m = re.search(r" specs=(\S+)", line)
        if m and m.group(1).replace("-", "").replace(";", ""):
            found.add("specs")
        if what == "binary":
            found.add("binary t=" + kind(rest.split(" ")[0][2:]))
        if what == "compare":
            m = re.search(r" ts=(\S*)", line)
            for t in (m.group(1).split(";") if m else []):
                found.add("compare ts=" + (kind(t) if t != "-" else "none"))
        m = re.search(r" f=(.*?)(?: a=| x=| c=|$)", line)
        if m:
            form = m.group(1)
            fm = re.match(r"builtin ([\w.]+)\((.*)\)$", form)
            if fm:
                name, args = fm.group(1), split_args(fm.group(2))
                found.add("builtin " + name)
                if name in ("print", "eprint"):
                    found.add(f"f=builtin {name}(" + ",".join(sorted(a.split("=")[0] for a in args if "=" in a)) + ")")
                else:
                    found.add(f"f=builtin {name}(" + ",".join(a.split("=")[0] + "=" + kind(a.split("=")[1]) if "=" in a else kind(a) for a in args) + ")")
            else:
                found.add("f=" + form.split(" ")[0] + (" " + form.split(".")[-1] if form.startswith(("table", "partial")) else ""))
        m = re.search(r" a=(.*?)(?: x=| c=|$)", line)
        if m:
            for a in split_argv(m.group(1)):
                if not re.match(r"^(?:[^\"=]*:)?\d+:\d+(?::|$)", a):
                    found.add("a= " + ("text" if a.startswith('"') else "list" if a.startswith("[") else "pow" if a.startswith("(") else a if a in ("true", "false", "{}", "-") else "number"))
    return found


# what must be there at all: every conversion, kind of name, of route parameter, of pattern, flag, built-in
src = open("self/check.zepto").read()
names = re.search(r'let builtin_names = """(.*?)"""', src, re.S).group(1).split()
calls = open("self/calls.zepto").read()
methods = re.findall(r'(KStr|KList|KMap|KSet): "([^"]*)"', calls[calls.index("let method_names"):calls.index("let str_methods")])
expected = ["c=" + c for c in "float big bigfloat opt list text never".split()] + ["early"] + \
    ["fills " + k for k in "req param path default".split()] + ["fills c=" + k for k in "float big opt".split()] + \
    ["n=" + n for n in "local param self global fn const variant table builtin type".split()] + \
    ["route " + b for b in "path query body field call req upload events".split()] + ["x=" + x for x in "ICreilsn"] + \
    ["pat " + q for q in "wild bind lit variant tuple none or".split()] + ["builtin " + n for n in names if not n.startswith("__")] + \
    ["builtin " + {"KStr": "str", "KList": "list", "KMap": "map", "KSet": "set"}[k] + "." + n.strip() for k, ms in methods for n in ms.split(",")]
count = collections.Counter({k: 0 for k in expected})
programs = 0
for p in paths:
    r = subprocess.run([zepto, "emit", "--typed", p], capture_output=True, text=True)
    if r.stdout.startswith(("errors", "not compared")):
        continue
    programs += 1
    count.update(facts(r.stdout))
few = sorted(k for k, n in count.items() if n < least)
print(f"{programs} programs without errors, {len(count)} kinds of facts, {len(few)} in fewer than {least} programs\n")
print("| fact | programs |\n|---|---|")
for k, n in sorted(count.items()):
    print(f"| `{k}` | {n}{' **few**' if n < least else ''} |")
sys.exit(1 if few else 0)
