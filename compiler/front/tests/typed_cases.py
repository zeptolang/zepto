"""Writes the matrices of compiler/front/tests/_cases/typed-m-*.zepto, which tests/native/diff.sh builds and runs: every operator
with every pair of operand types, every form of the built-in functions and methods, and the conversions of a
value where it is passed, returned, assigned and put into a list, a map, a struct or a tuple. What the
checker refuses is left out (it asks `ZEPTO check --json` until nothing is refused), so each file is a
program without errors. Each matrix comes three times: with local variables,
with parameters and with globals as operands, so that every fact is in at least three files.
    usage: typed_cases.py ZEPTO OUT_DIR"""
import json, os, subprocess, sys, tempfile

zepto, out = sys.argv[1], sys.argv[2]

# name, type, value
VARS = [("i", "int", "2"), ("f", "float", "2.5"), ("g", "big", "big(3)"), ("b", "bool", "true"), ("s", "str", '"ab"'),
        ("o", "int?", "maybe_int(4)"), ("fo", "float?", "maybe_float(1.5)"), ("so", "str?", 'maybe_str("q")'), ("xs", "[int]", "[1, 2]"),
        ("fl", "[float]", "[1.5]"), ("st", "{int}", "{1, 2}"), ("m", "{str: int}", '{"a": 1}'), ("tu", "(int, str)", '(1, "a")'),
        ("pt", "Pt", "Pt(1)"), ("sh", "Sh", "Sh.B(2)"), ("h", "Html", 'html"<b>x</b>"')]
TYPES = "struct Pt { x: int }\nenum Sh { A, B(n: int) }\nenum Sh2 { C(n: int), D(n: int, m: str), E(f: float) }\nfn some_sh2() -> Sh2 { return Sh2.D(1, \"a\") }\nfn maybe_int(x: int) -> int? { return x }\nfn maybe_float(x: float) -> float? { return x }\nfn maybe_str(x: str) -> str? { return x }\nfn some_sh() -> Sh? { return Sh.A }\n"
LITS = ["7", "0.5", '"z"', "none"]


def ops_items(v):
    names = [v[n] for n, _, _ in VARS if n not in ("sh", "h")]
    items = []
    operands = names + LITS
    for op in ["+", "-", "*", "/", "//", "%", "**", "<<", ">>", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "in", "not in",
               "and", "or", "??"]:
        for a in operands:
            for c in operands:
                if a in LITS and c in LITS:
                    continue
                items.append(("", [f"print({a} {op} {c})"]))
    for a in operands:
        items.append(("", [f"print(-{a})", f"print(not {a})", f"print({a}!)"]))
    for n in names:  # x op= y changes a copy, so that each line stands alone
        for op in ["+=", "-=", "*=", "/=", "//=", "%=", "**=", "<<=", ">>=", "&=", "|=", "^="]:
            for c in names + ["7", "0.5"]:
                k = f"{n}{len(items)}"
                items.append(("", [f"let {k} = {n}{'.copy()' if n.lstrip('G') in ('xs', 'fl', 'st', 'm') else ''}", f"{k} {op} {c}", f"print({k})"]))
    for a in names:
        for c in names:
            items.append(("", [f"print(divmod({a}, {c}), min({a}, {c}), max({a}, {c}), pow({a}, {c}))"]))
    return items


BUILTIN = [
    "len({s})", "len({xs})", "len({m})", "len({st})", "len({tu})",
    "min({i}, {f})", "min({i}, 1)", "min({f}, {f})", "min({xs})", "min({fl})", "min({st})", "min({s})", "max({xs}, key=x => -x)",
    "max([], default={i})", "min({xs}, default=0)", "max({i}, {i}, {i})", "min([{s}, \"b\"], key=x => len(x))", "max({g}, {i})",
    "sum({xs})", "sum({fl})", "sum({st})", "sum({xs}, {f})", "sum([{g}])", "sum({xs}, 10)",
    "abs({i})", "abs({f})", "abs({g})", "round({f})", "round({f}, 1)", "round({i})", "round({i}, 2)", "round({i}, -1)", "round({g}, -2)",
    "int({s})", "int({f})", "int({s}, 16)", "int({s}, base=8)", "int({b})", "int({g})", "float({i})", "float({s})", "float({f})",
    "float({g})", "big({i})", "big({s})", "str({i})", "str({f})", "str({xs})", "str({m})", "str({tu})", "str({o})",
    "bool({i})", "bool({s})", "bool({xs})", "list({s})", "list({st})", "list({m})", "list(range({i}))", "set({xs})", "set({s})",
    "sorted({xs})", "sorted({st})", "sorted({s})", "sorted({m})", "sorted({xs}, reverse=true)", "sorted({xs}, key=x => -x)",
    "sorted({fl}, key=x => x, reverse={b})", "reversed({xs})", "reversed({s})",
    "enumerate({xs})", "enumerate({s})", "enumerate({st})", "enumerate({m})", "enumerate({xs}, 1)", "enumerate({xs}, start={i})",
    "zip({xs}, {s})", "zip({st}, {fl})", "map(x => x + 1, {xs})", "filter(x => x > 1, {st})", "any([{b}])", "all({st})",
    "any(x > 0 for x in {xs})", "divmod({i}, 3)", "divmod({g}, {i})", "pow({i}, 3)", "pow({i}, -1)", "pow({g}, 2)", "pow({i}, 3, 5)",
    "pow({g}, {i}, 7)", "ord({s})", "chr({i})", "hex({i})", "bin({i})", "oct({i})", "sqrt({i})", "sqrt({f})", "sin({i})",
    "atan2({i}, {f})", "log({f})", "log({i}, 2)", "isqrt({i})", "gcd({i}, 4)", "lcm({g}, {i})", "floor({f})", "ceil({i})",
    "parse_int({s})", "parse_float({s})", "trunc_div({i}, 2)", "trunc_mod({g}, 2)", "wrap64({i})", "bytes({xs})",
    "range({i})", "range(1, {i})", "range({i}, 0, -1)", "to_json({xs})", "to_json({m}, indent=2)", "to_json({tu}, {i})",
    "asin({f})", "acos({f})", "atan({i})", "tan({f})", "cos({i})", "exp({f})", "log2({i})", "log10({f})",
    "read_line()", "read_lines()", "read_all()", "input()", "read_file({s})", "list_dir({s})", "parse_json({s})",
    "hash_password({s})", "check_password({s}, {s})", "heappop([{i}])",
    "str({b})", "str({s})", "str({g})", "str({pt})", "str({sh})", "str({h})", "str({fo})", "str({st})", "str({fl})",
    "{s}.split(\",\", maxsplit=1)", "{s}.split(\",\", maxsplit={i})", "ord(\"{{\")", "ord(\"é\")", "ord({s})",
    "to_json({pt})", "to_json({f})", "to_json({o})", "to_json({tu})", "isqrt({g})", "max({f}, {f})", "max({s}, \"b\")",
    "min({i}, {i}, 1)", "{s}.center(5, \"-\")", "{s}.lstrip(\"a\")", "sum({fl}, {f})", "{{{i}: [{i}]}}.get({i}, [])",
    "{{{i}: [{i}]}}.copy().setdefault({i}, [])", "{{{tu}: {st}}}.copy().setdefault({tu}, set())", "to_json({sh}, indent={i})", "to_json({fo})", "{h} + {h}",
    "sha256({s})", "quote_url({s})", "csv_rows({s})", "csv_text([[{s}]])", "iso_time({i})", "random_token()", "random_token({i})",
    "random_token(length=4)", "today()", "add_days(today(), {i})", "weekday(today())", "now()", "now_ms()", "unix_time(today())",
    "days_between(today(), today())", "file_exists({s})", "is_dir({s})", "env({s})", "args()",
    "{s}.split()", "{s}.split(\",\")", "{s}.split(\",\", 1)", "{s}.strip()", "{s}.strip(\"x\")", "{s}.lstrip()", "{s}.rstrip(\"a\")",
    "{s}.splitlines()", "\",\".join({xs2})", "\",\".join({st2})", "{s}.replace(\"a\", \"b\")", "{s}.replace(\"a\", \"b\", 1)",
    "{s}.find(\"a\")", "{s}.find(\"a\", 1)", "{s}.rfind(\"a\")", "{s}.count(\"a\")", "{s}.startswith(\"a\")", "{s}.endswith(\"b\")",
    "{s}.removeprefix(\"a\")", "{s}.removesuffix(\"b\")", "{s}.upper()", "{s}.lower()", "{s}.capitalize()", "{s}.isdigit()",
    "{s}.isalpha()", "{s}.isalnum()", "{s}.isspace()", "{s}.isupper()", "{s}.islower()", "{s}.ljust(5)", "{s}.rjust(5, \"*\")",
    "{s}.center({i})", "{s}.zfill(4)", "{s}.partition(\"a\")", "{s}.bytes()",
    "{xs}.index(1)", "{xs}.count({i})", "{xs}.copy()", "{m}.get(\"a\")", "{m}.get(\"a\", 0)", "{m}.get(\"a\", none)", "{m}.keys()",
    "{m}.values()", "{m}.items()", "{m}.copy()", "{st}.union({st})", "{st}.intersection({st})", "{st}.difference({st})",
    "{st}.issubset({st})", "{st}.issuperset({st})", "{st}.copy()", "\"x\" in {m}", "{i} in {st}", "{s}[0]", "{s}[1:]",
    "{xs}[0]", "{xs}[-1]", "{xs}[::2]", "{m}[\"a\"]", "{tu}[0]", "{tu}[-1]", "{tu}.1", "{o} ?? 0", "{fo} ?? {i}",
]
CHANGING = [  # methods that change what they are called on: each on a copy of its own
    ("xs", "[int]", ["append({i})", "extend({xs})", "insert(0, {i})", "pop()", "pop(0)", "remove(1)", "sort()", "sort(key=x => -x)",
                     "sort(reverse=true)", "reverse()", "clear()"]),
    ("m", "{str: int}", ["pop(\"a\")", "pop(\"a\", 0)", "setdefault(\"b\", {i})", "update({m})", "clear()"]),
    ("st", "{int}", ["add({i})", "remove(1)", "discard(1)", "pop()", "update({xs})", "update({st})", "clear()"]),
]


def builtin_items(v):
    sub = dict(v)
    sub["xs2"] = "[" + v["s"] + "]"
    sub["st2"] = "{" + v["s"] + "}"
    items = [("", [f"print({t.format(**sub)})"]) for t in BUILTIN]
    for t in ["write_file({s}, {s})", "append_file({s}, {s})", "make_dir({s})", "remove_file({s})", "make_executable({s})",
              "heappush({xs}.copy(), {i})", "heapify({xs}.copy())", "[(x: int) => x].copy().append((y: int) => y + {i})"]:
        items.append(("", [t.format(**sub)]))
    for n, _, _ in VARS:  # the methods of lists and maps for values of each type
        x = v[n]
        k = f"e{len(items)}"
        items.append(("", [f"let {k} = [{x}]", f"{k}.append({x})", f"{k}.insert(0, {x})", f"print({k}.index({x}), {k}.count({x}))",
                           f"{k}.remove({x})", f"{k}.extend([{x}])", f"print({k}.pop(), {k}.copy())"]))
        k = f"e{len(items)}"
        items.append(("", [f"let {k} = {{\"k\": {x}}}", f"print({k}.get(\"k\", {x}), {k}.setdefault(\"j\", {x}), {k}.pop(\"k\", {x}))"]))
        k = f"e{len(items)}"
        items.append(("", [f"let {k} = {{{x}: 1}}", f"print({k}.get({x}), {k}.get({x}, 2), {x} in {k}, {k}.keys())"]))
        items.append(("", [f"let {k}s = {{{x}}}", f"{k}s.add({x})", f"print({x} in {k}s, sorted({k}s))"]))
        items.append(("", [f"print(min({x}, {x}), max([{x}, {x}]), sorted([{x}]), str({x}), {x} == {x}, [{x}] + [{x}])"]))
    # patterns
    items.append(("", [f"match {v['o']} {{", "    none => print(0)", "    w => print(w + 1)", "}"]))
    items.append(("", [f"match {v['tu']} {{", "    (1, \"a\") => print(1)", "    (w, _) => print(w)", "}"]))
    items.append(("", [f"match {v['i']} {{", "    1 | 2 => print(1)", "    _ => print(2)", "}"]))
    items.append(("", [f"match {v['sh']} {{", "    A => print(0)", "    B(w) => print(w)", "}"]))
    items.append(("", [f"match {v['sh']} {{", "    B(1 | 2) => print(1)", "    _ => print(2)", "}"]))
    # alternatives that bind the same names, also inside other patterns
    items.append(("", [f"match some_sh2() {{", "    C(n) | D(n, _) => print(n)", "    E(_) => print(0)", "}"]))
    items.append(("", [f"match (some_sh2(), {v['i']}) {{", "    (C(n), k) | (D(n, _), k) => print(n + k)", "    (E(w), k) => print(w, k)", "}"]))
    items.append(("", [f"match some_sh2() {{", "    D(n, \"a\" | \"b\") | C(n) => print(n)", "    _ => print(0)", "}"]))
    items.append(("", [f"let w{len(items)} = match ({v['i']}, {v['s']}) {{", "    (1, t) | (2, t) => t", "    (_, t) => t + \"!\"", "}", f"print(w{len(items)})"]))
    items.append(("", [f"let os{len(items)} = some_sh()", f"match os{len(items)} {{", "    none => print(0)", "    A => print(1)",
                       "    B(w) => print(w)", "}"]))
    items.append(("", [f"let w{len(items)} = match {v['s']} {{", "    \"ab\" | \"cd\" => 1", "    _ => 2", "}", f"print(w{len(items)})"]))
    items.append(("", [f"print({v['pt']}.copy().x, Pt.origin().x, {v['pt']}.moved({v['i']}).x)"]))
    for n, _, calls in CHANGING:
        for c in calls:
            k = f"c{len(items)}"
            items.append(("", [f"let {k} = {v[n]}.copy()", f"{k}.{c.format(**sub)}"]))
    items.append(("", [f"print({v['s']}, {v['i']}, sep=\", \", end=\"\\n\")", f"eprint({v['f']})", f"print(end=\"\")", f"eprint({v['s']}, end=\"\")"]))
    return items


TARGETS = ["float", "big", "float?", "big?", "int?", "str?", "[float]", "[int]", "{str: float}", "(float, big)", "[int?]"]


def conv_items(v):
    items = []
    values = [v[n] for n in ("i", "f", "g", "o", "s", "xs")] + ["1", "none", "[1, 2]", "(1, 2)"]
    for ti, t in enumerate(TARGETS):
        for vi, x in enumerate(values):
            k = f"{ti}_{vi}"
            items.append((f"fn take{k}(x: {t}) {{}}\n", [f"take{k}({x})"]))
            items.append((f"fn give{k}() -> {t} {{\n    return {x}\n}}\n", []))
            items.append(("", [f"let a{k}: {t} = {x}", f"print(a{k} == a{k})"]))
            items.append(("", [f"let l{k}: [{t}] = [{x}, {x}]"]))
            items.append(("", [f"let d{k}: {{str: {t}}} = {{\"a\": {x}}}"]))
            items.append(("", [f"let p{k}: ({t}, int) = ({x}, 1)"]))
            items.append(("", [f"let q{k}: {t} = if {v['b']} {{ {x} }} else {{ {x} }}"]))
            items.append((f"struct Hold{k} {{ x: {t} }}\n", [f"print(Hold{k}({x}).x == Hold{k}(x={x}).x)"]))
            items.append((f"fn dflt{k}(x: {t} = {x}) {{}}\n", [f"dflt{k}()"]))
            items.append((f"struct Def{k} {{ x: {t} = {x} }}\n", [f"print(Def{k}().x == Def{k}().x)"]))
    items.append(("", [f"let page = html\"<p>{{{v['s']}}}</p>\"", "let r = Response(page)", "print(r.status)"]))
    # fail(...) and exit(...) stand for a value of any type: each in a function of its own, which they end
    for ti, t in enumerate(TARGETS + ["int", "str", "bool", "Pt"]):
        for ci, ctx in enumerate([f"let x: {t} = fail(\"no\")", f"return fail(\"no\")", f"let x: [{t}] = [fail(\"no\")]",
                                  f"let x: {{str: {t}}} = {{\"a\": exit(1)}}", f"let x: ({t}, int) = (fail(\"no\"), 1)",
                                  f"let x: {t} = if {v['b']} {{ fail(\"no\") }} else {{ exit(2) }}",
                                  f"let x: {t} = match {v['i']} {{\n        1 => fail(\"one\")\n        _ => exit(3)\n    }}"]):
            k = f"{ti}_{ci}"
            ret = f" -> {t}" if ci == 1 else ""
            items.append((f"fn nv{k}(){ret} {{\n    {ctx}\n}}\n", []))
    items.append(("fn nv_cond() {\n    if fail(\"no\") { print(1) }\n}\n", []))
    items.append(("fn nv_tuple() {\n    let t = (1, fail(\"no\"))\n}\n", []))
    items.append(("fn nv_key() {\n    let m = {fail(\"no\"): 1}\n}\n", []))
    items.append(("fn nv_match() {\n    match fail(\"no\") {\n        _ => print(1)\n    }\n}\n", []))
    items.append(("fn nv_assign() -> int {\n    let x = 1\n    x = fail(\"no\")\n}\n", []))
    items.append(("fn nv_loop() -> int {\n    while true {\n        print(1)\n    }\n}\n", []))
    items.append(("fn nv_comp() {\n    print([fail(\"no\") for x in [1]])\n}\n", []))
    items.append(("", [f"print(f\"{{{v['i']}:.2f}} {{{v['g']}:e}} {{{v['i']}:>8}}\")"]))
    return items


def program(items, decls, kind):
    """The text of the program, and for each item the lines it has."""
    types = TYPES.replace("struct Pt { x: int }", "struct Pt {\n    x: int\n\n    fn origin() -> Pt { return Pt(0) }\n\n    fn moved(self, d: int) -> Pt { return Pt(self.x + d) }\n}")
    head = ["# Generated by compiler/front/tests/typed_cases.py: do not edit.", ""] + types.splitlines() + [""] + decls
    lines = list(head)
    spans = []
    top, body = [], []
    for d, b in items:
        top.append(d)
        body.append(b)
    for d in top:  # declarations first, each a span of its own
        a = len(lines) + 1
        lines += d.splitlines()
        spans.append([a, len(lines)])
    if kind == "params":
        params = ", ".join(f"{n}: {t}" for n, t, _ in VARS)
        lines.append(f"fn run({params}) {{")
    else:
        lines.append("fn run() {")
        if kind == "locals":
            for n, t, x in VARS:
                lines.append(f"    let {n}: {t} = {x}")
    for i, b in enumerate(body):
        a = len(lines) + 1
        lines += ["    " + l for l in b]
        spans[i].append(a)
        spans[i].append(len(lines))
    lines.append("}")
    lines.append("")
    args = ", ".join(x for _, _, x in VARS)
    lines.append("fn main() {")
    lines.append(f"    run({args})" if kind == "params" else "    run()")
    lines.append("}")
    return "\n".join(lines) + "\n", spans


def clean(items, decls, kind):
    """Leaves out the items the compiler refuses."""
    while True:
        text, spans = program(items, decls, kind)
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "m.zepto")
            open(p, "w").write(text)
            r = subprocess.run([zepto, "check", "--json", p], capture_output=True, text=True)
        if r.returncode == 0:
            return text
        errs = json.loads(r.stdout)
        bad = set()
        for e in errs:
            for i, sp in enumerate(spans):
                if sp[0] <= e["line"] <= sp[1] or len(sp) > 2 and sp[2] <= e["line"] <= sp[3]:
                    bad.add(i)
        if not bad:
            sys.exit(f"an error outside the items: {errs[0]}\n{text}")
        items = [it for i, it in enumerate(items) if i not in bad]


WEB = """# Generated by compiler/front/tests/typed_cases.py: do not edit.
struct Old{k} {{ title: str, count: float = 0 }}

table Note{k} {{
    title: str
    count: int(0..) = 0
    tags: [str] = []
    kind: str = ""
    unique(title, kind)
}}

table Vote{k} {{
    note_id: Note{k}.id cascade
    other_id: Note{k}.id?
    weight: int = 1
}}

route GET "/live{k}" -> Events {{
    send({k})
    send("x")
    send([1, 2])
    send("x", event="tick")
    send(Edit{k}("t"))
    sleep(0.5)
    sleep({k})
}}

let handlers{k} = {{"one": one{k}}}
let first{k} = handlers{k}["one"]()
let later{k} = len("abcde")
let written{k} = [1, 2]

fn one{k}() -> int {{ return later{k} + len(written{k}) }}

fn score{k}(req: Request, page: float, id: int, n: int?, level: int = 1) -> int {{ return int(page) + id + level + (n ?? 0) }}

fn big_page{k}(page: big, id: str) -> big {{ return page }}

fn now{k}() -> int {{ return {k} }}

struct Edit{k} {{ title: str, tags: [str] = [] }}

struct Who{k} {{ name: str }}

fn who{k}(req: Request) -> Who{k} {{ return Who{k}(req.headers.get("x-who", "nobody")) }}

fn assert(ok: bool, what: str) {{
    if not ok {{ fail(what) }}
}}

route GET "/health{k}" -> str {{
    return "ok"
}}

route GET "/score{k}/{{id}}" (page: int = 1, n: int = 2, s: int = score{k}, b: big = big_page{k}, t: int = now{k}) -> str {{
    return f"{{s}} {{b}}"
}}

migrate "all at once {k}" {{
    for n in Note{k} {{
        n.count = 0
    }}
}}

route GET "/notes{k}/{{id}}" (id: int, page: int = {k}, who: Who{k} = who{k}, req: Request) -> Html {{
    let n = Note{k}.get(id) ?? fail(404, "no note")
    for t in n.tags {{
        print(t, page, who.name, req.path)
    }}
    return html"<a href=\\"/n/{{id}}?p={{page}}\\">{{n.title}}</a><animate values=\\"/a/{{id}};/b/{{page}}\\"/>"
}}

route POST "/notes{k}" (title: str = body, file: Upload?, also: Upload) -> 201 Note{k} {{
    let n = Note{k}.add(title=title)
    n.tags.append(if file != none {{ file.filename }} else {{ also.type }})
    return n
}}

route PATCH "/notes{k}/{{id}}" (id: int, body: partial Edit{k}) -> Note{k} {{
    let n = Note{k}.get(id) ?? fail(404, "no note")
    body.apply(n)
    if body.has("title") {{ print(body.title) }}
    return n
}}

route PUT "/notes{k}/{{id}}" (id: int, body: Edit{k}) -> Note{k}? {{
    return Note{k}.find(title=body.title)
}}

migrate "count {k}" (row: Note{k}, old: Old{k}) {{
    row.count = round(old.count)
}}

every {k}0 {{
    print(len(Note{k}.all()), Note{k}.count(title="x"), len(Vote{k}.all()))
}}

fn main() {{
    assert({k} > 0, "positive")
    let r = call("GET", "/notes{k}/1", token="t", headers={{"a": "b"}})
    print(r.status, call("POST", "/notes{k}", body={{"title": "x"}}).body, call("PUT", "/notes{k}/1", body=Edit{k}("x")).status)
    let o: str? = none
    print(call("GET", "/notes{k}/2", token="t").status, call("POST", "/notes{k}", token="t", body={{"title": "y"}}).status)
    print(call("PUT", "/notes{k}/1", token="t", body=Edit{k}("y")).status, call("POST", "/notes{k}", body=[1]).status)
    print(call("PUT", "/notes{k}/1", body=Edit{k}("z"), headers={{"a": "b"}}).status, call("POST", "/notes{k}", body=o).status)
    print(call("POST", "/notes{k}", token="t", body="raw").status, call("POST", "/notes{k}", token="t", body="raw", headers={{"a": "b"}}).status)
    serve(port=8000 + {k}, data="data{k}", host="0.0.0.0")
}}
"""

for k in "123":
    text = WEB.format(k=k)
    with tempfile.TemporaryDirectory() as d:
        pth = os.path.join(d, "w.zepto")
        open(pth, "w").write(text)
        r = subprocess.run([zepto, "check", pth], capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(r.stderr)
    open(os.path.join(out, f"typed-m-web-{k}.zepto"), "w").write(text)

for kind in ["locals", "params", "globals"]:
    v = {n: n for n, _, _ in VARS}
    decls = []
    if kind == "globals":
        v = {n: "G" + n for n, _, _ in VARS}
        decls = [f"let G{n}: {t} = {x}" for n, t, x in VARS] + [""]
    for name, make in [("ops", ops_items), ("builtins", builtin_items), ("conv", conv_items)]:
        text = clean(make(v), decls, kind)
        open(os.path.join(out, f"typed-m-{name}-{kind}.zepto"), "w").write(text)
        print(f"typed-m-{name}-{kind}.zepto: {text.count(chr(10))} lines")
