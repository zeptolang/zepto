"""Turns off, one by one, each rule that came with Zepto 0.2.1 and 0.2.2 in a copy of self/, and finds a program of the
corpus on which that copy differs from the compiler in Go (tokens, ast, fmt, check or typed). A rule that no
program catches is printed as `NOT CAUGHT`; the exit code is then 1.
    usage: rules_off.py ZEPTO LIST      LIST: the programs to try, one path a line, the likely ones first (none
    that imports Go packages: self does not check them, so they always differ)
Prints a Markdown table: rule, the program that catches it, and the stage."""
import os, shutil, subprocess, sys, tempfile

zepto, lst = sys.argv[1], sys.argv[2]
paths = [p for p in open(lst).read().split("\n") if p]

# rule, file of self/, text, what it becomes
RULES = [
    # parser and formatter
    ("a route without `()`", "parser.zepto", 'if self.at("->") or self.at("{") {', 'if false {'),
    ("`zepto fmt` writes the `()` of such a route", "format.zepto", 'if i in self.lay.no_params { b.append(" ()") }', ''),
    ("`migrate \"name\" { ... }` without parameters", "parser.zepto", 'if self.at("{") {  # one time, with all tables', 'if false {'),
    ("the message `expected ( or {` after the name of a migrate", "parser.zepto", 'expected `(` or `{{` after the name', 'expected `(` after the name'),
    ("`unique(a, b)` in a table", "parser.zepto", '''            if t.text == "unique" and self.at("(") {
                d.uniques.append(self.unique_decl(t))
                return
            }''', ''),
    ("`unique(a, b)` in a struct is read", "parser.zepto", '''            if t.text == "unique" and self.at("(") {
                d.uniques.append(self.unique_decl(t))
            } else {''', '''            if false {
            } else {'''),
    # fail and exit as values; the ends of blocks
    ("fail(...) converts to any type (`never`)", "check.zepto", '''        if from.k == KNever {  # fail(...) stands for a value of any type
            self.note_conv(e, "never", to)
            return "never"
        }''', '''        if from.k == KNever { return "" }'''),
    ("a condition that is fail(...)", "check.zepto", '''        if t.k == KNever {
            self.conv(e, t, ty_bool, "")
            return
        }''', ''),
    ("no value in a list: `this expression has no value`", "check.zepto", '''            if xt.k == KVoid { return self.err(x.pos(), "", "this expression has no value") }''', ''),
    ("a list of fail(...) only gets a type from where it goes", "check.zepto", '''        if prune(res).k == KNever { res = new_var() }''', ''),
    ("fail(...) in a tuple", "expr.zepto", '''                    if t.k == KNever {
                        t = new_var()
                        c.conv(x, ty_never, t, "this value")
                    }''', ''),
    ("fail(...) in a comprehension", "expr.zepto", '''        if t.k == KNever {
            let v = new_var()
            c.conv(x, t, v, "this value")
            return v
        }''', ''),
    ("match on fail(...)", "expr.zepto", '''    if t.k == KNever {
        t = new_var()
        c.conv(x, ty_never, t, "")
    } elif t.k == KVoid {''', '''    if t.k == KVoid {'''),
    ("match on a value that is no value", "expr.zepto", '''    } elif t.k == KVoid {
        t = c.err(x.pos(), "", "this expression has no value")
    }''', '''    }'''),
    ("no return needed after fail(...)", "check.zepto", '''(name == "fail" or name == "exit") and self.lookup(name) == none''', '''name == "exit" and self.lookup(name) == none'''),
    ("no return needed after exit(...)", "check.zepto", '''(name == "fail" or name == "exit") and self.lookup(name) == none''', '''name == "fail" and self.lookup(name) == none'''),
    ("`let x = fail(...)` ends a block", "check.zepto", '''            LetS(_, _, _, x) => (self.gone(x), false)''', ''),
    ("`x = fail(...)` ends a block", "check.zepto", '''            AssignS(_, _, _, x) => (self.gone(x), false)''', ''),
    ("`while true` without break ends a block", "check.zepto", '''                BoolLit(_, v) => (v and not breaks(body), false)''', '''                BoolLit(_, v) => (false, false)'''),
    ("a break ends `while true`", "check.zepto", '''                BoolLit(_, v) => (v and not breaks(body), false)''', '''                BoolLit(_, v) => (v, false)'''),
    ("a try whose two parts end ends a block", "check.zepto", '''                (ok1 and ok2 and not v1 and not v2, false)''', '''                (false, false)'''),
    ("a block that ends ends a block", "check.zepto", '''                (ok and not v, false)''', '''                (false, false)'''),
    ("only the last statement becomes the result if nothing before ends", "check.zepto", '''            if i == len(b.stmts) - 1 and not div and prune(ret).k != KVoid {''', '''            if i == len(b.stmts) - 1 and prune(ret).k != KVoid {'''),
    ("`x = fail(...)` is a statement that does not end", "check.zepto", '''                return op == "=" and t != none and prune(t).k == KNever''', '''                return false'''),
    ("several targets get fail(...)", "check.zepto", '''        } elif t.k != KNever and not unify(tuple_of(ts), t) {''', '''        } elif not unify(tuple_of(ts), t) {'''),
    ("a function value whose last call gives nothing has no result", "expr.zepto", '''not (ok and val and not c.silent(body.stmts[-1]))''', '''not (ok and val)'''),
    # globals that may be none
    ("a global T? that a function makes none needs a check in functions", "program.zepto", '''            for q in pat_names(let_pat(c.let_of[id])) {
                if q.sym != none and q.sym.id == id { absent.add(q.name) }
            }''', ''),
    ("a global is present in functions", "program.zepto", '''        if c.non_none.get(id, false) { c.present.add(id) }''', ''),
    ("assigning none to a global", "check.zepto", '''                    if s != none { self.noned.add(s.id) }''', ''),
    ("a function value in a global forgets what may be none", "expr.zepto", '''    if c.early { c.forget_absent() }''', ''),
    # the order of globals
    ("methods `str` of printed values count in the order of globals", "order.zepto", '''            if m.name == "str" and m.has_self and len(m.params) == 0 { self.r.strs.append(m) }''', ''),
    ("call and serve run the routes", "order.zepto", '''                                self.r.fns.extend(self.c.route_fns.values())''', ''),
    ("a call of a function value: globals used early", "order.zepto", '''                if runs and expr_key(x) in self.c.value_calls { self.r.value = true }''', ''),
    ("a function value given to a built-in", "order.zepto", '''                        if not (b and given) { self.r.value = true }''', ''),
    ("values only written down come first", "order.zepto", '''            order = [i for i in order if not late(i)] + [i for i in order if late(i)]''', ''),
    ("globals used early are noted", "order.zepto", '''                if q.sym != none { c.early_globals.add(q.sym.id) }''', ''),
    # route parameters computed by a function
    ("a Request is filled by its type", "web.zepto", '''        if t.k == KStruct and t.sdecl!.name == "Request" {
            a.kind = "req"
        } elif left >= 0 {''', '''        if left >= 0 {'''),
    ("parameters are filled from the left by name", "web.zepto", '''        } elif left >= 0 {
            a.kind = "param"''', '''        } elif false {
            a.kind = "param"'''),
    ("int to float and T to T? when filled", "web.zepto", '''    if from.k == KInt and (to.k == KFloat or to.k == KBig) { return true }''', ''),
    ("the message when a parameter does not fit", "web.zepto", '''parameter `{p.name}` of `{f.name}` is {t.str()}, but `{p.name}` of the route is {from.str()}''', '''parameter `{p.name}` does not fit'''),
    ("then from the path (before the default)", "web.zepto", '''        } elif in_path.get(p.name, false) {
            a.kind = "path"''', '''        } elif in_path.get(p.name, false) and p.def == none {
            a.kind = "path"'''),
    ("a part of the path must be int or str", "web.zepto", '''            if t.k != KInt and t.k != KStr and t.k != KErr {
                ok = false
                c.err(pos, "", f"parameter `{p.name}` of `{f.name}` is a part of the path, so it must be int or str, not {t.str()}")
            }''', ''),
    ("then the default", "web.zepto", '''        } elif p.def != none {
            a.kind = "default"''', '''        } elif false {
            a.kind = "default"'''),
    ("nothing fills a parameter", "web.zepto", '''f"nothing fills parameter `{p.name}` of `{f.name}`"''', '''f"nothing fills `{p.name}`"'''),
    ("help: parameters are filled from left to right", "web.zepto", '''        return f"parameters are filled from left to right: move `{p.name}` to the left of `{name}`"''', '''        return ""'''),
    ("help: it is what the function computes", "web.zepto", '''        return f"`{name}` is what `{r.params[i].call_fn!.name}` computes: give the parameter of the function another name"''', '''        return ""'''),
    ("help: one value has its type", "web.zepto", '''    if len(same) == 1 { return f"it is filled by its name, and {same[0]} has its type: give both the same name" }''', ''),
    ("help: add it to the route", "web.zepto", '''    if p.name != "body" and k in [KStruct, KList, KMap, KSet, KEnum, KTuple] { how += " = some_function" }''', ''),
    ("help: names that are there", "web.zepto", '''    if len(same) > 1 { help += ", or use a name that is there: " + ", ".join(same) }''', ''),
    ("a function named with arguments: named here, not called", "web.zepto", '''                    if simple and not any([route_name(a) for a in args]) { return false }''', '''                    return false'''),
    ("an unknown function after `=`", "web.zepto", '''            if not simple and c.lookup(name) == none { return c.check(d!, none).k == KErr }''', ''),
    ("the path parts a function may use count as used", "web.zepto", '''        } elif called_in_route(c, r, q, in_path, simple) {
            for n in in_path {  # the function may be meant to use them
                used.add(n)
            }''', '''        } elif called_in_route(c, r, q, in_path, simple) {'''),
    ("the copy of a part of a row in such a parameter loses its changes", "lost.zepto", '''                let h = w.hold(q.sym)
                h.escapes = any([any([a.p.name == q.name for a in o.fills]) for o in r.params[i + 1:]])  # given to another function''', '''                continue'''),
    ("such a copy given to another function escapes", "lost.zepto", '''                h.escapes = any([any([a.p.name == q.name for a in o.fills]) for o in r.params[i + 1:]])  # given to another function''', ''),
    # tables
    ("the column cannot be stored", "program.zepto", '''            if bad != "" { c.err(f.pos, "", f"the column `{f.name}` cannot be stored: {bad}") }''', ''),
    ("unique(...) in a struct has no effect", "web.zepto", '''                c.err(u.pos, "only the rows of a `table` are compared with each other", "`unique(...)` in a struct has no effect")''', ''),
    ("unique(...) needs two columns", "web.zepto", '''            if len(u.cols) < 2 { c.err(u.pos, "for one column write `name: type unique`", "`unique(...)` needs at least two columns") }''', ''),
    ("unique(...) of a column that is not there", "web.zepto", '''                    c.err(p, "its columns are: " + field_names(s), f"table `{s.name}` has no column `{name}`")''', '''                    print()'''),
    ("a column twice in unique(...)", "web.zepto", '''                    c.err(p, "name each column once", f"`{name}` stands twice in `unique(...)`")''', '''                    print()'''),
    ("a column that cannot be unique", "web.zepto", '''                    c.err(p, "", f"a column of type {col.t!.str()} cannot be `unique`")''', '''                    print()'''),
    ("a new column under the old name of another", "web.zepto", '''            if column(s, f.was) and (f.was == f.name or f.was == "id" or any([q.name == f.was and q.was != "" for q in s.fields])) {''', '''            if column(s, f.was) {'''),
    ("a migrate without a row", "web.zepto", '''        if mrow == none { continue }''', '''        if mrow == none { return }'''),
    # built-ins
    ("round(int, n) and round(big, n) stay whole", "calls.zepto", '''        if len(a) == 2 and (t.k == KInt or t.k == KBig) {  # round(1250, -2) is 1200''', '''        if false {'''),
    ("map of a function that returns nothing", "calls.zepto", '''        if name == "map" and prune(r).k == KVoid {''', '''        if false {'''),
    # the typed tree
    ("end before sep when written first (typed)", "typed.zepto", '''                    if len(named) > 0 and named[0].name == "end" { ends = [ends[1], ends[0]] }''', ''),
    ("what fills a computed parameter (typed)", "typed.zepto", '''                    self.add(q.pos, f"fills {q.name} " + ",".join(fs))''', ''),
    ("the conversions of a filled parameter (typed)", "web.zepto", '''                a.convs = [k + ">" + t2.str() for k, t2 in conv_types(from, t)]''', ''),
    ("globals used early (typed)", "typed.zepto", '''    if len(early) > 0 { out.append("early " + ",".join(early) + "\\n") }''', ''),
    # the prelude
    ("the prelude has files of its own", "program.zepto", '''    prelude_file -= 1''', ''),
]
V022 = len(RULES)  # the rules of 0.2.2 follow
RULES += [
    # the built-in texts are chosen by the names that stand in a program
    ("names inside f-strings count", "parser.zepto", '''        mention_parts(words, t.parts)''', ''),
    ("words in strings and comments do not count", "parser.zepto", '''        if t.kind == TIdent { words.add(t.text) }''', '''        if t.kind == TIdent or t.kind == TStr { words.add(t.text) }'''),
    ("fake_fetch alone brings the prelude of fetch", "program.zepto", '''    if uses(prog, ["fetch", "fake_fetch"]) {''', '''    if uses(prog, ["fetch"]) {'''),
    ("set_cookie alone brings the cookie methods", "program.zepto", '''    if uses(prog, ["cookie", "set_cookie"]) {''', '''    if uses(prog, ["cookie"]) {'''),
    ("the names of all files count", "program.zepto", '''    p.words.update(q.words)''', ''),
    # declared twice first
    ("`declared twice` is shown first", "program.zepto", '''key=r => (not r.cause, r.pos.file, r.pos.line, r.pos.col)''', '''key=r => (r.pos.file, r.pos.line, r.pos.col)'''),
    ("`declared twice` is a cause", "check.zepto", '''                self.d.cause(a)''', ''),
    # alternatives bind names
    ("alternatives bind the names of the first", "expr.zepto", '''        a.bound.add(name)
        return s
    }''', '''        a.bound.add(name)
        return c.define(name, p, t)
    }'''),
    ("this alternative does not bind a name", "expr.zepto", '''                c.err(q.pos, alt_help, f"this alternative does not bind `{n}`")''', '''                print()'''),
    ("the first alternative does not bind a name", "expr.zepto", '''            c.err(p, alt_help, f"the first alternative does not bind `{name}`")''', ''),
    ("a name has one type in all alternatives", "expr.zepto", '''            c.err(p, "use separate arms", f"`{name}` is {t.str()} here, but {s.t.str()} in the first alternative")''', '''            print()'''),
    ("alternatives inside alternatives", "expr.zepto", '''    c.alts = a.outer
    let s = bind_name(c, name, p, t)
    c.alts = a''', '''    let s = c.define(name, p, t)'''),
    ("an error type does not need to be bound again", "expr.zepto", '''            if n not in a.bound and prune(a.names[n].t).k != KErr {''', '''            if n not in a.bound {'''),
    # references between tables
    ("a column `x: Poll.id` refers to a table", "parser.zepto", '''            if col { self.ref(q) }''', ''),
    ("`Poll.id?` refers too", "parser.zepto", '''            GenT(_, kind, args) => if kind == "opt" { args[0] } else { te }''', '''            GenT(_, kind, args) => te'''),
    ("`cascade` needs a reference", "parser.zepto", '''"`cascade` needs a column that refers to a table"''', '''"`cascade` needs a reference"'''),
    ("`unique` goes before `cascade`", "parser.zepto", '''"`unique` goes before `cascade`"''', '''"`unique` goes first"'''),
    ("`Poll.id` is a type only for a column", "check.zepto", '''        if name.endswith(".id") {''', '''        if false {'''),
    ("there is no table", "web.zepto", '''            if f.ref != "" and not any([o.table and o.name == f.ref for o in c.prog.structs]) {''', '''            if false {'''),
    # events
    ("a route `-> Events`", "web.zepto", '''        NameT(_, name) => name == "Events" and "Events" not in c.types and "Events" not in c.aliases''', '''        NameT(_, name) => false'''),
    ("a program's own type Events", "web.zepto", ''' and "Events" not in c.types and "Events" not in c.aliases''', ''),
    ("a route that sends events has no status", "web.zepto", '''        if r.status != 0 { c.err(r.pos, "leave out the status", "a route that sends events always answers with 200") }''', ''),
    ("`send` needs a route with Events", "web.zepto", '''        if not any([sends(c, r) for r in c.prog.routes]) {''', '''        if false {'''),
    ("what is sent has a JSON form", "web.zepto", '''        if t.k == KVoid or bad != "" { c.err(a[0].pos(), "", if bad != "" { bad } else { "this expression has no value" }) }''', ''),
    ("the event is a str", "web.zepto", '''        if n != none { c.check_to(n.x, ty_str, "`event`") }''', ''),
    ("sleep takes seconds", "web.zepto", '''            c.check_to(a[0], ty_float, "the seconds")''', ''),
    ("send and sleep give up the lock", "web.zepto", '''        c.call_flags[e.key] = "IC"  # it may give up the lock, as fetch does''', ''),
    ("the hint for the type Events", "check.zepto", '''        if help != "" {} elif name == "Events" {''', '''        if help != "" {} elif false {'''),
    ("`send` and `sleep` are built-in", "check.zepto", '''send sleep __fetch''', '''__fetch'''),
    # split
    ("`s.split(sep, maxsplit=n)`", "calls.zepto", '''    if ms != none and name == "split" and len(e.args) == 1 and len(e.named) == 1 {  # s.split(",", maxsplit=1)''', '''    if ms != none and name == "split" and len(e.args) == 99 {'''),
    ("`split` at any whitespace has no maxsplit", "calls.zepto", '''    } elif ms != none and name == "split" and len(e.args) == 0 {''', '''    } elif ms != none and name == "split" and len(e.args) == 99 {'''),
    # the typed tree
    ("a route that sends events (typed)", "typed.zepto", ''' + if r.events { " events" } else { "" })''', ''')'''),
    ("the declaration a pattern binds (typed)", "typed.zepto", '''        let extra = if q.sym != none { " d=" + self.where(q.sym.pos) } else { "" }''', '''        let extra = ""'''),
    ("what send evaluates (typed)", "typed.zepto", '''                if name == "send" { return [a[0], given(n("event"), quote(""))] }''', ''),
]


def run(cmd):
    r = subprocess.run(cmd, capture_output=True)
    return r.stdout + r.stderr + b"exit %d" % r.returncode


def differs(selfbin, p):
    """The first stage on which self differs from zepto for p, or ""."""
    stages = [] if os.path.isdir(p) else [("tokens", "--tokens"), ("ast", "--ast"), ("fmt", "--fmt")]
    for st, flag in stages:
        if run([zepto, "emit", flag, p]) != run([selfbin, st, p]):
            return st
    if run([zepto, "check", p]) != run([selfbin, "check", p]):
        return "check"
    if run([zepto, "emit", "--typed", p]) != run([selfbin, "typed", p]):
        return "typed"
    return ""


rows, bad = [], 0
with tempfile.TemporaryDirectory() as d:
    for rule, f, old, new in RULES:
        shutil.rmtree(os.path.join(d, "self"), ignore_errors=True)
        shutil.copytree("self", os.path.join(d, "self"))
        path = os.path.join(d, "self", f)
        src = open(path).read()
        if src.count(old) != 1:
            rows.append((rule, f"(the text is in self/{f} {src.count(old)} times)", ""))
            bad += 1
            continue
        open(path, "w").write(src.replace(old, new))
        b = subprocess.run([zepto, "build", os.path.join(d, "self"), "-o", os.path.join(d, "self.bin")], capture_output=True)
        if b.returncode != 0:
            rows.append((rule, "(the copy does not build)", b.stderr.decode()[:200].replace("\n", " ")))
            bad += 1
            continue
        found = ("NOT CAUGHT", "")
        for p in paths:
            st = differs(os.path.join(d, "self.bin"), p)
            if st:
                found = (p, st)
                break
        bad += found[0] == "NOT CAUGHT"
        rows.append((rule, found[0], found[1]))
        print(f"{rule}: {found[0]} {found[1]}", file=sys.stderr, flush=True)
print("| version | rule turned off | first program that differs | stage |\n|---|---|---|---|")
for i, r in enumerate(rows):
    v = "0.2.1" if i < V022 else "0.2.2"
    print(f"| {v} | {r[0]} | `{r[1]}` | {r[2]} |" if not r[1].startswith("(") else f"| {v} | {r[0]} | {r[1]} | {r[2]} |")
sys.exit(1 if bad else 0)
