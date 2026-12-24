"""apply-id: what must be refused (a partial with a field `id` on a row, by every way) and what must go on compiling.   apply.py PACKAGE... [-v]"""
import os, subprocess, sys, tempfile
D = tempfile.mkdtemp()
H = '''struct Out { id: int, title: str }
struct Named { title: str }
struct Plain { id: int, title: str, x: int = 0 }
struct Holder { r: Note, o: Note? = none }
table Note { title: str, x: int = 0
    fn me(self) -> Note { return self }
    METHOD
}
table Log { note_id: Note.id, id_text: str = "" }
fn first() -> Note { return Note.get(1) ?? fail(404, "no") }
fn maybe(id: int) -> Note? { return Note.get(id) }
fn same(n: Note) -> Note { return n }
TOP
route PATCH "/n/{id}" (id: int, body: partial TYPE) -> str { BODY; return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
def prog(body, ty="Out", top="", method=""): return H.replace("BODY", body).replace("TYPE", ty).replace("TOP", top).replace("METHOD", method)
NO = {  # a row gets an id
 "get": "let n = Note.get(id) ?? fail(404, \"no\"); body.apply(n)", "get!": "body.apply(Note.get(id)!)", "??": "body.apply(Note.get(id) ?? fail(404, \"no\"))",
 "add": "body.apply(Note.add(title=\"q\"))", "function": "body.apply(first())", "function same": "body.apply(same(first()))", "method": "body.apply(first().me())", "find": "body.apply(Note.find(title=\"one\")!)",
 "all[0]": "body.apply(Note.all()[0])", "loop": "for n in Note { body.apply(n) }", "loop all": "for n in Note.all(title=\"one\") { body.apply(n) }", "optional narrowed": "let n = maybe(id); if n != none { body.apply(n) }",
 "optional !": "body.apply(maybe(id)!)", "list": "let l = [first()]; body.apply(l[0])", "empty list": "let l = []; l.append(first()); body.apply(l[0])", "map": "let d = {\"a\": first()}; body.apply(d[\"a\"])",
 "map get": "let d = {\"a\": first()}; body.apply(d.get(\"a\")!)", "tuple": "let a, b = (first(), 1); body.apply(a)", "tuple [0]": "let t = (first(), 1); body.apply(t[0])", "struct field": "let h = Holder(first()); body.apply(h.r)",
 "struct field optional": "let h = Holder(first(), first()); body.apply(h.o!)", "lambda typed": "let f = (n: Note) => body.apply(n); f(first())", "lambda open": "let f = (n) => body.apply(n); f(first())",
 "lambda for map": "for n in Note.all() { let f = () => { body.apply(n) }; f() }", "function value": "let f = first; body.apply(f())", "function value list": "let f = [first]; body.apply(f[0]())", "lambda result": "let f = () => first(); body.apply(f())",
 "if": "body.apply(if id == 1 { first() } else { maybe(id)! })", "match": "body.apply(match id { 1 => first(), _ => maybe(id)! })", "min key": "body.apply(min(Note.all(), key=n => n.x))", "sorted": "body.apply(sorted(Note.all(), key=n => n.x)[0])",
 "comprehension": "body.apply([n for n in Note][0])", "comprehension statement": "let _ = [body.apply(n) for n in Note]", "none first": "let n: Note? = none; n = first(); body.apply(n!)", "copy": "body.apply(first().copy())", "max of pairs": "body.apply(max([(n.x, n) for n in Note], key=p => p[0])[1])",
 "enumerate": "for i, n in enumerate(Note.all()) { body.apply(n) }", "zip": "for n, m in zip(Note.all(), Note.all()) { body.apply(m) }", "try": "try { body.apply(first()) } catch e { print(e) }", "f-string": "print(f\"{body.apply(first())}\")",
 "other name": "let b = body; b.apply(first())", "in a loop variable": "for b in [body] { b.apply(first()) }", "later known": "let l = []; let g = () => { body.apply(l[0]) }; l.append(first()); g()",
}
MORE = {  # with more around it
 "helper takes the partial": prog("give(body, first())", top="fn give(b: partial Out, n: Note) { b.apply(n) }"), "helper finds the row": prog("give(body)", top="fn give(b: partial Out) { b.apply(first()) }"),
 "method of the table": prog("first().take(body)", method="fn take(self, b: partial Out) { b.apply(self) }"), "alias of the struct": prog("body.apply(first())", ty="Al", top="type Al = Out"), "alias of the row": prog("let n: Rw = first(); body.apply(n)", top="type Rw = Note"),
 "optional id": prog("body.apply(first())", ty="Oo", top="struct Oo { id: int?, title: str }"), "id of the table": prog("body.apply(first())", ty="Oi", top="struct Oi { id: Note.id, title: str }"), "id with a rule": prog("body.apply(first())", ty="Or", top="struct Or { id: int(1..5), title: str }"),
 "id with a default": prog("body.apply(first())", ty="Od", top="struct Od { id: int = 0, title: str = \"\" }"), "only id": prog("body.apply(first())", ty="On", top="struct On { id: int }"), "id last": prog("body.apply(first())", ty="Ol", top="struct Ol { title: str, x: int, id: int }"),
 "id is a str": prog("body.apply(first())", ty="Os", top="struct Os { id: str, title: str }"), "every": prog("", top="every 60 { for n in Note { n.id = 3 } }"),
 "row.id =": prog("let n = first(); n.id = 2"), "row.id +=": prog("let n = first(); n.id += 1"), "row.id in a tuple": prog("let n = first(); let k = 0; n.id, k = 2, 1"), "self.id =": prog("first().mv()", method="fn mv(self) { self.id = 9 }"), "holder.r.id =": prog("let h = Holder(first()); h.r.id = 2"),
 "l[0].id =": prog("let l = Note.all(); l[0].id = 2"), "add(id=)": prog("Note.add(id=7, title=\"x\")"), "f().id =": prog("first().id = 2"), "get(id)!.id =": prog("Note.get(id)!.id = 2"), "migrate": prog("", top="migrate \"m\" (row: Note) { row.id = row.id + 1 }"),
 "a row as body": prog("body.apply(first())", ty="Note"), "json into a row": prog("let n: Note = parse_json(\"{}\"); print(n)"), "Note(...)": prog("let n = Note(title=\"a\"); print(n)"), "for row.id in": prog("let n = first(); for n.id in range(3) { print(1) }"),
}
YES = {  # right programs
 "without id": prog("body.apply(first())", ty="Named"), "without id, loop": prog("for n in Note { body.apply(n) }", ty="Named"), "into a plain struct with id": prog("let p = Plain(1, \"a\"); body.apply(p); print(p)"), "into its own struct": prog("let p = Out(1, \"a\"); body.apply(p); print(p)"),
 "plain, then by hand": prog("let n = first(); let p = Plain(n.id, n.title); body.apply(p); n.title = p.title"), "plain in a list": prog("let l = [Plain(1, \"a\")]; body.apply(l[0])"), "plain through a function": prog("body.apply(mk())", top="fn mk() -> Plain { return Plain(1, \"a\") }"),
 "plain optional": prog("let o: Plain? = Plain(1, \"a\"); body.apply(o!)"), "plain with a row in it": prog("let w = Wr(1, first()); body.apply(w)", ty="Wi", top="struct Wi { id: int }\nstruct Wr { id: int, r: Note }"),
 "id only looked at": prog("let n = first(); if body.has(\"id\") and body.id! != n.id { fail(400, \"id\") }; if body.has(\"title\") { n.title = body.title! }"),
 "note_id is no id": prog("let l = Log.add(note_id=id); body.apply(l)", ty="Lo", top="struct Lo { note_id: int }"), "id_text": prog("let l = Log.add(note_id=id); body.apply(l)", ty="Lt", top="struct Lt { id_text: str }"),
 "ident in a part": prog("body.apply(Bx.add(p=Pt(1)))", ty="Bi", top="struct Pt { id: int }\ntable Bx { p: Pt }\nstruct Bi { p: Pt }"),
}
def check(pk, name, text):
    f = f"{D}/{abs(hash(name)) % 10**9}.zepto"; open(f, "w").write(text); r = subprocess.run([pk + "/bin/zepto", "check", f], capture_output=True, text=True); return r.returncode, (r.stdout + r.stderr).strip()
v = "-v" in sys.argv; no = {k: prog(b) for k, b in NO.items()} | MORE if sys.version_info >= (3, 9) else 0
for pk in [os.path.abspath(a) for a in sys.argv[1:] if a != "-v"]:
    n = os.path.basename(pk); taken, words, bad = [], {}, []
    for k, t in no.items():
        c, o = check(pk, k, t)
        if c == 0: taken.append(k)
        else: words.setdefault(o.split("error: ")[1].split("\n")[0] if "error: " in o else o[:200], []).append(k)
    for k, t in YES.items():
        c, o = check(pk, k, t)
        if c: bad.append((k, o[:300]))
    print(f"== {n}: {len(no) - len(taken)} of {len(no)} refused; taken: {taken}")
    for w, ks in words.items(): print("  ", len(ks), w[:200], "<-", ks if v or len(ks) < 6 else ks[:3] + ["..."])
    print(f"   right programs: {len(YES) - len(bad)} of {len(YES)}", *bad, sep="\n     ")
