#!/usr/bin/env python3
"""Tests of `zepto diff OLD NEW` (selftools/changes.sh and changes.zepto): copies of base.zepto with one change each.

  python3 selftools/tests/changes/test_changes.py [-v] [NAME ...]     (needs build/zc; ZEPTO_ZC for another one)

A case is a name, replacements in the program, and what must be said: lines that must stand in the output (the whole
line, without what is in the last brackets, the places), or SAME: nothing but the line of counts. If there is a fourth
part, it holds replacements for both programs, before the others.
"""
import concurrent.futures as cf
import json, os, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
tool = os.path.join(here, "..", "..", "changes.sh")
base = open(os.path.join(here, "base.zepto")).read()
SAME = "same"
NONE = "none"

# --- harmless ---
cases = [
    ("nothing", [], NONE),
    ("comments and blank lines", [("let day = 86400\n", "# seconds\nlet day = 86400  # of a day\n\n\n")], NONE),
    ("the order of functions", [("let day = 86400\n\n", ""), ("fn main() {", "let day = 86400\n\nfn main() {")], NONE),
    ("a local variable renamed", [("let s = Session.find(hash=sha256(req.bearer()))\n    if s == none { fail(401, \"log in first\") }\n    if s.until < now() { fail(401, \"log in again\") }\n    return User.get(s.user_id)!",
                                   "let session = Session.find(hash=sha256(req.bearer()))\n    if session == none { fail(401, \"log in first\") }\n    if session.until < now() { fail(401, \"log in again\") }\n    return User.get(session.user_id)!")], SAME),
    ("the login check in a helper", [("fn auth(req: Request) -> User {\n    let s = Session.find(hash=sha256(req.bearer()))\n    if s == none { fail(401, \"log in first\") }\n    if s.until < now() { fail(401, \"log in again\") }\n",
                                      "fn session_of(token: str) -> Session {\n    let s = Session.find(hash=sha256(token)) ?? fail(401, \"log in first\")\n    if now() > s.until {\n        fail(401, \"log in again\")\n    }\n    return s\n}\n\nfn auth(req: Request) -> User {\n    let s = session_of(req.bearer())\n")], SAME),
    ("the owner check as a parameter", [("(me: User = auth, id: int) {\n    let n = find_note(id)\n    if n.owner_id != me.id { fail(403, \"this is not your note\") }\n    n.delete()",
                                         "(note: Note = own_note) {\n    note.delete()"),
                                        ("fn show(", "fn own_note(req: Request, id: int) -> Note {\n    let me = auth(req)\n    let n = find_note(id)\n    return if n.owner_id == me.id { n } else { fail(403, \"this is not your note\") }\n}\n\nfn show(")], SAME),
    ("early return for nesting", [("    if not may_read(n, me) { fail(404, \"no such note\") }\n    return show(n, me)", "    if may_read(n, me) { return show(n, me) }\n    fail(404, \"no such note\")")], SAME),
    ("a condition the other way round", [("    if n.owner_id == me.id or me.role == \"admin\" { return true }\n    return Share.find(note_id=n.id, user_id=me.id) != none",
                                          "    let s = Share.find(user_id=me.id, note_id=n.id)\n    return not (s == none and me.id != n.owner_id and not (\"admin\" == me.role))")], SAME),
    ("match for if", [("    if s == none { fail(401, \"log in first\") }\n    if s.until < now() { fail(401, \"log in again\") }\n    return User.get(s.user_id)!",
                       "    match s {\n        none => fail(401, \"log in first\")\n        some => {\n            if some.until < now() { fail(401, \"log in again\") }\n            return User.get(some.user_id)!\n        }\n    }")], SAME),
    ("a loop for a comprehension", [("    let found = [n for n in Note if n.owner_id == me.id and q.lower() in n.title.lower()]\n",
                                     "    let found: [Note] = []\n    for n in Note.all(owner_id=me.id) {\n        if q.lower() not in n.title.lower() { continue }\n        found.append(n)\n    }\n")], SAME),
    ("a constant with a name", [("let day = 86400\n", "let day = 24 * 60 * 60\nlet most = 1000\nlet chief = \"admin\"\nlet not_yours = \"this is not your note\"\n"), (">= 1000", ">= most"), ("me.role != \"admin\"", "me.role != chief"),
                                ("fail(403, \"this is not your note\")", "fail(403, not_yours)")], SAME),
    ("whole numbers compared in another way", [(">= 1000", "> 999")], SAME),
    ("a struct renamed", [("NoteOut", "ShownNote")], SAME),
    ("a flag set in a loop", [("    return Share.find(note_id=n.id, user_id=me.id) != none\n", "    return any([s.user_id == me.id for s in Share.all(note_id=n.id)])\n")], None),
    ("a function in a function", [("route DELETE \"/notes/{id}\" (me: User = auth, id: int) {\n    let n = find_note(id)\n    if n.owner_id != me.id { fail(403, \"this is not your note\") }",
                                   "route DELETE \"/notes/{id}\" (me: User = auth, id: int) {\n    let n = find_note(id)\n    let check = (m: Note) => {\n        if m.owner_id != me.id { fail(403, \"this is not your note\") }\n    }\n    check(n)")], SAME),
    ("a table and a column renamed with was", [("table Share { note_id", "table Grant was Share { note_id"), ("Share.find", "Grant.find"), ("title: str(1..200), text: str = \"\", tags: [str] = [], stars", "title: str(1..200), text: str = \"\", tags: [str] = [], likes"), ("likes: int = 0", "likes: int was stars = 0"),
                                               ("owner_id: User.id cascade, title", "by: User.id cascade was owner_id, title"), ("n.owner_id", "n.by"), ("owner_id=me.id", "by=me.id")], SAME),
    ("a new column with a default", [("stars: int = 0 }", "stars: int = 0, color: str = \"\" }")], SAME),
    ("a loop for a sum", [("    let used = sum([len(n.text) for n in Note.all(owner_id=me.id) if n.title != \"-\"])\n", "    let used = 0\n    for n in Note.all(owner_id=me.id) {\n        if n.title == \"-\" { continue }\n        used += len(n.text)\n    }\n")], SAME),
    ("a length for a count", [("Note.count(owner_id=me.id) >= 1000", "len([n for n in Note if n.owner_id == me.id]) >= 1000")], SAME),
    ("a constant in serve", [("serve(port=port, data=\"data\")", "serve(port=port, data=FOLDER, max_body=MOST)"), ("let day", "let FOLDER = \"data\"\nlet MOST = 1000000\nlet day")], None),
    ("== true", [("    if n.owner_id != me.id { fail(403, \"this is not your note\") }\n    n.delete()", "    if (n.owner_id == me.id) != true { fail(403, \"this is not your note\") }\n    n.delete()")], SAME),
    ("a name of a file with join", [("f\"files/{me.name}/{name}\"", "\"/\".join([\"files\", me.name, name])")], SAME),
    ("two lists put together", [("    return [n.title for n in Note.all(owner_id=me.id) if least <= n.id < most]", "    let first: [Note] = []\n    let low = [n for n in Note.all(owner_id=me.id) if least <= n.id < most and n.stars == 0]\n    let rest = [n for n in Note.all(owner_id=me.id) if least <= n.id < most and n.stars != 0]\n    return [n.title for n in first + low + rest]")], SAME),
    ("a filter in two returns", [("    found.sort(key=n => -n.id)\n    return [show(n, me) for n in found[:limit]]", "    found.sort(key=n => -n.id)\n    if limit == 1 { return [show(n, me) for n in found[:1]] }\n    return [show(n, me) for n in found[:limit]]")], SAME),
    ("a check that has the row by another way", [("    if s.until < now() { fail(401, \"log in again\") }\n    return User.get(s.user_id)!", "    if s.until < now() { fail(401, \"log in again\") }\n    let u = User.get(s.user_id)!\n    if u.id == s.user_id { return u }\n    return User.get(s.user_id)!")], SAME),
    ("a check that the rule of the table makes too", [("    if Share.find(note_id=id, user_id=u.id) != none { fail(409, \"shared already\") }\n", "")], SAME, [("fn main() {", "route POST \"/shares/{id}\" (me: User = auth, id: int, name: str = body) {\n    let u = User.find(name=name) ?? fail(404, \"nobody has this name\")\n    if Share.find(note_id=id, user_id=u.id) != none { fail(409, \"shared already\") }\n    Share.add(note_id=id, user_id=u.id)\n}\n\nfn main() {")]),
    ("any for a search", [("Share.find(note_id=n.id, user_id=me.id) != none", "len(Share.all(note_id=n.id, user_id=me.id)) > 0")], SAME),
    ("both conditions in the search", [("let s = Share.find(note_id=n.id, user_id=u.id) ?? fail(404, \"not shared with this user\")", "let of_note = Share.all(note_id=n.id)\n    let s: Share? = none\n    for x in of_note {\n        if x.user_id == u.id { s = x }\n    }\n    if s == none { fail(404, \"not shared with this user\") }")], SAME),
    ("a header with a default", [("(req.header(\"X-Staff-Key\") ?? \"\") == key", "req.header(\"X-Staff-Key\") == key")], SAME),
    ("no search for an empty token", [("fn auth(req: Request) -> User {\n", "fn auth(req: Request) -> User {\n    if req.bearer() == \"\" { fail(401, \"log in first\") }\n")], SAME),
    ("a limit that is calculated in another way", [("if used >= 5000 {", "if used / 1000 >= 5 {")], SAME),
    ("a list literal for four tests", [("name in [\"\", \".\", \"..\"] or \"/\" in name", "name == \"\" or name == \".\" or name == \"..\" or \"/\" in name")], SAME),
    ("the name of a file put together in another way", [("f\"files/{me.name}/{name}\"", "\"files/\" + me.name + \"/\" + name")], SAME),
    ("an answer 500 more", [("    n.delete()", "    if n.id < 0 { fail(\"this cannot be\") }\n    n.delete()")], SAME),
    ("another comment in a migrate", [("{ row.title = row.title.strip() }", "{\n    # both ends\n    row.title = row.title.strip()\n}")], NONE),

    # --- data ---
    ("a migrate with another name", [("migrate \"trim titles\"", "migrate \"titles without blanks\"")], ["  migrate \"titles without blanks\": is \"trim titles\" under another name, so it runs again, for every stored row of Note: over values that have been stored since it ran"]),
    ("files in another place", [("f\"files/", "f\"user-files/")], ["  files: files/{User.name}/... is no longer read, and other files are: what is stored there stays there and is not found", "  files: writes and reads user-files/{User.name}/..., which it did not"]),
    ("a type inside of a column", [("tags: [str] = [], stars: int = 0 }", "tags: [str] = [], stars: int = 0, places: [Place] = [] }\nstruct Place { name: str }")], SAME),
    ("a column is gone", [(", stars: int = 0 }", " }")], ["DATA: the new program does not start on data of the old one", "  Note.stars: stored rows of `Note` have a column `stars` that the program no longer has", "        if the values may be deleted:    drop Note.stars"]),
    ("a column renamed without was", [("stars: int = 0", "likes: int = 0")], ["DATA: the new program does not start on data of the old one", "  Note.stars: stored rows of `Note` have a column `stars` that the program no longer has"]),
    ("a column dropped", [(", stars: int = 0 }", " }\ndrop Note.stars")], ["DATA", "  Note.stars: `drop Note.stars` deletes the stored values at the first start"]),
    ("a table is gone", [("table Share { note_id: Note.id cascade, user_id: User.id, unique(note_id, user_id) }\n", ""), ("    return Share.find(note_id=n.id, user_id=me.id) != none", "    return false"), ("    let s = Share.find(note_id=n.id, user_id=u.id) ?? fail(404, \"not shared with this user\")\n    s.delete()\n", "")], ["DATA: the new program does not start on data of the old one", "  Share: there are stored rows of `Share`, a table that the program no longer has"]),
    ("another type", [("stars: int = 0", "stars: str = \"\"")], ["DATA: the new program does not start on data of the old one"]),
    ("a new column without a value", [("stars: int = 0 }", "stars: int = 0, color: str }"), ("tags=body.tags)", "tags=body.tags, color=\"red\")")], ["DATA: the new program does not start on data of the old one", "  Note.color: stored rows of `Note` have no value for the new column `color` (base.zepto:5)"]),
    ("a stricter rule", [("Note { owner_id: User.id cascade, title: str(1..200)", "Note { owner_id: User.id cascade, title: str(1..100)")], ["DATA", "  Note.title: length 1..200 -> 1..100: a stored value that breaks this stops the start"]),
    ("a wider rule", [("Note { owner_id: User.id cascade, title: str(1..200)", "Note { owner_id: User.id cascade, title: str(1..300)")], SAME),
    ("a value less", [("role: str(\"admin\" | \"user\")", "role: str(\"boss\" | \"user\")"), ("\"admin\"", "\"boss\"")], ["  User.role: no longer \"admin\": a stored value that breaks this stops the start"]),
    ("now unique", [("email: str = \"\" }", "email: str = \"\", unique(role, email) }")], ["  User: `unique(role, email)` is new: two stored rows with the same values stop the start"]),
    ("a new reference", [("stars: int = 0", "stars: User.id cascade"), ("tags=body.tags)", "tags=body.tags, stars=me.id)")], ["  Note.stars: refers to User now: a stored number that is the `id` of no row of User stops the start"]),
    ("a new cascade", [("user_id: User.id, unique", "user_id: User.id cascade, unique")], ["  Share.user_id: has `cascade` now: deleting a row of User also deletes the rows of Share that name it"]),
    ("another folder", [("data=\"data\"", "data=\"data2\"")], ["  serve: another data folder, \"data\" -> \"data2\": the service starts without the rows of the old one"]),
    ("a migrate that will run", [("let day", "migrate \"trim\" (row: Note) { row.title = row.title.strip() }\n\nlet day")], ["  migrate \"trim\": runs at the first start, for every stored row of Note"]),
    ("the clean-up deletes more", [("        if s.until < now() { s.delete() }", "        s.delete()")], ["  on its own: deletes all rows of Session; it was those with Session.until < now()"]),

    # --- rights ---
    ("no login", [("(me: User = auth, id: int) -> NoteOut {\n    let n = find_note(id)\n    if not may_read(n, me) { fail(404, \"no such note\") }\n    return show(n, me)", "(id: int) -> NoteOut {\n    let n = find_note(id)\n    return show(n, User.get(n.owner_id)!)")],
     ["  GET /notes/{id}: no longer refuses with 401 \"log in first\" if the caller's Session is none"]),
    ("no owner check", [("    if n.owner_id != me.id { fail(403, \"this is not your note\") }\n    n.delete()", "    n.delete()")], ["  DELETE /notes/{id}: no longer refuses with 403 \"this is not your note\" if Note.owner_id != me.id"]),
    ("no role check", [("(me: User = admin)", "(me: User = auth)")], ["  GET /users: no longer refuses with 403 \"administrators only\" if the caller's User.role != \"admin\""]),
    ("a session that never ends", [("    if s.until < now() { fail(401, \"log in again\") }\n", "")], None),
    ("one branch lets through", [("    if n.owner_id != me.id { fail(403, \"this is not your note\") }\n    n.delete()", "    if n.owner_id != me.id and me.role != \"admin\" { fail(403, \"this is not your note\") }\n    n.delete()")],
     ["  DELETE /notes/{id}: refuses with 403 \"this is not your note\" if Note.owner_id != me.id and me.role != \"admin\"; it was if Note.owner_id != me.id"]),
    ("all rows in a list", [("if n.owner_id == me.id and q.lower()", "if q.lower()")], ["  GET /notes: reads rows of Note without the condition Note.owner_id == me.id"]),
    ("a new address", [("https://weather.example.com/now", "https://other.example.net/now")], ["  fetch: asks https://other.example.net, which it did not"]),
    ("a new file", [("    n.delete()", "    append_file(\"log/deleted.txt\", n.title)\n    n.delete()")], ["  files: writes log/deleted.txt, which it did not"]),
    ("a new variable", [("sha256(req.bearer())", "sha256(req.bearer() + (env(\"SALT\") ?? \"\"))")], ["  env: reads the variable SALT, which it did not"]),
    ("a new column in an answer", [("{\"name\": u.name, \"role\": u.role}", "{\"name\": u.name, \"role\": u.role}"), ("owner: str, mine: bool }", "owner: str, mine: bool, email: str }"), ("n.owner_id == me.id)\n}", "n.owner_id == me.id, User.get(n.owner_id)!.email)\n}")],
     ["  GET /notes, POST /notes, GET /notes/{id}, PATCH /notes/{id}: the answer has `email`: a column of User that no answer had"]),
    ("open to the network", [("data=\"data\")", "data=\"data\", host=\"0.0.0.0\")")], ["  serve: listens on \"0.0.0.0\", and did on \"127.0.0.1\""]),
    ("a new route without a login", [("route GET \"/users\"", "route GET \"/names\" () -> [str] {\n    return [u.name for u in User]\n}\n\nroute DELETE \"/all\" () {\n    for n in Note {\n        n.delete()\n    }\n}\n\nroute GET \"/users\"")],
     ["  DELETE /all: is new and deletes rows of Note without asking who it is; every old route that does so asks"]),
    ("no key is a key", [("    let key = env(\"STAFF_KEY\") ?? \"\"\n    return key != \"\" and (req.header(\"X-Staff-Key\") ?? \"\") == key", "    return req.header(\"X-Staff-Key\") == env(\"STAFF_KEY\")")], ["RIGHTS that are wider or different"]),
    ("a search without its condition on who asks", [("for n in Note if n.owner_id == me.id and q.lower() in n.title.lower()", "for n in Note.all() if q.lower() in n.title.lower()")], ["  GET /notes: reads rows of Note without the condition Note.owner_id == me.id"]),
    ("a folder named by another column", [("f\"files/{me.name}/{name}\"", "f\"files/{me.id}/{name}\"")], ["  files: files/{User.name}/... is no longer read, and other files are: what is stored there stays there and is not found"]),
    ("a map in an answer shows one column more", [("\"role\": u.role}", "\"role\": u.role, \"email\": u.email}")], ["  GET /users: its answer has User.email now", "  GET /users: answer[].email: is new"]),
    ("a request sets one column more", [("    body.apply(n)\n", "    body.apply(n)\n    if body.has(\"text\") { n.stars = len(body.text) }\n")], ["  PATCH /notes/{id}: a request can set Note.stars now, which it could not"]),
    ("a page shows one column more", [("<p>{n.text}</p>", "<p>{n.text}</p><p>{User.get(n.owner_id)!.email}</p>")], ["  GET /pages/{id}: its answer has User.email now"]),
    ("a new route with what only the staff saw", [("route GET \"/users\"", "route GET \"/addresses\" () -> [str] {\n    return [u.email for u in User]\n}\n\nroute GET \"/users\"")], ["  GET /addresses: is new, asks nobody who it is, and reads User.email: every old route that does so asks"]),
    ("the name of a file is not looked at", [("(me: User = auth, file: str = file_name, req: Request) {\n    write_file(file_path(me, file)", "(me: User = auth, name: str, req: Request) {\n    write_file(file_path(me, name)")], ["RIGHTS that are wider or different"]),

    # --- interface ---
    ("one row more in a list", [("least <= n.id < most", "least <= n.id <= most")], ["INTERFACE: 1 of 1 can break a client"]),
    ("a key of a map is gone", [("return {\"token\": token}", "return {\"key\": token}")], ["  BREAKS POST /login: answer.token: is gone", "  POST /login: answer.key: is new"]),
    ("a partial body with one field more", [("struct Name { title: str(1..200) }", "struct Name { title: str(1..200), text: str }")], ["  PATCH /titles/{id}: body.text: is new and may be left out", "  PATCH /titles/{id}: a request can set Note.text now, which it could not"], [("fn main() {", "struct Name { title: str(1..200) }\n\nroute PATCH \"/titles/{id}\" (me: User = auth, id: int, body: partial Name) {\n    let n = find_note(id)\n    if n.owner_id != me.id { fail(403, \"this is not your note\") }\n    body.apply(n)\n}\n\nfn main() {")]),
    ("neither a rule of the table nor a check", [(", unique(note_id, user_id) }", " }")], ["  POST /shares/{id}: no longer refuses with 409 \"unique(note_id, user_id)\" if Share is there"], [("fn main() {", "route POST \"/shares/{id}\" (me: User = auth, id: int, name: str = body) {\n    let u = User.find(name=name) ?? fail(404, \"nobody has this name\")\n    if Share.find(note_id=id, user_id=u.id) != none { fail(409, \"shared already\") }\n    Share.add(note_id=id, user_id=u.id)\n}\n\nfn main() {"), ("    if Share.find(note_id=id, user_id=u.id) != none { fail(409, \"shared already\") }\n", "")]),
    ("a route is gone", [("route GET \"/weather\"", "route GET \"/forecast\"")], ["  BREAKS GET /weather: is gone", "  GET /forecast: is new, and open to everybody"]),
    ("a field renamed", [("mine: bool }", "own: bool }")], ["  BREAKS GET /notes: answer[].mine: is gone", "  GET /notes: answer[].own: is new"]),
    ("a new field that must be sent", [("tags: [str(1..20)](..10) = [] }", "tags: [str(1..20)](..10) = [], color: str }"), ("    body.apply(n)\n", "    if body.has(\"title\") { n.title = body.title }\n")], ["  BREAKS POST /notes: body.color: is new and must be sent (str)"]),
    ("a new parameter", [("limit: int(1..100) = 20)", "limit: int(1..100) = 20, from: int = 0)")], ["  GET /notes: parameter from is new and may be left out"]),
    ("a smaller limit and another default", [("limit: int(1..100) = 20)", "limit: int(1..50) = 10)")], ["  BREAKS GET /notes: parameter limit: value 1..100 -> 1..50", "  BREAKS GET /notes: parameter limit: without it: 20 -> 10"]),
    ("another status", [("-> 201 NoteOut", "-> NoteOut")], ["  BREAKS POST /notes: status 201 -> 200"]),
    ("a new refusal", [("    n.delete()", "    if n.stars > 0 { fail(409, \"this note has stars\") }\n    n.delete()")], ["  BREAKS DELETE /notes/{id}: now refuses with 409 \"this note has stars\" if Note.stars >= 1"]),
    ("another status of a refusal", [("fail(502, \"no weather today\")", "fail(503, \"no weather today\")")], ["  BREAKS GET /weather: answers 503 \"no weather today\" where it answered 502 \"no weather today\""]),
    ("another type in an answer", [("struct NoteOut { id: int", "struct NoteOut { id: str"), ("NoteOut(n.id,", "NoteOut(str(n.id),")], ["  BREAKS POST /notes, GET /notes/{id}, PATCH /notes/{id}: answer.id: int -> str"]),
    ("a smaller body", [("data=\"data\")", "data=\"data\", max_body=1000)")], ["  BREAKS serve: max_body: not given -> 1000"]),
]


def run(args, env=None):
    return subprocess.run(["sh", tool] + args, capture_output=True, text=True, timeout=120, env=env)


def one(case):
    name, edits, want = case[:3]
    texts = []
    text = base
    for step in [case[3] if len(case) > 3 else [], edits]:
        for a, b in step:
            if a not in text:
                return name, "the text to replace is not there: " + a, ""
            text = text.replace(a, b)
        texts.append(text)
    with tempfile.TemporaryDirectory() as t:
        paths = [os.path.join(t, d, "base.zepto") for d in ("old", "new")]
        for p, text in zip(paths, texts):
            os.mkdir(os.path.dirname(p))
            open(p, "w").write(text)
        r = run(paths)
    out = r.stdout
    said = [re.sub(r" \((old|new) [^()]*\)$", "", l) for l in out.split("\n")]
    why = ""
    if r.returncode not in (0, 1) or r.stderr:
        why = f"exit code {r.returncode}: {r.stderr}"
    elif want == NONE:
        why = "" if out.startswith("No difference") and r.returncode == 0 else "a difference is reported"
    elif want == SAME:
        why = "" if out.startswith("Also, not looked into: ") and r.returncode == 1 else "more than the counts"
    elif want is not None:
        gone = [l for l in want if l not in said]
        why = "" if not gone else "not said: " + "\n          ".join(gone)
    return name, why, out


def command():
    """The command itself: usage, trouble, --json, and nothing left behind."""
    p = os.path.join(here, "base.zepto")
    out = []
    with tempfile.TemporaryDirectory() as t:
        tmp = os.path.join(t, "tmp dir")
        os.mkdir(tmp)
        env = dict(os.environ, TMPDIR=tmp)
        bad = os.path.join(t, "bad.zepto")
        open(bad, "w").write(base.replace("let day = 86400", "let day = nothing"))
        new = os.path.join(t, "new program.zepto")
        open(new, "w").write(base.replace(", stars: int = 0 }", " }"))
        for args, code, text in [([], 2, "usage: "), ([p], 2, "usage: "), ([p, p, p], 2, "usage: "), ([p, bad], 2, "the new program does not compile"),
                                 ([bad, p], 2, "the old program does not compile"), ([p, os.path.join(t, "none")], 2, "no such file"), (["--json", p], 2, "usage: ")]:
            r = run(args, env)
            if r.returncode != code or text not in r.stderr or r.stdout:
                out.append(f"{args}: exit code {r.returncode}, {r.stderr!r}, {r.stdout!r}")
        r = run(["--json", p, new], env)
        d = json.loads(r.stdout)
        if r.returncode != 1 or list(d) != ["diff", "data", "rights", "interface", "other", "recording"] or d["data"][0]["what"] != "Note.stars":
            out.append("--json: " + r.stdout)
        if json.loads(run(["--json", p, p], env).stdout) != {"diff": 1, "data": [], "rights": [], "interface": [], "other": {}, "recording": None}:
            out.append("--json of no difference")
        if os.listdir(tmp):
            out.append("left behind: " + str(os.listdir(tmp)))
    return "the command", "\n".join(out), ""


names = [a for a in sys.argv[1:] if a != "-v"]
verbose = "-v" in sys.argv
bad = 0
with cf.ThreadPoolExecutor(3) as ex:
    done = [ex.submit(one, c) for c in cases if not names or c[0] in names] + ([] if names else [ex.submit(command)])
    for d in done:
        name, why, out = d.result()
        print("ok  " if not why else "FAIL", name)
        if why:
            bad += 1
            print("     ", why)
        if verbose or why:
            print("      | " + out.rstrip("\n").replace("\n", "\n      | "))
print(f"{len(done)} cases, {bad} failed")
sys.exit(1 if bad else 0)
