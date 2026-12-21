"""End-to-end differential tests vs Go 0.2.6 for native tables, journal, schema,
migrates, regex rules, and passwords (Step 7 Track A).

Usage:
    Linux (full differential vs Go 0.2.6 + Go<->Native interchange):
        python3 tests/native/webtables.py build/zepto
    macOS (native-only on Apple Silicon):
        python3 tests/native/webtables.py build/zepto-darwin --native-only

Ends with WEBTABLES OK or WEBTABLES FAILED."""
import json, os, re, shutil, signal, socket, subprocess, sys, tempfile, time
import urllib.error, urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import webdiff

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
POLLS_DIR = os.path.join(ROOT, "examples", "polls")


def http_req(port, method, path, body=None, headers=None):
    data = None
    hdrs = dict(headers or {})
    if body is not None:
        if isinstance(body, (dict, list, int, bool)):
            data = json.dumps(body).encode("utf-8")
            hdrs.setdefault("Content-Type", "application/json")
        elif isinstance(body, str):
            data = body.encode("utf-8")
        else:
            data = body
    req = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data, headers=hdrs, method=method)
    try:
        with urllib.request.urlopen(req, timeout=10) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()


class Srv:
    def __init__(self, exe, data_dir):
        self.exe = exe
        self.data_dir = data_dir
        self.port = webdiff.free_port()
        self.out = tempfile.TemporaryFile()
        self.err = tempfile.TemporaryFile()
        self.p = subprocess.Popen([exe, str(self.port), data_dir], stdout=self.out, stderr=self.err)
        for _ in range(200):
            if self.p.poll() is not None:
                self.err.seek(0)
                raise RuntimeError(f"server exited ({self.p.returncode}): {self.err.read().decode('utf-8', 'replace')}")
            try:
                s = socket.create_connection(("127.0.0.1", self.port), timeout=0.5)
                s.close()
                return
            except OSError:
                time.sleep(0.03)
        raise RuntimeError(f"server did not start: {exe}")

    def stop(self):
        if self.p.poll() is None:
            self.p.send_signal(signal.SIGTERM)
            try:
                self.p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self.p.kill()
                self.p.wait()
        self.out.seek(0)
        self.err.seek(0)
        out, err = self.out.read(), self.err.read()
        self.out.close()
        self.err.close()
        return self.p.returncode, out, err


def build(zepto, src_or_dir, out_path, native=True):
    cmd = [zepto, "build"]
    if native:
        cmd.append("--native")
    cmd += [src_or_dir, "-o", out_path]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"build failed ({cmd}): {r.stderr}")


class Checker:
    def __init__(self):
        self.ok = 0
        self.bad = 0

    def check(self, cond, label, detail=""):
        if cond:
            self.ok += 1
        else:
            self.bad += 1
            print(f"FAIL [{label}]: {detail}")


# ---------------------------------------------------------------------------
# 1. examples/polls end-to-end (+ Go <-> Native cross-open & password parity)
# ---------------------------------------------------------------------------
def test_polls(zepto, native_only, tmp, c):
    nat_bin = os.path.join(tmp, "polls_nat")
    build(zepto, POLLS_DIR, nat_bin, native=True)
    ref_bin = None
    if not native_only:
        ref_bin = os.path.join(tmp, "polls_ref")
        build(zepto, POLLS_DIR, ref_bin, native=False)

    def run_flow(bin_path, data_dir, tag):
        s = Srv(bin_path, data_dir)
        try:
            st, b = http_req(s.port, "GET", "/health")
            c.check(st == 200 and b == b"ok", f"{tag} health", (st, b))

            # Bad username (fails regex "[a-z0-9]+") -> 400
            st, b = http_req(s.port, "POST", "/register", {"username": "Bad Name", "password": "correct horse"})
            c.check(st == 400 and b"must match [a-z0-9]+" in b, f"{tag} bad regex username", (st, b))

            # Register ann and bob
            st, b = http_req(s.port, "POST", "/register", {"username": "ann", "password": "correct horse"})
            c.check(st == 201 and json.loads(b) == {"id": 1}, f"{tag} register ann", (st, b))
            st, b = http_req(s.port, "POST", "/register", {"username": "ann", "password": "other pass123"})
            c.check(st == 409, f"{tag} duplicate username", (st, b))
            st, b = http_req(s.port, "POST", "/register", {"username": "bob", "password": "second horse"})
            c.check(st == 201 and json.loads(b) == {"id": 2}, f"{tag} register bob", (st, b))

            # Login wrong password -> 401; right -> 200 + token
            st, _ = http_req(s.port, "POST", "/login", {"username": "ann", "password": "wrong password"})
            c.check(st == 401, f"{tag} wrong password", st)
            st, b = http_req(s.port, "POST", "/login", {"username": "ann", "password": "correct horse"})
            c.check(st == 200, f"{tag} login ann", (st, b))
            ann_tok = json.loads(b)["token"]
            st, b = http_req(s.port, "POST", "/login", {"username": "bob", "password": "second horse"})
            bob_tok = json.loads(b)["token"]
            ann_h = {"Authorization": f"Bearer {ann_tok}"}
            bob_h = {"Authorization": f"Bearer {bob_tok}"}

            # Create two polls
            st, b = http_req(s.port, "POST", "/polls", {"question": "Tea?", "options": ["yes", "no"]}, ann_h)
            c.check(st == 201, f"{tag} create poll 1", (st, b))
            p1 = json.loads(b)["id"]
            st, b = http_req(s.port, "POST", "/polls", {"question": "Coffee?", "options": ["latte", "black"]}, ann_h)
            c.check(st == 201, f"{tag} create poll 2", (st, b))
            p2 = json.loads(b)["id"]

            # Vote + duplicate compound unique(poll_id, user_id) -> 409
            st, _ = http_req(s.port, "POST", f"/polls/{p1}/votes", {"option": 1}, ann_h)
            c.check(st == 204, f"{tag} ann vote", st)
            st, b = http_req(s.port, "POST", f"/polls/{p1}/votes", {"option": 0}, ann_h)
            c.check(st == 409 and b"already taken together" in b, f"{tag} duplicate vote 409", (st, b))
            st, _ = http_req(s.port, "POST", f"/polls/{p1}/votes", {"option": 1}, bob_h)
            c.check(st == 204, f"{tag} bob vote", st)

            # Query & HTML page
            st, b = http_req(s.port, "GET", "/polls?q=tea")
            c.check(st == 200 and json.loads(b)[0]["votes"] == [0, 2], f"{tag} list polls", (st, b))
            st, b = http_req(s.port, "GET", f"/polls/{p1}/page")
            c.check(st == 200 and b"<h1>Tea?</h1>" in b and b"<li>no: 2</li>" in b, f"{tag} html page", (st, b))

            # Non-owner delete -> 403; owner close -> 204; vote on closed -> 409; owner delete cascades votes -> 204
            st, _ = http_req(s.port, "DELETE", f"/polls/{p1}", headers=bob_h)
            c.check(st == 403, f"{tag} bob delete 403", st)
            st, _ = http_req(s.port, "PATCH", f"/polls/{p1}", {"open": False}, ann_h)
            c.check(st == 204, f"{tag} close poll", st)
            st, _ = http_req(s.port, "POST", f"/polls/{p1}/votes", {"option": 0}, bob_h)
            c.check(st == 409, f"{tag} closed poll vote 409", st)
            st, _ = http_req(s.port, "DELETE", f"/polls/{p1}", headers=ann_h)
            c.check(st == 204, f"{tag} delete poll 1 cascade", st)
            st, _ = http_req(s.port, "DELETE", f"/polls/{p1}", headers=ann_h)
            c.check(st == 404, f"{tag} deleted poll 404", st)
            return ann_tok
        finally:
            rc, _, err = s.stop()
            c.check(rc == 0, f"{tag} clean stop", (rc, err))

    nat_dir = os.path.join(tmp, "polls_nat_data")
    ann_tok = run_flow(nat_bin, nat_dir, "polls-nat")

    # Restart native on same data dir and verify persistence + existing token + login
    s = Srv(nat_bin, nat_dir)
    try:
        st, b = http_req(s.port, "GET", "/polls")
        ps = json.loads(b)
        c.check(st == 200 and len(ps) == 1 and ps[0]["question"] == "Coffee?", "polls-nat restart polls", (st, b))
        st, b = http_req(s.port, "POST", "/login", {"username": "ann", "password": "correct horse"})
        c.check(st == 200 and "token" in json.loads(b), "polls-nat restart login", (st, b))
        # Folder lock refuses a second instance on same data dir
        p2 = subprocess.run([nat_bin, str(webdiff.free_port()), nat_dir], capture_output=True, text=True, timeout=5)
        c.check(p2.returncode != 0 and "another program is running on this data folder" in p2.stderr,
                "folder lock refuses 2nd instance", (p2.returncode, p2.stderr))
    finally:
        s.stop()

    if ref_bin:
        # Go <-> Native data dir & password hash cross-interchange!
        # 1. Open Native-written data dir with Go 0.2.6: verify existing polls, login with Native-hashed password, register new user with Go-hashed password
        s_go = Srv(ref_bin, nat_dir)
        try:
            st, b = http_req(s_go.port, "GET", "/polls")
            c.check(st == 200 and len(json.loads(b)) == 1 and json.loads(b)[0]["question"] == "Coffee?",
                    "Go opens Native tables.jsonl", (st, b))
            st, b = http_req(s_go.port, "POST", "/login", {"username": "ann", "password": "correct horse"})
            c.check(st == 200 and "token" in json.loads(b), "Go checks Native password hash", (st, b))
            st, b = http_req(s_go.port, "POST", "/register", {"username": "carol", "password": "go password 99"})
            c.check(st == 201, "Go registers carol on Native dir", (st, b))
        finally:
            s_go.stop()

        # 2. Re-open Go-updated data dir with Native: verify Native checks Go-hashed password!
        s_nat = Srv(nat_bin, nat_dir)
        try:
            st, b = http_req(s_nat.port, "POST", "/login", {"username": "carol", "password": "go password 99"})
            c.check(st == 200 and "token" in json.loads(b), "Native checks Go password hash", (st, b))
            st, _ = http_req(s_nat.port, "POST", "/login", {"username": "carol", "password": "wrong password"})
            c.check(st == 401, "Native rejects wrong Go password", st)
        finally:
            s_nat.stop()


# ---------------------------------------------------------------------------
# 2. Comprehensive table operations differential suite
# ---------------------------------------------------------------------------
TABLE_SVC = r'''
enum Kind { Alpha, Beta }
struct Part {
    label: str(1..20, "[a-z0-9_-]+")
    qty: int(0..100)
    fn bump(self) { self.qty += 1 }
    fn peek(self) -> int { return self.qty }
}
struct PatchItem { name: str(1..30), score: float }

table Group {
    slug: str(1..20, "[a-z0-9-]+") unique
    title: str
}

table Item {
    group_id: Group.id cascade
    name: str(1..30)
    kind: Kind = Alpha
    score: float = 0.0
    tags: [str] = []
    counts: {str: int} = {}
    flags: {str} = set()
    parts: [Part] = []
    opt_part: Part? = none
    unique(group_id, name)
}

table RefNoCascade {
    item_id: Item.id
}

route GET "/health" -> str { return "ok" }

route POST "/groups" (slug: str = body, title: str = body) -> 201 Group {
    return Group.add(slug=slug, title=title)
}

route DELETE "/groups/{id}" (id: int) {
    let g = Group.get(id) ?? fail(404, "no group")
    g.delete()
}

route POST "/items" (group_id: int = body, name: str = body, kind: Kind = body, score: float = body) -> 201 Item {
    return Item.add(group_id=group_id, name=name, kind=kind, score=score)
}

route GET "/items/stats" (group_id: int? = none) -> {str: int} {
    let all_n = len(Item)
    let cnt = if group_id != none { Item.count(group_id=group_id!) } else { Item.count() }
    let alphas = Item.count(kind=Alpha)
    let found = [r.id for r in Item]
    let last2 = len(Item[-2:])
    return {"len": all_n, "cnt": cnt, "alphas": alphas, "iter": len(found), "last2": last2}
}

route GET "/items/find" (name: str) -> int? {
    let r = Item.find(name=name)
    return if r != none { r!.id } else { none }
}

route PATCH "/items/{id}" (id: int, body: partial PatchItem) -> Item {
    let r = Item.get(id) ?? fail(404, "no item")
    body.apply(r)
    return r
}

route POST "/items/{id}/mutate" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    # Write isolation: mutating local list after assigning into row must not affect row
    let src = ["a", "b"]
    r.tags = src
    src.append("LEAK")
    # Read isolation: mutating list/part read from row must not affect row
    let copy_tags = r.tags
    copy_tags.append("READ_LEAK")
    # Augmented assign on list & set + map set + nested struct method
    r.tags += ["c"]
    r.flags |= {"f1", "f2"}
    r.counts["k"] = 5
    r.counts["k"] += 2
    r.parts.append(Part("p1", 10))
    r.parts[0].bump()
    let pval = r.parts[0].peek()
    let mut_sum = 0
    for p in r.parts {
        p.qty = 999 # loop element copy must not mutate row
        mut_sum += p.qty
    }
    return f"{r.tags}|{len(copy_tags)}|{len(r.flags)}|{r.counts['k']}|{r.parts[0].qty}|{pval}|{mut_sum}"
}

route POST "/items/{id}/bad_deep" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    r.parts[0].qty = 101
    return "oops"
}

route POST "/items/{id}/bad_regex_deep" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    r.opt_part = Part("BAD LABEL!", 5)
    return "oops"
}

route POST "/items/{id}/rollback_fail" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    r.name = "temp-name"
    r.tags.append("temp-tag")
    fail(400, "abort tx")
}

route POST "/items/{id}/rollback_500" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    r.name = "crash-name"
    let z = 0
    return str(1 // z)
}

route POST "/items/{id}/try_giveup" (id: int) -> str {
    let r = Item.get(id) ?? fail(404, "no item")
    let caught = ""
    try {
        r.tags[99] = "boom"
    } catch e {
        caught = e
    }
    r.tags.append("after-try")
    return f"{len(caught) > 0}|{r.tags}"
}

route GET "/items/{id}/try_giveup_events" (id: int) -> Events {
    let r = Item.get(id) ?? fail(404, "no item")
    try {
        r.tags[99] = "boom"
    } catch e {
        send("caught")
    }
    send("after")
}

route POST "/refs/{item_id}" (item_id: int) -> 201 RefNoCascade {
    return RefNoCascade.add(item_id=item_id)
}

route DELETE "/items/{id}" (id: int) {
    let r = Item.get(id) ?? fail(404, "no item")
    r.delete()
}

route GET "/items/{id}" (id: int) -> Item {
    return Item.get(id) ?? fail(404, "no item")
}

route GET "/gc_stress" -> int {
    # Trigger multiple GC cycles while tables hold live rows
    let acc = 0
    for i in range(4000) {
        let s = f"garbage-{i}-" + "x" * 200
        acc += len(s)
    }
    return len(Item) + len(Group) + (acc * 0)
}

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''


def test_table_ops(zepto, native_only, tmp, c):
    src = os.path.join(tmp, "table_svc.zepto")
    with open(src, "w") as f:
        f.write(TABLE_SVC)
    nat_bin = os.path.join(tmp, "table_nat")
    build(zepto, src, nat_bin, native=True)
    srvs = [("nat", Srv(nat_bin, os.path.join(tmp, "table_nat_d")))]
    if not native_only:
        ref_bin = os.path.join(tmp, "table_ref")
        build(zepto, src, ref_bin, native=False)
        srvs.insert(0, ("ref", Srv(ref_bin, os.path.join(tmp, "table_ref_d"))))

    steps = [
        ("add group 1", "POST", "/groups", {"slug": "g-1", "title": "First"}, 201),
        ("add group bad slug regex", "POST", "/groups", {"slug": "BAD SLUG", "title": "No"}, 409),
        ("add group dup slug", "POST", "/groups", {"slug": "g-1", "title": "Dup"}, 409),
        ("add group 2", "POST", "/groups", {"slug": "g-2", "title": "Second"}, 201),
        ("add item bad ref", "POST", "/items", {"group_id": 999, "name": "x", "kind": "Alpha", "score": 1.0}, 409),
        ("add item 1", "POST", "/items", {"group_id": 1, "name": "one", "kind": "Alpha", "score": 1.5}, 201),
        ("add item dup compound unique", "POST", "/items", {"group_id": 1, "name": "one", "kind": "Beta", "score": 2.0}, 409),
        ("add item 2", "POST", "/items", {"group_id": 1, "name": "two", "kind": "Beta", "score": -0.0}, 201),
        ("add item 3", "POST", "/items", {"group_id": 2, "name": "one", "kind": "Alpha", "score": 3.0}, 201),
        ("stats all", "GET", "/items/stats", None, 200),
        ("stats g1", "GET", "/items/stats?group_id=1", None, 200),
        ("find two", "GET", "/items/find?name=two", None, 200),
        ("find missing", "GET", "/items/find?name=nope", None, 200),
        ("partial apply valid", "PATCH", "/items/1", {"score": 4.25}, 200),
        ("partial apply dup name 409", "PATCH", "/items/1", {"name": "two"}, 409),
        ("mutate isolation + augassign + method", "POST", "/items/1/mutate", None, 200),
        ("bad deep range rule 409", "POST", "/items/1/bad_deep", None, 409),
        ("bad deep regex rule 409", "POST", "/items/1/bad_regex_deep", None, 409),
        ("item 1 unchanged after 409", "GET", "/items/1", None, 200),
        ("rollback on 400 fail", "POST", "/items/1/rollback_fail", None, 400),
        ("rollback on 500 div0", "POST", "/items/1/rollback_500", None, 500),
        ("item 1 intact after rollbacks", "GET", "/items/1", None, 200),
        ("try + table_give_up", "POST", "/items/1/try_giveup", None, 200),
        ("try + table_give_up + Events send", "GET", "/items/1/try_giveup_events", None, 200),
        ("gc stress keeps tables alive", "GET", "/gc_stress", None, 200),
        ("add non-cascade ref to item 1", "POST", "/refs/1", None, 201),
        ("delete referenced item 1 blocked 409", "DELETE", "/items/1", None, 409),
        ("delete group 2 cascades item 3", "DELETE", "/groups/2", None, 204),
        ("stats after cascade delete", "GET", "/items/stats", None, 200),
    ]

    try:
        for label, method, path, body, want_st in steps:
            res = [http_req(s.port, method, path, body) for _, s in srvs]
            for (tag, _), (st, b) in zip(srvs, res):
                c.check(st == want_st, f"ops {tag} {label} status", (st, want_st, b[:200]))
            if len(res) == 2:
                c.check(res[0] == res[1], f"ops diff {label}", (res[0], res[1]))
            else:
                st, b = res[0]
                if label == "mutate isolation + augassign + method":
                    c.check(b == b"['a', 'b', 'c']|3|2|7|11|11|999", f"ops nat {label} body", b)
                elif label == "try + table_give_up":
                    c.check(b == b"true|['a', 'b', 'c', 'after-try']", f"ops nat {label} body", b)
                elif label == "try + table_give_up + Events send":
                    c.check(b == b"data: caught\n\ndata: after\n\n", f"ops nat {label} body", b)
                elif label == "gc stress keeps tables alive":
                    c.check(b == b"5", f"ops nat {label} body", b)
    finally:
        for tag, s in srvs:
            rc, _, err = s.stop()
            c.check(rc == 0, f"ops {tag} clean stop", (rc, err))


# ---------------------------------------------------------------------------
# 3. Schema evolution (`was`, `drop`, `migrate` with `old`, one-time `migrate`)
#    + Go <-> Native interchange
# ---------------------------------------------------------------------------
SCHEMA_V1 = r'''
table Todo {
    name: str
    minutes: int
    obsolete: str = "x"
}
table Legacy { note: str }

route GET "/health" -> str { return "ok" }
route GET "/seed" -> str {
    Todo.add(name="alpha", minutes=30)
    Todo.add(name="beta", minutes=90)
    Legacy.add(note="bye")
    return "ok"
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''

SCHEMA_V2 = r'''
let DEF_TAGS = ["migrated"]
struct OldTodo { minutes: int }

table Task was Todo {
    title: str was name
    hours: float
    tags: [str] = DEF_TAGS
}
drop Task.obsolete
drop Legacy

migrate "minutes to hours" (row: Task, old: OldTodo) {
    row.hours = old.minutes / 60.0
}

migrate "add summary" {
    Task.add(title="summary", hours=float(len(Task)))
}

route GET "/health" -> str { return "ok" }
route GET "/all" -> [Task] { return [t for t in Task] }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''


def test_schema_migration(zepto, native_only, tmp, c):
    v1_src = os.path.join(tmp, "v1.zepto")
    v2_src = os.path.join(tmp, "v2.zepto")
    open(v1_src, "w").write(SCHEMA_V1)
    open(v2_src, "w").write(SCHEMA_V2)

    v1_nat = os.path.join(tmp, "v1_nat")
    v2_nat = os.path.join(tmp, "v2_nat")
    build(zepto, v1_src, v1_nat, native=True)
    build(zepto, v2_src, v2_nat, native=True)

    want = [
        {"id": 1, "title": "alpha", "hours": 0.5, "tags": ["migrated"]},
        {"id": 2, "title": "beta", "hours": 1.5, "tags": ["migrated"]},
        {"id": 3, "title": "summary", "hours": 2.0, "tags": ["migrated"]},
    ]

    # Native v1 -> Native v2 -> Native v2 restart
    d_nat = os.path.join(tmp, "mig_nat_d")
    s = Srv(v1_nat, d_nat)
    st, b = http_req(s.port, "GET", "/seed")
    c.check(st == 200 and b == b"ok", "schema nat v1 seed", (st, b))
    s.stop()

    s = Srv(v2_nat, d_nat)
    st, b = http_req(s.port, "GET", "/all")
    c.check(st == 200 and json.loads(b) == want, "schema nat v1->v2 migrate", (st, b))
    s.stop()

    s = Srv(v2_nat, d_nat)
    st, b = http_req(s.port, "GET", "/all")
    c.check(st == 200 and json.loads(b) == want, "schema nat v2 restart idempotent", (st, b))
    s.stop()

    if not native_only:
        v1_ref = os.path.join(tmp, "v1_ref")
        v2_ref = os.path.join(tmp, "v2_ref")
        build(zepto, v1_src, v1_ref, native=False)
        build(zepto, v2_src, v2_ref, native=False)

        # Go v1 -> Native v2 -> Go v2 (full cross-engine migration & reload!)
        d_cross = os.path.join(tmp, "mig_cross_d")
        s = Srv(v1_ref, d_cross)
        st, _ = http_req(s.port, "GET", "/seed")
        c.check(st == 200, "schema Go v1 seed", st)
        s.stop()

        s = Srv(v2_nat, d_cross)
        st, b = http_req(s.port, "GET", "/all")
        c.check(st == 200 and json.loads(b) == want, "schema Go v1 -> Native v2", (st, b))
        s.stop()

        s = Srv(v2_ref, d_cross)
        st, b = http_req(s.port, "GET", "/all")
        c.check(st == 200 and json.loads(b) == want, "schema Native v2 -> Go v2", (st, b))
        s.stop()


# ---------------------------------------------------------------------------
# 4. Non-serve CLI tables & pre-serve table refusal
# ---------------------------------------------------------------------------
CLI_TABLES = r'''
table Note { title: str unique, tags: [str] = [] }
fn main() {
    let a = Note.add(title="hello", tags=["x"])
    let b = Note.add(title="world")
    a.tags.append("y")
    print(len(Note), Note.count(title="hello"), Note.get(b.id)!.title, a.tags)
    try {
        Note.add(title="hello")
    } catch e {
        print("dup:", e)
    }
    b.delete()
    print([n.title for n in Note])
}
'''

PRE_SERVE_BAD = r'''
table Note { title: str }
route GET "/health" -> str { return "ok" }
fn main() {
    Note.add(title="too early")
    serve(port=int(args()[0]), data=args()[1])
}
'''


def test_cli_and_preserve(zepto, native_only, tmp, c):
    cli_src = os.path.join(tmp, "cli.zepto")
    open(cli_src, "w").write(CLI_TABLES)
    cli_nat = os.path.join(tmp, "cli_nat")
    build(zepto, cli_src, cli_nat, native=True)
    rn = subprocess.run([cli_nat], capture_output=True, text=True)
    want_out = "2 1 world ['x', 'y']\ndup: this title is already taken\n['hello']\n"
    c.check(rn.returncode == 0 and rn.stdout == want_out, "CLI in-memory tables", (rn.returncode, rn.stdout, rn.stderr))
    if not native_only:
        cli_ref = os.path.join(tmp, "cli_ref")
        build(zepto, cli_src, cli_ref, native=False)
        rr = subprocess.run([cli_ref], capture_output=True, text=True)
        c.check(rn.stdout == rr.stdout and rn.returncode == rr.returncode, "CLI tables diff vs Go", (rn.stdout, rr.stdout))

    pre_src = os.path.join(tmp, "preserve.zepto")
    open(pre_src, "w").write(PRE_SERVE_BAD)
    pre_nat = os.path.join(tmp, "pre_nat")
    build(zepto, pre_src, pre_nat, native=True)
    rp = subprocess.run([pre_nat, "0", os.path.join(tmp, "pre_d")], capture_output=True, text=True)
    c.check(rp.returncode != 0 and "used before serve() has read the stored rows" in rp.stderr,
            "table used before serve() refused", (rp.returncode, rp.stderr))


# ---------------------------------------------------------------------------
# 5. Test-helper reachability regressions (F1 & F2 from review-tables-int)
# ---------------------------------------------------------------------------
def test_helper_reachability(zepto, native_only, tmp, c):
    # F1: multi-file project with transitive test-only helpers (direct + fn value) and test-only struct method calling call()
    f1_dir = os.path.join(tmp, "f1_pkg")
    os.makedirs(f1_dir, exist_ok=True)
    open(os.path.join(f1_dir, "app.zepto"), "w").write(r'''
table Item { name: str }
route GET "/ok" () -> str { return "ok" }
fn ok_def() -> int { return 42 }
fn use_ok_def(x: int = ok_def()) -> int { return x }
fn main() { print("ran", use_ok_def()) }
''')
    open(os.path.join(f1_dir, "tests.zepto"), "w").write(r'''
struct TestHelper {
    prefix: str
    fn get_ok(self) -> int {
        return call("GET", self.prefix).status
    }
}
fn helper_inner() -> int {
    let r = call("GET", "/ok")
    assert r.status == 200
    return r.status
}
fn helper_outer() -> int { return helper_inner() }
fn helper_fnval() -> int {
    let f = helper_inner
    return f()
}
fn helper_method() -> int {
    let h = TestHelper("/ok")
    return h.get_ok()
}
test "t" {
    assert helper_outer() == 200
    assert helper_fnval() == 200
    assert helper_method() == 200
}
''')
    f1_nat = os.path.join(tmp, "f1_nat")
    build(zepto, f1_dir, f1_nat, native=True)
    rn = subprocess.run([f1_nat], capture_output=True, text=True)
    c.check(rn.returncode == 0 and rn.stdout == "ran 42\n", "F1 transitive test helpers & methods + F2 ok default", (rn.returncode, rn.stdout, rn.stderr))
    if not native_only:
        f1_ref = os.path.join(tmp, "f1_ref")
        build(zepto, f1_dir, f1_ref, native=False)
        rr = subprocess.run([f1_ref], capture_output=True, text=True)
        c.check(rn.stdout == rr.stdout and rn.returncode == rr.returncode, "F1 diff vs Go", (rn.stdout, rr.stdout))

    # F2a: reachable function default param calling call(...) builds and matches Go
    f2a_src = os.path.join(tmp, "f2a.zepto")
    open(f2a_src, "w").write(r'''
fn bad_def() -> int { return call("GET", "/x").status }
fn use_def(x: int = bad_def()) -> int { return x }
route GET "/x" () -> str { return "ok" }
fn main() { print(use_def()) }
''')
    f2a_nat = os.path.join(tmp, "f2a_nat")
    build(zepto, f2a_src, f2a_nat, native=True)
    r2a = subprocess.run([f2a_nat], capture_output=True, text=True)
    c.check(r2a.returncode == 0 and r2a.stdout == "200\n", "F2a reachable fn default param calling call() runs", (r2a.returncode, r2a.stdout, r2a.stderr))
    if not native_only:
        f2a_ref = os.path.join(tmp, "f2a_ref")
        build(zepto, f2a_src, f2a_ref, native=False)
        r2a_ref = subprocess.run([f2a_ref], capture_output=True, text=True)
        c.check(r2a.stdout == r2a_ref.stdout and r2a.returncode == r2a_ref.returncode, "F2a diff vs Go", (r2a.stdout, r2a_ref.stdout))

    # F2b: reachable method default param calling call(...) builds and matches Go
    f2b_src = os.path.join(tmp, "f2b.zepto")
    open(f2b_src, "w").write(r'''
fn bad_mdef() -> int { return call("GET", "/x").status }
struct Box {
    n: int
    fn get_or(self, x: int = bad_mdef()) -> int { return self.n + x }
}
route GET "/x" () -> str { return "ok" }
fn main() {
    let b = Box(1)
    print(b.get_or())
}
''')
    f2b_nat = os.path.join(tmp, "f2b_nat")
    build(zepto, f2b_src, f2b_nat, native=True)
    r2b = subprocess.run([f2b_nat], capture_output=True, text=True)
    c.check(r2b.returncode == 0 and r2b.stdout == "201\n", "F2b reachable method default param calling call() runs", (r2b.returncode, r2b.stdout, r2b.stderr))
    if not native_only:
        f2b_ref = os.path.join(tmp, "f2b_ref")
        build(zepto, f2b_src, f2b_ref, native=False)
        r2b_ref = subprocess.run([f2b_ref], capture_output=True, text=True)
        c.check(r2b.stdout == r2b_ref.stdout and r2b.returncode == r2b_ref.returncode, "F2b diff vs Go", (r2b.stdout, r2b_ref.stdout))


def main():
    if len(sys.argv) < 2:
        print("usage: webtables.py path/to/zepto [--native-only]")
        sys.exit(2)
    zepto = os.path.abspath(sys.argv[1])
    native_only = "--native-only" in sys.argv[2:]
    c = Checker()
    tmp = tempfile.mkdtemp(prefix="webtables-")
    try:
        test_polls(zepto, native_only, tmp, c)
        test_table_ops(zepto, native_only, tmp, c)
        test_schema_migration(zepto, native_only, tmp, c)
        test_cli_and_preserve(zepto, native_only, tmp, c)
        test_helper_reachability(zepto, native_only, tmp, c)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"webtables ({'native-only' if native_only else 'diff vs Go'}): {c.ok} passed, {c.bad} failed")
    print("WEBTABLES OK" if c.bad == 0 else "WEBTABLES FAILED")
    sys.exit(0 if c.bad == 0 else 1)


if __name__ == "__main__":
    main()
