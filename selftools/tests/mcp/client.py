#!/usr/bin/env python3
"""A client for `zepto mcp`: drives every tool with right, wrong and hostile messages.
   client.py [GROUP...]     from the root of the repository, with build/zc; on the Mac through wt/bin/memcap
Each group has a server and a project folder of its own; the groups run at the same time. Exit code 1 if anything fails."""
import json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from measure_context import estimate
META = {"io.modelcontextprotocol/protocolVersion": "2026-07-28", "io.modelcontextprotocol/clientCapabilities": {}}
PROGRAMS = {
    "hello.zepto": 'fn main() { print("hello", len(args()))\n for a in args() { print("[" + a + "]") }\n print(read_all(), end="") }\n',
    "bad.zepto": 'fn main() {\n    let x: int = "text"\n    print(y)\n}\n',
    "syntax.zepto": "fn main() {\n    let = 1\n}\n",
    "ugly.zepto": "fn main() {\n  let x=1\n  print( x )\n}\n",
    "endless.zepto": 'fn main() {\n    eprint("started")\n    let n = 0\n    while true { n = (n + 1) % 7 }\n}\n',
    "memory.zepto": 'fn main() {\n    let xs: [str] = []\n    let n = 0\n    while true {\n        n += 1\n        xs.append("x" * 1000000 + str(n))\n    }\n}\n',
    "loud.zepto": 'fn main() { for i in range(200000) { print(f"line {i}") } }\n',
    "forever.zepto": 'fn main() { while true { print("line after line after line") } }\n',
    "exit3.zepto": 'fn main() { print("out")\n eprint("err")\n exit(3) }\n',
    "deep.zepto": "fn f(n: int) -> int { return f(n + 1) + 1 }\nfn main() { print(f(0)) }\n",
    "env.zepto": 'fn main() { print(env("SECRET_KEY") ?? "no secret", env("HOME") != none) }\n',
    "bytes.zepto": 'fn main() { print("a" + bytes([255, 0, 27]) + "b") }\n',
    "tests.zepto": 'fn main() {}\ntest "good" { assert 1 == 1 }\ntest "wrong sum" { assert 1 + 1 == 3 }\n',
}

class Failed(Exception): pass
def check(ok, what):
    if not ok: raise Failed(what)
def alive(pattern):  # the processes whose command line holds the pattern
    if not os.path.isdir("/proc/self"): return subprocess.run(["pgrep", "-f", pattern], capture_output=True, text=True).stdout.split()
    out = []
    for p in filter(str.isdigit, os.listdir("/proc")):
        try: line = open(f"/proc/{p}/cmdline", "rb").read().replace(b"\0", b" ").decode("utf8", "replace")
        except OSError: continue
        if re.search(pattern, line): out.append(p)
    return out

class Server:
    def __init__(self, era="old", folder=None, env=None, start=None):
        self.top = os.path.realpath(tempfile.mkdtemp(prefix="mcp test ")); self.dir = folder or self.top + "/project"  # the space is meant
        os.makedirs(self.dir, exist_ok=True); self.tmp = self.top + "/tmp"; os.makedirs(self.tmp, exist_ok=True)
        for f, t in PROGRAMS.items(): self.write(f, t)
        self.era, self.n, self.got, self.lines, self.cond = era, 0, {}, [], threading.Condition()
        self.p = subprocess.Popen(["sh", ROOT + "/selftools/mcp.sh", self.dir], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  cwd="/", env={**os.environ, "TMPDIR": self.tmp, "SECRET_KEY": "key-123", **(env or {})})
        self.err = []; threading.Thread(target=lambda: self.err.extend(self.p.stderr), daemon=True).start()
        self.reader = threading.Thread(target=self.read, daemon=True); self.reader.start()
        if era == "old" and start is None:
            r = self.ask("initialize", {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "test", "version": "1"}})
            check(r["result"]["protocolVersion"] == "2025-11-25", r); self.send({"jsonrpc": "2.0", "method": "notifications/initialized"})
    def write(self, name, text):
        p = os.path.join(self.dir, name); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w").write(text)
    def read(self):
        for line in self.p.stdout:
            with self.cond:
                self.lines.append(line)
                try:
                    m = json.loads(line.decode("utf8")); assert m["jsonrpc"] == "2.0" and ("result" in m) != ("error" in m); assert line.endswith(b"\n")
                except Exception as e: self.got.setdefault("broken", []).append(line)
                else: self.got.setdefault(json.dumps(m.get("id")), []).append(m)
                self.cond.notify_all()
    def raw(self, b): self.p.stdin.write(b); self.p.stdin.flush()
    def send(self, m): self.raw(json.dumps(m).encode() + b"\n")
    def wait(self, id, secs=120):
        k = json.dumps(id)
        with self.cond:
            if not self.cond.wait_for(lambda: self.got.get(k), secs): raise Failed(f"no answer to {k} in {secs} s")
            return self.got[k].pop(0)
    def start(self, method, params=None):
        self.n += 1; p = dict(params or {})
        if self.era == "new": p["_meta"] = META
        self.send({"jsonrpc": "2.0", "id": self.n, "method": method, "params": p}); return self.n
    def ask(self, method, params=None, secs=120): return self.wait(self.start(method, params), secs)
    def begin(self, tool, **a): return self.start("tools/call", {"name": tool, "arguments": a})
    def text(self, id, bad=False, secs=120):
        m = self.wait(id, secs); check("result" in m, m); r = m["result"]
        check(r["isError"] == bad, f"isError {r['isError']}: {r}"); check((r.get("resultType") == "complete") == (self.era == "new"), r)
        return r["content"][0]["text"]
    def call(self, tool, bad=False, **a): return self.text(self.begin(tool, **a), bad)
    def error(self, id, code):
        m = self.wait(id); check(m.get("error", {}).get("code") == code, f"wanted {code}: {m}"); return m["error"]
    def close(self, secs=15):
        try: self.p.stdin.close()
        except OSError: pass
        try: code = self.p.wait(secs)
        except subprocess.TimeoutExpired: self.p.kill(); raise Failed("the server does not end")
        self.reader.join(5); check("broken" not in self.got, f"not a message: {self.got.get('broken')}")
        check(os.listdir(self.tmp) == [], f"left behind: {os.listdir(self.tmp)}"); check(not alive(self.tmp), "a process is left")
        shutil.rmtree(self.top); return code

def old_protocol():
    s = Server(start=False)
    check("initialize" in s.error(s.start("tools/list"), -32602)["message"], "says how to begin")
    check(s.ask("ping")["result"] == {}, "ping before initialize")
    for v, want in [("2024-11-05", "2024-11-05"), ("2025-03-26", "2025-03-26"), ("2025-06-18", "2025-06-18"), ("2026-07-28", "2025-11-25"), ("1999-01-01", "2025-11-25")]:
        r = s.ask("initialize", {"protocolVersion": v, "capabilities": {}, "clientInfo": {"name": "t", "version": "1"}})["result"]
        check(r["protocolVersion"] == want and r["capabilities"] == {"tools": {}} and r["serverInfo"]["name"] == "zepto" and r["instructions"], r)
    s.error(s.start("initialize"), -32602)
    r = s.ask("tools/list")["result"]; check(set(r) == {"tools"}, r)
    names = [t["name"] for t in r["tools"]]; check(names == ["check", "test", "run", "fmt", "spec", "context", "explore", "diff"], names)
    for t in r["tools"]: check(t["inputSchema"]["type"] == "object" and t["description"] and re.fullmatch(r"[A-Za-z0-9_.-]{1,128}", t["name"]), t)
    s.error(s.start("tools/list", {"cursor": "x"}), -32602); s.error(s.start("resources/list"), -32601); s.error(s.start("no/such"), -32601)
    check("Unknown tool" in s.error(s.start("tools/call", {"name": "rm", "arguments": {}}), -32602)["message"], "unknown tool")
    s.error(s.start("tools/call", {"arguments": {}}), -32602); s.error(s.start("tools/call", {"name": "check", "arguments": [1]}), -32602); s.error(s.start("tools/call", {"name": 5}), -32602)
    for id in ["text", "", 0, -5, 2**53, 'q"\n\u00e9\u4e16', "1"]:
        s.send({"jsonrpc": "2.0", "id": id, "method": "ping"}); check(s.wait(id)["result"] == {}, id)
    before = len(s.lines)
    s.send({"jsonrpc": "2.0", "method": "notifications/unknown"}); s.send({"jsonrpc": "2.0", "id": 77, "result": {}}); s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": 12345}})
    s.send({"jsonrpc": "2.0", "method": "notifications/cancelled"}); s.send({"jsonrpc": "2.0", "method": "tools/call", "params": {"name": "check"}})
    s.ask("ping"); check(len(s.lines) == before + 1, "a notification was answered")
    s.close()

def new_protocol():
    s = Server("new")
    r = s.ask("server/discover")["result"]
    check(r["supportedVersions"][0] == "2026-07-28" and r["resultType"] == "complete" and r["capabilities"] == {"tools": {}} and r["ttlMs"] >= 0 and r["cacheScope"] == "public" and r["_meta"]["io.modelcontextprotocol/serverInfo"]["name"] == "zepto", r)
    r = s.ask("tools/list")["result"]; check(r["resultType"] == "complete" and r["ttlMs"] >= 0 and r["cacheScope"] == "public" and len(r["tools"]) == 8, r)
    check(s.call("check", path="hello.zepto").startswith("no errors"), "check")
    s.send({"jsonrpc": "2.0", "id": "v", "method": "tools/list", "params": {"_meta": {**META, "io.modelcontextprotocol/protocolVersion": "1900-01-01"}}})
    e = s.error("v", -32022); check(e["data"]["requested"] == "1900-01-01" and "2026-07-28" in e["data"]["supported"], e)
    for i, m in enumerate([{}, {"io.modelcontextprotocol/protocolVersion": "2026-07-28"}, {"io.modelcontextprotocol/clientCapabilities": {}}, {**META, "io.modelcontextprotocol/clientCapabilities": 1}, "text"]):
        s.send({"jsonrpc": "2.0", "id": f"m{i}", "method": "tools/list", "params": {"_meta": m}}); s.error(f"m{i}", -32602)
    s.send({"jsonrpc": "2.0", "id": "n", "method": "server/discover"}); s.error("n", -32602)
    s.close()

def broken_messages():
    s = Server(); none = None
    for b in [b"{", b"not json", b'{"jsonrpc":"2.0","id":1,', b"\x00\x01\x02", b'{"a":"\\ud800"}', b"[" * 60000, b'{"id":123456789012345678901234567890,"method":"ping","jsonrpc":"2.0"}', b"\xff\xfe"]:
        s.raw(b + b"\n"); m = s.wait(none); check(m["error"]["code"] == -32700 and "id" not in m, f"{b[:30]}: {m}")
    for m in [[], [{"jsonrpc": "2.0", "id": 1, "method": "ping"}], 5, "text", None, {"jsonrpc": "2.0", "id": None, "method": "ping"}, {"jsonrpc": "2.0", "id": {"a": 1}, "method": "ping"}, {"jsonrpc": "2.0", "id": 1.5, "method": "ping"}]:
        s.send(m); check(s.wait(none)["error"]["code"] == -32600, m)
    for m in [{"id": "x", "method": "ping"}, {"jsonrpc": "1.0", "id": "x", "method": "ping"}, {"jsonrpc": "2.0", "id": "x"}, {"jsonrpc": "2.0", "id": "x", "method": 5}]:
        s.send(m); s.error("x", -32600)
    s.send({"jsonrpc": "2.0", "id": "x", "method": "ping", "params": [1]}); s.error("x", -32602)
    before = len(s.lines); s.raw(b"\n\r\n   \n"); s.raw(b'{"jsonrpc":"2.0","id":"crlf","method":"ping"}\r\n'); s.wait("crlf"); check(len(s.lines) == before + 1, "empty lines are answered")
    for c in b'{"jsonrpc":"2.0","id":"pieces","method":"ping"}\n': s.raw(bytes([c])); time.sleep(.002)  # a message in many pieces
    s.wait("pieces")
    s.raw(b"".join(json.dumps({"jsonrpc": "2.0", "id": f"many{i}", "method": "ping"}).encode() + b"\n" for i in range(300)))  # many in one piece
    for i in range(300): s.wait(f"many{i}")
    s.raw(b'{"jsonrpc":"2.0","id":"bad utf","method":"ping","params":{"x":"\xff\xfe"}}\n'); 
    with s.cond: s.cond.wait_for(lambda: s.got.get('"bad utf"') or s.got.get("null"), 20)
    check(s.ask("ping")["result"] == {}, "goes on"); s.close()

def huge_messages():
    s = Server()
    big = "x" * 3_500_000 + "\nend"
    check(s.text(s.begin("run", path="hello.zepto", stdin=big), secs=60).endswith("end"), "3.5 MB arrive")
    s.raw(b'{"jsonrpc":"2.0","id":"huge","method":"ping","params":{"x":"')
    for _ in range(9): s.raw(b"y" * 1_000_000)
    s.raw(b'"}}\n'); m = s.wait(None, 60); check(m["error"]["code"] == -32600 and "4 MB" in m["error"]["message"], m)
    check(s.ask("ping")["result"] == {}, "goes on"); check(None not in s.got and not s.got.get("null") and '"huge"' not in s.got, "one answer for one message"); s.close()

def paths():
    s = Server(); out = s.top + "/outside"; os.makedirs(out); secret = 'fn main() { SECRET_WORD }\n'
    open(out + "/secret.zepto", "w").write(secret); s.write("prog/main.zepto", "fn main() { print(twice(2)) }\n"); s.write("prog/lib/more.zepto", "fn twice(n: int) -> int { return n * 2 }\n")
    os.symlink(out, s.dir + "/linkdir"); os.symlink(out + "/secret.zepto", s.dir + "/linkfile.zepto"); os.symlink("prog", s.dir + "/inside")
    os.makedirs(s.dir + "/mixed"); s.write("mixed/main.zepto", "fn main() {}\n"); os.symlink("../../outside/secret.zepto", s.dir + "/mixed/x.zepto")
    os.makedirs(s.dir + "/far"); s.write("far/main.zepto", "fn main() {}\n"); os.symlink(out, s.dir + "/far/sub"); os.makedirs(s.dir + "/fine"); s.write("fine/main.zepto", "fn main() { print(twice(1)) }\n"); os.symlink("../prog/lib/more.zepto", s.dir + "/fine/more.zepto")
    s.write("a b/$(touch pwned);`touch pwned`'\"/main.zepto", "fn main() {}\n"); s.write("-rf/main.zepto", "fn main() {}\n"); s.write("*/main.zepto", "fn main() {}\n")
    outside = ["..", "../outside", "../outside/secret.zepto", out, out + "/secret.zepto", "linkdir", "linkdir/secret.zepto", "linkfile.zepto", "/etc", "/", "prog/../../outside", "linkdir/../outside", "./../project/../outside", "~", "$HOME", "$(echo prog)", "prog/no", "no/such", "../nothing", s.dir + "x", "file://" + s.dir]
    ids = [(t, p, s.begin(t, path=p)) for p in outside for t in (["check"] if p != "../outside/secret.zepto" else ["check", "fmt", "run", "test", "spec", "context", "explore"])]
    for t, p, i in ids:
        x = s.text(i, True); check(x.startswith("there is no file or folder"), f"{t} {p}: {x}"); check("SECRET" not in x, x)
    x = s.call("check", True, path="mixed"); check("leads out of the project folder" in x and "SECRET" not in x, x)
    x = s.call("check", path="far"); check(x.startswith("no errors (1 file,"), x)  # the compiler does not follow a link to a folder elsewhere
    check(open(out + "/secret.zepto").read() == secret, "a file outside was changed")
    for p in ["prog", "./prog/", s.dir + "/prog", "inside", "fine", "prog/../prog", "a b/$(touch pwned);`touch pwned`'\"", "-rf", "*"]:
        x = s.call("check", path=p); check(x.startswith("no errors"), f"{p}: {x}")
    check("4" in s.call("run", path="prog"), "run a folder"); s.call("check", True, path="a\nb"); s.call("check", True, path="a\0b"); s.call("check", True, path="x" * 100000)
    check(not [f for d, _, fs in os.walk(s.top) for f in fs if f == "pwned"], "a name was run by the shell")
    check("leads out" in s.call("check", True), "the folder itself holds such links"); s.close()

def tools():
    s = Server(); shutil.copytree(ROOT + "/examples/polls", s.dir + "/polls")
    x = s.call("check", path="bad.zepto"); check(x.startswith("2 errors\nbad.zepto:2:18: ") and "bad.zepto:3:11: " in x and "| print(y)" in x, x)
    x = s.call("check", path="syntax.zepto"); check("syntax.zepto:2:" in x, x)
    for t in ["run", "test", "context", "spec", "explore"]: check("syntax.zepto:2:" in s.call(t, True, path="syntax.zepto"), t)
    check("bad.zepto:2:18" in s.call("run", True, path="bad.zepto"), "run of a program with errors")
    x = s.call("fmt", True, path="syntax.zepto"); check("no file was changed" in x, x); check(open(s.dir + "/syntax.zepto").read() == PROGRAMS["syntax.zepto"], "changed")
    check(s.call("fmt", path="ugly.zepto") == "rewritten: ugly.zepto", "fmt"); check("let x = 1" in open(s.dir + "/ugly.zepto").read(), "fmt"); check("already" in s.call("fmt", path="ugly.zepto"), "fmt twice")
    x = s.call("test", path="tests.zepto"); check("wrong sum" in x and "2 tests, 1 failed" in x and "good" not in x and "tests.zepto:3" in x, x)
    check(s.call("test", path="tests.zepto", filter="good") == "1 test, 0 failed", "filter"); check("no test has" in s.call("test", path="tests.zepto", filter="$(x) *"), "filter without a test")
    check(s.call("test", path="polls") == "5 tests, 0 failed", "polls")
    check(s.call("spec") == open(ROOT + "/SPEC.md").read(), "the sheet"); check("POST /polls (body: NewPoll) -> 201 PollOut" in s.call("spec", path="polls"), "spec of a service")
    x = s.call("context", path="polls", budget=600, focus="find_poll"); check("find_poll is used by: " in x and "no such poll" in x and estimate(x) <= 600, x)
    check("do you mean" in s.call("context", True, path="polls", focus="poll"), "focus"); check("All of it" in s.call("context", path="polls"), "a small program is given whole"); check("All of it" in s.call("context", path="polls", budget=4000.0), "4000.0 is whole"); check("whole number" in s.call("context", True, path="polls", budget=[4000]), "a list for a number")
    x = s.call("explore", path="polls", requests=3000); check("requests" in x and "ERROR" not in x, x); check("no routes" in s.call("explore", True, path="hello.zepto"), "no routes")
    s.write("kept.zepto", open(ROOT + "/selftools/tests/bad/kept.zepto").read()); check("ERROR  POST /orders answers 409" in s.call("explore", path="kept.zepto", requests=3000), "a known mistake")
    shutil.copytree(s.dir + "/polls", s.dir + "/old polls"); check(s.call("diff", old="old polls", path="polls").startswith("No difference"), "diff of a copy")
    p = s.dir + "/polls/polls.zepto"; t = open(p).read(); check('fail(403, "this is not your poll")' in t, "polls has changed"); s.write("polls/polls.zepto", t.replace("!= me.id", "== 0"))
    x = s.call("diff", old="old polls", path="polls"); check(x.startswith("RIGHTS") and "403" in x and "polls.zepto:" in x, x)
    s.write("old.zepto", "table Note { text: str }\nfn main() { print(Note.count()) }\n"); s.write("new.zepto", "table Note { text: str, size: int }\nfn main() { print(Note.count()) }\n")
    x = s.call("diff", old="old.zepto", path="new.zepto"); check(x.startswith("DATA: the new program does not start on data of the old one\n  Note.size: ") and s.top not in x, x)
    x = s.call("diff", True, old="old polls", path="bad.zepto"); check(x.startswith("the new program does not compile") and "bad.zepto:2:18" in x and s.top not in x, x); check("`old` is missing" in s.call("diff", True, path="polls"), "diff without old")
    check(s.call("diff", True, old="../outside", path="polls") == s.call("diff", True, old="../outsidf", path="polls").replace("outsidf", "outside"), "diff: old is outside"); check("../x" in s.call("diff", True, old="polls", path="../x"), "diff: path is outside")
    for t, a in [("check", {"file": "x"}), ("check", {"path": 5}), ("run", {"path": "hello.zepto", "args": "x"}), ("run", {"path": "hello.zepto", "args": [1]}), ("run", {"path": "hello.zepto", "args": ["a\x1fb"]}), ("run", {"path": "hello.zepto", "args": ["x" * 1000] * 101}), ("run", {"path": "hello.zepto", "timeout": 0}), ("run", {"path": "hello.zepto", "timeout": 10**6}), ("run", {"timeout": "5"}), ("context", {"budget": 5}), ("spec", {"path": {}}), ("test", {"filter": True})]:
        check(len(s.call(t, True, **a)) < 200, (t, a))
    s.close()

def trouble():
    """Findings of the second acceptance: a missing program refuses instead of letting everything through, and so on."""
    top = os.path.realpath(tempfile.mkdtemp(prefix="few ")); names = "sh dirname readlink mktemp xargs wc dd cat rm mkdir date sleep ps env".split()
    for c in names:
        if shutil.which(c, path="/bin:/usr/bin"): os.symlink(shutil.which(c, path="/bin:/usr/bin"), top + "/" + c)  # `ps` is only needed on the Mac
    for gone in ["", "xargs"]:  # without readlink the server does not start
        s = Server(env={"PATH": top})
        os.makedirs(s.top + "/outside"); open(s.top + "/outside/secret.zepto", "w").write("fn SECRET() {}\n"); s.write("p/main.zepto", "fn main() {}\n"); s.write("q/main.zepto", "fn main() {}\n"); os.symlink(s.top + "/outside/secret.zepto", s.dir + "/p/x.zepto")
        if gone: os.remove(top + "/" + gone)
        x = s.call("context", True, path="p"); check("SECRET" not in x and ("leads out" if not gone else "could not be looked at") in x, (gone, x))
        x = s.call("check", bool(gone), path="q"); check(x.startswith("the files of q" if gone else "no errors"), (gone, x))
        s.close()
        if gone: os.symlink(shutil.which(gone, path="/bin:/usr/bin"), top + "/" + gone)
    for gone in ["readlink", "mkdir", "wc", "xargs"] + ([] if os.path.exists("/proc/self/status") else ["ps"]):  # named at the start
        os.remove(top + "/" + gone); r = subprocess.run([top + "/sh", ROOT + "/selftools/mcp.sh", ROOT], stdin=subprocess.DEVNULL, capture_output=True, text=True, env={**os.environ, "PATH": top})
        check(r.returncode == 2 and f"needs the program {gone}," in r.stderr, (gone, r)); os.symlink(shutil.which(gone, path="/bin:/usr/bin"), top + "/" + gone)
    t = os.path.realpath(tempfile.mkdtemp(prefix="early "))
    for k in range(40):  # asked to end while it starts, and just after
        p = subprocess.Popen(["sh", ROOT + "/selftools/mcp.sh", ROOT], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env={**os.environ, "TMPDIR": t}); time.sleep(0.004 * k); p.send_signal(signal.SIGTERM)
        try: p.wait(10)
        except subprocess.TimeoutExpired: p.kill(); raise Failed(f"SIGTERM after {4 * k} ms is ignored")
        p.stdin.close()
    time.sleep(2); check(os.listdir(t) == [], f"left behind by an early end: {os.listdir(t)}"); os.rmdir(t)
    shutil.rmtree(top); s = Server(); s.write("loud.zepto", 'fn main() { for i in range(3000) { print("out", i)\n eprint("err", i) } }\n')
    s.write("slow.zepto", 'fn main() { for i in range(3000) { print("slow", i) }\n while not file_exists("go") { sleep(0.05) }\n print(1) }\n')
    slow = s.begin("run", path="slow.zepto", timeout=100); kept = lambda x: re.findall(r"is in (.*) \(kept", x)
    for _ in range(4):
        for i in [s.begin("run", path="loud.zepto", timeout=60) for _ in range(12)]: check(len(kept(s.text(i, secs=100))) == 2, "a loud program")
    check(str(slow) not in s.got, "the slow program has ended"); s.write("go", ""); f = kept(s.text(slow, secs=100)); check(len(f) == 1 and "slow 2999\n" in open(f[0]).read(), "the output of a slow program is kept")
    check(len([f for f in os.listdir(os.path.dirname(f[0])) if f.endswith(".txt")]) <= 12, "outputs that are kept")
    s.write("args.zepto", "fn main() { let a = args()\n print(len(a), len(a[0]), a[1] == \"\", len(a[len(a) - 1])) }\n"); t = time.time()
    x = s.call("run", path="args.zepto", args=["x" * 99, ""] + ["*"] * 900 + ["a\n\n"]); check(x == "exit 0\n903 99 true 3" and time.time() - t < 10, (x, time.time() - t))
    os.remove(s.dir + "/go"); busy = [s.begin("run", path="slow.zepto", timeout=100) for _ in range(4)]; time.sleep(1); wait = [s.begin("run", path="hello.zepto", stdin="x" * 3000000) for _ in range(10)]; time.sleep(1)
    for i in wait: s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": i}})
    size = lambda: sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(s.top + "/tmp") for f in fs if os.path.exists(os.path.join(d, f)))
    t = time.time()
    while size() > 20000000 and time.time() - t < 20: time.sleep(0.2)
    check(size() < 20000000, f"cancelled calls that wait hold {size()} bytes")
    for i in busy: s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": i}})
    s.close(); top = os.path.realpath(tempfile.mkdtemp(prefix="odd ")); os.makedirs(top + "/tmp"); os.makedirs(top + "/a\nb"); os.makedirs(top + "/Proj"); sh = ROOT + "/selftools/mcp.sh"; env = {**os.environ, "TMPDIR": top + "/tmp"}
    r = subprocess.run(["sh", sh, top + "/a\nb"], stdin=subprocess.DEVNULL, capture_output=True, text=True, env=env); check(r.returncode == 2 and "line break" in r.stderr, r)
    r = subprocess.run(["sh", "-c", 'exec sh "$0" "$1" <&-', sh, top + "/Proj"], capture_output=True, text=True, env=env); check(r.returncode and os.listdir(top + "/tmp") == [], r)
    if os.path.exists(top + "/proj"):
        open(top + "/Proj/h.zepto", "w").write("fn main() {}\n"); s = Server(folder=top + "/proj"); check(s.call("check", path="h.zepto").startswith("no errors"), "the folder in another letter case"); s.close()
    shutil.rmtree(top)

def running():
    s = Server(); args = ["two words", "$HOME", "`id`", "*", "-n", "", "'\"", "\\n", "é", "  spaces  "]
    x = s.call("run", path="hello.zepto", args=args, stdin="line 1\nline 2"); check(x == "exit 0\nhello 10\n" + "".join(f"[{a}]\n" for a in args) + "line 1\nline 2", x)
    check(s.call("run", path="exit3.zepto") == "exit 3\nout\nstderr:\nerr", "exit code")
    check(s.call("run", path="env.zepto") == "exit 0\nno secret true", "the environment"); s.call("run", path="bytes.zepto")
    x = s.call("run", path="deep.zepto", timeout=120); check(x.startswith("exit ") and "deep.zepto" in x, x)
    x = s.call("run", path="loud.zepto"); m = re.search(r"\[\.\.\. ([\d,]+) lines left out; all of it is in (.*) \(kept", x); check(m and len(x) < 6500 and "line 0\n" in x and x.endswith("line 199999"), x[:300])
    check(open(m[2]).read().count("\n") == 200000, "the whole output is there")
    t = time.time(); i = s.begin("run", path="endless.zepto", timeout=3); x = s.text(i, True); check("stopped after 3 s" in x and "started" in x, x); check(time.time() - t < 20, "stopped late")
    x = s.call("run", True, path="memory.zepto", timeout=60); check("1,280 MB of memory" in x, x)
    x = s.call("run", True, path="forever.zepto", timeout=60); check("64 MB" in x and len(x) < 6500, x[:200])
    s.write("serve.zepto", 'route GET "/" () -> str { return "x" }\nfn main() { serve(port=0, data="data") }\n'); x = s.call("run", True, path="serve.zepto", timeout=1); check("a service runs until" in x, x)
    s.close()

def together():
    s = Server(); long = [s.begin("run", path="endless.zepto", timeout=200) for _ in range(4)]; waiting = s.begin("run", path="hello.zepto"); time.sleep(1.5)
    t = time.time(); s.ask("ping"); check(time.time() - t < 5, "ping has to wait for programs")
    for i in long[:3]: s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": i, "reason": "test"}})
    check(s.text(waiting).startswith("exit 0"), "the waiting call runs when there is room")
    s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": str(long[3])}})  # another id: text, not a number
    time.sleep(1); check(len(alive(s.tmp + ".*prog")) == 1, f"one program still runs: {alive(s.tmp + '.*prog')}")
    s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": long[3]}})
    i = s.begin("check", path="hello.zepto"); s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": i}}); check(s.call("check", path="hello.zepto").startswith("no errors"), "after a cancelled call")
    many = [s.begin("run", path="endless.zepto", timeout=100) for _ in range(40)]; busy = 0
    for i in many[36:]: check("calls are running or waiting" in s.text(i, True), "no limit of calls")
    for i in many: s.send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": i}})
    check(s.call("check", path="hello.zepto").startswith("no errors"), "after many calls"); check(not [i for i in long if s.got.get(str(i))], "a cancelled call was answered"); s.close()

def ending():
    s = Server(); s.begin("run", path="endless.zepto", timeout=200); time.sleep(1); t = time.time(); check(s.close(20) == 0, "exit code"); check(time.time() - t < 12, "ends late")
    s = Server(); i = s.begin("check", path="hello.zepto"); s.p.stdin.close(); check(s.text(i).startswith("no errors"), "what was asked before the end is answered"); s.close()
    s = Server(); s.raw(b'{"jsonrpc":"2.0","id":9,"method":"pi'); s.close()  # the input ends within a message
    s = Server(); s.begin("run", path="endless.zepto", timeout=200); time.sleep(1); s.p.send_signal(signal.SIGTERM); t = time.time(); s.p.wait(12); check(time.time() - t < 10, "SIGTERM"); s.close()
    s = Server(); s.begin("run", path="endless.zepto", timeout=200); time.sleep(1); s.p.kill(); s.p.wait(); s.p.stdin.close(); time.sleep(6); check(not alive(s.tmp + ".*prog"), "a program goes on after its server was killed"); shutil.rmtree(s.top)
    for a in (["/"], ["/no/such/folder"], ["--help"]):
        r = subprocess.run(["sh", ROOT + "/selftools/mcp.sh"] + a, capture_output=True, text=True, stdin=subprocess.DEVNULL); check(r.returncode == 2 and r.stderr and not r.stdout, (a, r))

def sizes():
    s = Server(); r = s.ask("tools/list")["result"]; whole = json.dumps(r["tools"], separators=(",", ":")); seen = json.dumps([{k: t[k] for k in ("name", "description", "inputSchema")} for t in r["tools"]], separators=(",", ":"))
    print(f"     tools/list: about {estimate(whole):.0f} tokens as sent, {estimate(seen):.0f} of them name, description and schema; the sheet of `spec` {estimate(s.call('spec')):.0f}")
    check(estimate(seen) < 950, "the list of tools has grown"); s.close()

def outside():  # everything that the compiler would reach through links
    s = Server(); out = s.top + "/outside"; os.makedirs(out); text = "fn  secret_name( )   ->  int { return 1 }\n"; open(out + "/secret.zepto", "w").write(text)
    os.makedirs(s.dir + "/p/.real"); os.symlink(out + "/secret.zepto", s.dir + "/p/.real/x.zepto"); os.symlink(".real", s.dir + "/p/sub")
    s.write("p/main.zepto", "fn main() { print(secret_name()) }\n")
    for t in ["check", "context", "run", "test", "fmt", "spec", "explore"]:
        x = s.call(t, True, path="p"); check("leads out of the project folder: sub/x.zepto" in x, f"{t}: {x}")
    check(open(out + "/secret.zepto").read() == text, "a file outside was changed")
    os.makedirs(s.dir + "/q"); s.write("q/one.zepto", "fn main() { print(secret_name()) }\n"); os.symlink(out + "/secret.zepto", s.dir + "/q/y.zepto")
    x = s.call("check", path="q/one.zepto"); check("secret.zepto" not in x and "y.zepto" not in x and "1 error" in x, x)
    x = s.call("diff", True, old="q/one.zepto", path="hello.zepto"); check("secret.zepto" not in x and "y.zepto" not in x and "does not compile" in x, x)
    for a in [{"old": "p", "path": "hello.zepto"}, {"old": "hello.zepto", "path": "p"}]: x = s.call("diff", True, **a); check("leads out of the project folder: sub/x.zepto" in x, x)
    s.write("r/one.zepto", "fn main() { print(other()) }\n"); s.write("r/two.zepto", "fn other() -> int { return 1 }\n")
    x = s.call("check", path="r/one.zepto"); check("two.zepto" in x, x)  # inside, the hint stays
    os.symlink("../r", s.dir + "/r/self"); x = s.call("check", path="r"); check("error" in x and "two.zepto" in x or x.startswith("no errors"), x); os.remove(s.dir + "/r/self")
    os.mkfifo(s.dir + "/r/pipe.zepto"); t = time.time(); x = s.call("check", True, path="r"); check("pipe.zepto, which is not a plain file" in x and time.time() - t < 20, x)
    x = s.call("check", True, path="r/pipe.zepto"); check("not a plain file" in x, x); os.remove(s.dir + "/r/pipe.zepto")
    if os.getuid() != 0:
        s.write("w/a.zepto", PROGRAMS["ugly.zepto"]); s.write("w/b.zepto", "fn b() {\n  let x=1\n}\n"); os.chmod(s.dir + "/w/a.zepto", 0o444)
        x = s.call("fmt", True, path="w"); check(x == "rewritten: w/b.zepto\nmay not be written: w/a.zepto", x)
    # places with a line break in their path: `$(...)` drops those at the end, and one in the middle moves the lines after it
    s.write("nl/c\n", "fn main() {}\n"); os.symlink("c\n", s.dir + "/nl/cred.zepto"); os.symlink(out + "/secret.zepto", s.dir + "/nl/c")
    deep = s.dir + "/x\n" + s.dir; os.makedirs(deep); s.write("ok.txt", "let ok = 1\n"); open(deep + "/ok.txt", "w").write("let ok = 1\n"); s.write("x", "")
    os.makedirs(s.dir + "/q2"); os.symlink(deep + "/ok.txt", s.dir + "/q2/a.zepto"); os.symlink(out + "/secret.zepto", s.dir + "/q2/b.zepto")
    for t in ["check", "context", "run", "test", "fmt", "spec", "explore"]:
        for p in ["nl/cred.zepto", "q2", "q2/a.zepto", "q2/b.zepto"]: x = s.call(t, True, path=p); check("secret_name" not in x and ("there is no file" in x or "out of the project" in x or "line break" in x), f"{t} {p}: {x}")
    for p in ["nl/cred.zepto", "q2"]: x = s.call("diff", True, old=p, path="hello.zepto"); check("secret_name" not in x and ("there is no file" in x or "line break" in x or "out of" in x), x)
    check(open(out + "/secret.zepto").read() == text, "a file outside was changed")
    for k in range(5100): s.write(f"many/d{k // 100}/f{k}.txt", "")
    x = s.call("check", True, path="many"); check("5,000 files and folders or more" in x, x); x = subprocess.run([os.environ.get("ZEPTO_ZC", ROOT + "/build/zc"), "context", s.dir + "/many"], capture_output=True, text=True); check(x.returncode == 1 and "5,000 files and folders or more" in x.stderr, x)
    for n in ["proj", "proj\n"]: os.makedirs(s.top + "/" + n)
    p = subprocess.run(["sh", ROOT + "/selftools/mcp.sh", s.top + "/proj\n"], stdin=subprocess.DEVNULL, capture_output=True, text=True); check(p.returncode == 2 and "line break" in p.stderr, "a FOLDER with a line break: " + p.stderr)
    s.close(); s = Server(env={"CDPATH": "/usr:/"}); check(s.call("check", path="hello.zepto").startswith("no errors"), "CDPATH"); s.close()

def limits():
    s = Server(); x = s.call("run", True, path="hello.zepto", args=["x"] * 1001); check("may have 1000" in x, x)
    x = s.call("run", path="hello.zepto", args=["x"] * 1000, timeout=60); check(x.startswith("exit 0\nhello 1000\n"), x[:200])
    s.write("e.zepto", "fn main() { exit(int(args()[0])) }\n"); check(s.call("run", path="e.zepto", args=["200"]) == "exit 200", "exit 200"); x = s.call("run", True, path="e.zepto", args=["153"]); check("exit 153" in x and "chose this number itself" in x, x)
    x = s.call("context", path="bad.zepto"); check("it has 2 errors" in x, x)
    for i in range(6): s.call("run", path="loud.zepto", timeout=60); s.call("run", path="loud.zepto", timeout=60)
    n = len([f for d in os.listdir(s.tmp) for f in os.listdir(f"{s.tmp}/{d}") if f.endswith(".txt")]); check(n == 11 or n == 10, f"{n} long outputs are kept")
    for k in range(3000): os.symlink("hello.zepto", s.dir + f"/l{k}.zepto")
    s.begin("check"); time.sleep(0.5); t = time.time(); s.p.send_signal(signal.SIGTERM); s.p.wait(20); check(time.time() - t < 15, "SIGTERM while links are followed"); s.close()
    for how in ["closed", "asked"]:  # a client that does not read
        top = os.path.realpath(tempfile.mkdtemp(prefix="mcp unread ")); p = subprocess.Popen(["sh", ROOT + "/selftools/mcp.sh", top], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env={**os.environ, "TMPDIR": top})
        p.stdin.write(b'{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}\n' + b"".join(b'{"jsonrpc":"2.0","id":%d,"method":"tools/call","params":{"name":"spec","arguments":{}}}\n' % i for i in range(1, 8))); p.stdin.flush(); time.sleep(4)
        if how == "closed": p.stdin.close()
        else: p.send_signal(signal.SIGTERM)
        try: p.wait(40)
        except subprocess.TimeoutExpired: p.kill(); raise Failed("the server waits for a client that does not read: " + how)
        time.sleep(3); check(os.listdir(top) == [] and not alive(top), "left behind: " + how); p.stdout.close(); shutil.rmtree(top)

GROUPS = [old_protocol, new_protocol, broken_messages, huge_messages, paths, tools, trouble, running, together, ending, sizes, outside, limits]
def one(g):
    t = time.time()
    try: g(); return True, f"ok   {g.__name__} ({time.time() - t:.1f} s)"
    except Exception as e:
        import traceback; tb = traceback.extract_tb(e.__traceback__); at = [f.lineno for f in tb if f.name == g.__name__]
        return False, f"FAIL {g.__name__}, line {at[-1] if at else '?'}: {type(e).__name__}: {str(e)[:700]}"

if __name__ == "__main__":
    groups = [g for g in GROUPS if not sys.argv[1:] or g.__name__ in sys.argv[1:]]; bad = 0
    with ThreadPoolExecutor(4) as pool:
        for ok, line in pool.map(one, groups): print(line, flush=True); bad += not ok
    sys.exit(bad > 0)
