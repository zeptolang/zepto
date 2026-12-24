"""Random programs whose routes go over a table and change it on the way: the row at hand, others, what goes with them, new ones; loops inside of
loops over the same table, break, a fail that undoes everything, methods that read a part of a row while others change it, and waits (fetch, sleep) in
which another client changes and deletes. With the tables of one process and with shared ones all answers, the rows after each request and the data
file must be the same; every other time the shared ones find no room for any index. On macOS and Linux.
     walks.py ZC RT_TEST [--seeds 1-40] [--workers 4] [--jobs 2] [--asks 30: requests to each program] [--keep DIR: the programs that differ]"""
import http.client, os, random, sys, time

def option(name, default): # taken out before same.py looks at the rest
    if name not in sys.argv: return default
    i = sys.argv.index(name); v = sys.argv[i + 1]; del sys.argv[i:i + 2]; return v
SEEDS, ASKS, KEEP = option("--seeds", "1-40"), int(option("--asks", 30)), option("--keep", "")
import same
from same import Different, both, two

HEAD = """struct Conf {
    xs: [int] = []
    n: int = 0

    fn add(self, k: int) -> int { self.xs.append(k); self.n += 1; return self.n }
    fn look(self, f: fn(int) -> int) -> int {
        let a = len(self.xs) * 100 + self.n
        for i in range(2) { f(i); a = a * 7 + sum(self.xs) % 1000 + self.n }
        return a % 1000003
    }
}
table Row {
    k: int
    g: int = 0
    s: str = ""
    l: [int] = []
    up: Row.id? cascade
    conf: Conf
}
table Note { row: Row.id, s: str = "" }
table Gate { n: int }

fn near(id: int, n: int) -> Row? { return Row.get(id + n) }
fn wait(route: str, a: int, b: int) -> int { return fetch(f"http://127.0.0.1:{args()[0]}/{route}?a={a}&b={b}", method="POST").status }
fn see(out: [int], r: Row) { out.append(r.id * 1000 + r.k % 1000); out.append(len(r.s) * 100 + len(r.l) * 10 + r.g + r.conf.n * 10000 + sum(r.conf.xs)) }
fn gone(out: [int], r: Row) { try { r.delete() } catch e { out.append(-len(e)) } }

route POST "/fill" (n: int) -> int {
    for i in range(n) { let r = Row.add(k=i % 17, g=i % 5, conf=Conf()); if i % 4 == 3 { r.up = r.id - 1 - i % 3 }; if i % 23 == 7 { Note.add(row=r.id) } }
    return len(Row)
}
route GET "/rows" () -> [Row] { return [r for r in Row] }
route GET "/notes" () -> [Note] { return [r for r in Note] }
route POST "/gate" (n: int) -> int { return Gate.add(n=n).id }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""

class Gen:
    def __init__(self, r): self.r, self.n, self.waits, self.tries = r, 0, "", 0
    def name(self, p): self.n += 1; return f"{p}{self.n}"
    def num(self): return self.r.choice(["a", "b", "n", "n + b", "a * 3 + n", str(self.r.randrange(12))])
    def rows(self): # something to go over, and whether it has numbers
        r = self.r; g = r.choice(["a", "b", "n", str(r.randrange(5))]) + " % 5"
        x = r.choice(["Row"] * 6 + ["Row.all()", f"Row.all(g={g})", f"Row.all(g={g})", f"Row.all(g={g}, k={self.num()} % 17)", f"Row.all(up={r.choice(['none', 'a', 'b'])})",
                      f"Row[{r.randrange(90)}:]", f"Row[a % 50:a % 50 + {r.randrange(100)}]", "Row[::-1]", f"[x for x in Row if x.k % 3 != b % 3]", "[x for x in Row]"])
        return x
    def step(self, vs, deep, ind): # lines of one statement with the rows vs at hand
        r, pad = self.r, "    " * ind; v = r.choice(vs + vs[-1:] * 2); o = self.name("o"); kind = r.random()
        while self.waits == "fetch" and (.16 <= kind < .66 or .74 <= kind < .755): kind = r.random() # after a change of its own a route may not fetch
        far = f"{r.choice([-70, -3, -1, 1, 1, 2, 5, 40, 64, 65, 130])}"
        if kind < .16: return [f"{pad}see(out, {v})"]
        if kind < .30: return [pad + r.choice([f"{v}.k += {self.num()}", f"{v}.g = ({v}.g + {self.num()}) % 5", f'{v}.s += "x"', f"{v}.conf.add({self.num()})", f"{v}.conf.xs.append(n)", f"{v}.l.append(n)", f"{v}.up = none"])]
        if kind < .42: return [f"{pad}let {o} = near({v}.id, {far})", f"{pad}if {o} != none {{ {r.choice([f'{o}.k += {self.num()}', f'{o}.g = {self.num()} % 5', f'{o}.l.append({v}.k)', f'see(out, {o})'])} }}"]
        if kind < .50: return [f"{pad}let {o} = near({v}.id, {far})", f"{pad}if {o} != none {{ gone(out, {o}) }}"]
        if kind < .57: return [f"{pad}if {v}.k % {r.randrange(1, 6)} == 0 and Row.get({v}.id) == {v} {{ gone(out, {v}) }}"]
        if kind < .59: return [f"{pad}{v}.delete()"]
        if kind < .66: return [f"{pad}see(out, Row.add(k={self.num()}, conf=Conf(), g={v}.g" + r.choice(["", f", up=if Row.get({v}.id) != none {{ {v}.id }} else {{ none }}"]) + "))"]
        if kind < .69: return [f"{pad}out.append({r.choice(['sum([x.k for x in Row])', f'len(Row.all(g={v}.g))', 'len(Row)', f'len([x for x in Row if x.up == {v}.id])'])})"]
        if kind < .705: return [f"{pad}if {self.num()} % {r.randrange(2, 40)} == 1 {{ {r.choice(['break', 'continue'])} }}"]
        if kind < (.71 if self.waits else .75): return [f"{pad}out.append({v}.conf.n)"]
        if kind < .75: # while a method reads a part of the row, this happens to the row
            i = [l for _ in range(r.randrange(1, 3)) for l in self.step(vs, 2, ind + 1)]
            if self.waits and "waits" not in "".join(i): i += self.wait(v, "    " + pad)
            return [f"{pad}out.append({v}.conf.look((k: int) => {{", *(l for l in i if not l.strip().startswith(("break", "continue")) and "{ break }" not in l and "{ continue }" not in l), f"{pad}    return k", f"{pad}}}))"]
        if kind < .755: return [f"{pad}if n == {r.randrange(1, 300)} {{ fail(418, \"undone\") }}"]
        if kind < .79 and deep < 2 and not self.tries:
            self.tries += 1; body = [l for _ in range(r.randrange(1, 4)) for l in self.step(vs, deep, ind + 1)]; self.tries -= 1
            return [f"{pad}try {{", *body, f'{pad}}} catch e {{ out.append(-len(e)) }}']
        if kind < .90 and self.waits:
            return self.wait(v, pad)
        if deep < 2: return self.loop(vs, deep + 1, ind)
        return [f"{pad}see(out, {v})"]
    def wait(self, v, pad):
        r = self.r; every = f"{pad}if n % {r.choice([2, 7, 20, 50])} == 0 and waits < 12 {{ waits += 1;"
        if self.waits == "fetch": return [f'{every} out.append(wait("other{r.randrange(3)}", {v}.id + {r.randrange(3)}, {self.num()})) }}']
        return [every + " turn += 1", f"{pad}    send(turn)", f"{pad}    while Gate.find(n=turn) == none {{ sleep(0.002) }}", f"{pad}}}"]
    def loop(self, vs, deep, ind):
        r, pad = self.r, "    " * ind; v = self.name("r"); x = self.rows(); head = f"for {v} in {x}"
        if r.random() < .15: i = self.name("i"); head = f"for {i}, {v} in enumerate({x})"
        body = [l for _ in range(r.randrange(1, 5)) for l in self.step(vs + [v], deep, ind + 1)]
        return [f"{pad}{head} {{", f"{pad}    n += 1", f"{pad}    if n > {self.most} {{ {'break' } }}", *body, f"{pad}}}"]
    def route(self, name, kind):
        r = self.r; self.n, self.waits, self.most = 0, {"other": "", "run": r.choice(["", "", "fetch"]), "events": "sleep"}[kind], r.choice([40, 200, 600])
        body = [l for _ in range(r.randrange(1, 3)) for l in self.loop([], 0, 1)]
        start = ["    let out: [int] = []", "    let n = 0"] + ["    let waits = 0"] * bool(self.waits)
        if kind != "events": return [f'route POST "/{name}" (a: int, b: int) -> [int] {{', *start, *body, "    out.append(n)", "    return out", "}"]
        return [f'route GET "/{name}" (a: int, b: int) -> Events {{', *start, "    let turn = max([g.n for g in Gate] + [0])", *body, '    send(out, event="end")', "}"]
    def program(self): return HEAD + "\n".join(l for k, c in (("other", 3), ("run", 4), ("events", 2)) for i in range(c) for l in self.route(f"{k}{i}", k)) + "\n"

def listen(s, path, plan): # a stream; at each number a second client asks for something else, and then opens the gate
    c = s.conn(); got = []; r = random.Random(plan)
    try:
        c.request("GET", path); a = c.getresponse(); got.append(a.status); kind = ""
        while a.status == 200 and (l := a.readline()):
            l = l.decode().rstrip("\n"); got.append(l) if l else None
            if l.startswith("event: "): kind = l[7:]
            elif l.startswith("data: ") and not kind: got.append(s.ask("POST", f"/other{r.randrange(3)}?a={r.randrange(200)}&b={r.randrange(200)}")); got.append(s.ask("POST", f"/gate?n={l[6:]}"))
            if l == "" and kind == "end": break
    except (OSError, http.client.HTTPException) as e: got.append(type(e).__name__)
    c.close(); return got

def one(seed):
    r = random.Random(seed); text = Gen(r).program(); name = f"walk{seed}"; stats = [0, 0, 0]
    same.build(name, text)
    plan = [(r.random(), r.randrange(4), r.randrange(300), r.randrange(300), r.randrange(1 << 30)) for _ in range(ASKS)]; first = r.choice([20, 100, 200])
    def run(s):
        got = [s.ask("POST", f"/fill?n={first}")]
        for what, i, a, b, more in plan:
            if what < .06: s.lose()
            if what < .75: got.append(s.ask("POST", f"/run{i}?a={a}&b={b}"))
            else: got.append(listen(s, f"/events{i % 2}?a={a}&b={b}", more))
            if os.path.exists(s.flag): os.remove(s.flag) # nothing had to be stored
            got.append(s.ask("GET", "/rows")); got.append(s.ask("GET", "/notes"))
            if got[-1][0] != 200: return got # it has crashed
            if len(got[-2][1]) < 1500 or what > .97: got.append(s.ask("POST", f"/fill?n={first}"))
        return got
    try: got = both(f"seed {seed}", two(name), run, name, {"ZEPTO_TEST_NO_INDEX": 1} if seed % 2 == 0 else {}, **({"STRESS": 9} if seed % 3 == 0 else {}))
    except Different:
        if KEEP: os.makedirs(KEEP, exist_ok=True); open(f"{KEEP}/{name}.zepto", "w").write(text)
        raise
    for a in got:
        if isinstance(a, list): stats[2] += sum(isinstance(x, tuple) for x in a) // 2
        elif a[0] == 200: stats[0] += 1
        else: stats[1] += 1
    return stats

def main():
    lo, hi = map(int, SEEDS.split("-")); bad, sums, t = [], [0, 0, 0], time.time()
    def go(seed):
        try: x = one(seed); [sums.__setitem__(i, sums[i] + x[i]) for i in range(3)]
        except Different as e: bad.append(seed); print(f"DIFFERENT: {e}", flush=True)
    with same.ThreadPoolExecutor(same.JOBS) as pool: list(pool.map(go, range(lo, hi + 1)))
    print(f"{hi - lo + 1} programs, {sums[0]} answers, {sums[1]} of them failures that undo everything, {sums[2]} changes by the second client while a loop waits, {time.time() - t:.0f} s")
    if hi - lo >= 20 and (sums[1] < 20 or sums[2] < 100): print("this is no test"); return True
    print(f"WALKS FAILED: {sorted(bad)}" if bad else "WALKS OK"); return bool(bad)

if __name__ == "__main__":
    same.signal.signal(same.signal.SIGTERM, lambda *_: (same.end(), os._exit(1)))
    try: code = main()
    finally: same.end()
    sys.exit(code)
