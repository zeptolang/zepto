"""One folder, written in turns by the Go build and by the C runtime; a second folder by the same two the other way round.
After every transaction the answers must agree, after every turn the rows and the bytes of both files.
  exchange.py ACC_GO REAL SEED [TURNS=30] [N=40] [arena]      in the container"""
import resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no core files of crashes
import http.client, json, os, random, re, shutil, signal, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model

GO, C, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3])
TURNS, N = (int(x) for x in (sys.argv[4:6] + ["30", "40"][len(sys.argv[4:6]):]))
EPOCH = re.compile(rb'"file": "[0-9a-f]{16}"')
PORT = 20000 + os.getpid() % 20000


class Go:
    name = "go"
    def __init__(self, d):
        self.p = subprocess.Popen([GO, str(PORT), d], stderr=subprocess.PIPE, stdout=subprocess.DEVNULL)
        for _ in range(400):
            try: self.h = http.client.HTTPConnection("127.0.0.1", PORT); self.h.request("GET", "/dump"); self.h.getresponse().read(); return
            except OSError: time.sleep(.01)
            if self.p.poll() is not None: break
        sys.exit("the Go build did not start: " + self.p.stderr.read().decode())
    def run(self, line):
        self.h.request("POST", "/run", line); r = self.h.getresponse(); t = r.read().decode()
        return r.status, t if r.status == 200 else json.loads(t)["error"]
    def dump(self): self.h.request("GET", "/dump"); return self.h.getresponse().read().decode().rstrip("\n")
    def end(self, how): self.h.close(); self.p.send_signal(how); self.p.wait()


class Native:
    name = "c"
    def __init__(self, d):
        self.p = subprocess.Popen([C, "serve", d] + (["arena"] if "arena" in sys.argv else []), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=dict(os.environ, ACC_STRESS="997"))
        if self.p.stdout.readline() != b"ready\n": sys.exit("the C runtime did not start: " + self.p.stderr.read().decode())
    def run(self, line):
        self.p.stdin.write(line + b"\n"); self.p.stdin.flush()
        l = self.p.stdout.readline().decode().rstrip("\n")
        if not l: sys.exit("the C runtime ended: " + self.p.stderr.read().decode())
        s, t = l.split(" ", 1)
        return int(s), "internal error" if s == "500" else t
    def dump(self): self.p.stdin.write(b"@dump\n"); self.p.stdin.flush(); return "\n".join(self.p.stdout.readline().decode().rstrip("\n") for _ in range(4))
    def end(self, how):
        if how == signal.SIGTERM: self.p.stdin.write(b"@stop\n"); self.p.stdin.flush()
        else: self.p.send_signal(how)
        self.p.wait()


def main():
    box = tempfile.mkdtemp(prefix="exchange-")
    running = None
    g, r, count, lines = model.Gen(SEED, "go"), random.Random(SEED), {}, 0
    try:
        for turn in range(TURNS):
            two = [(Go, Native), (Native, Go)][turn % 2] if r.random() < .8 else r.choice([(Go, Native), (Native, Go)])
            running = [b(f"{box}/{d}") for b, d in zip(two, "xy")] if two[0] is not two[1] else None
            for _ in range(N):
                ops = g.tx(); want = g.m.run(ops); line = json.dumps(ops, ensure_ascii=r.random() < .5).encode()
                typed = json.dumps([dict(o, v={o["c"]: o["v"]}) if o["k"] == "set" else o for o in ops]).encode()  # Vals of acc.zepto
                got = [b.run(typed if b.name == "go" else line) for b in running]
                want = (want[0], "internal error" if want[0] == 500 else want[1])
                count[want[0]] = count.get(want[0], 0) + 1
                if got[0] != got[1] or got[0] != want: print(f"turn {turn}: answers\n  {running[0].name}: {got[0]}\n  {running[1].name}: {got[1]}\n  model: {want}\n  {line[:500]}"); return 1
            dumps = [b.dump() for b in running]
            rows = [model.canon(json.loads(x)) for x in dumps[0].split("\n")]
            if dumps[0] != dumps[1] or rows != [model.canon(t[1:]) for t in g.m.dump()]: print(f"turn {turn}: rows differ\n{dumps[0][:1500]}\n{dumps[1][:1500]}"); return 1
            for b in running: b.end(r.choice([signal.SIGTERM, signal.SIGKILL]))
            files = [EPOCH.sub(b"E", open(f"{box}/{d}/tables.jsonl", "rb").read(), count=1) for d in "xy"]
            lines = max(lines, files[0].count(b"\n"))
            if files[0] != files[1]: print(f"turn {turn}: files differ", *[f[-600:] for f in files], sep="\n"); return 1
        print(f"seed {SEED}: {TURNS} turns, transactions {dict(sorted(count.items()))}, files of up to {lines} lines: EXCHANGE OK")
    finally:
        for b in running or []: b.p.kill()
        shutil.rmtree(box, ignore_errors=True)


if __name__ == "__main__": sys.exit(main())
