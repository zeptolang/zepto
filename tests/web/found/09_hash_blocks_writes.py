"""hash_password and check_password run while the route holds the lock of the whole service, so one
client that sends many logins with wrong passwords (32 connections) makes every other change wait:
writes of other clients take 0.3 s instead of 0.1 ms, and the service manages about 100 changes a
second in all. "One stuck client must not stop the others" (night plan); in Go or Python services
the hashes run in parallel."""
import http.client, json, statistics, threading, time
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table User { name: str unique, password: str }
table Counter { name: str unique, value: int = 0 }
struct Login { name: str, password: str }

route POST "/register" (body: Login) -> 201 {str: int} {
    return {"id": User.add(name=body.name, password=hash_password(body.password)).id}
}
route POST "/login" (body: Login) -> str {
    let u = User.find(name=body.name) ?? fail(401, "wrong name or password")
    if not check_password(body.password, u.password) { fail(401, "wrong name or password") }
    return "ok"
}
route POST "/count" () -> int {
    let c = Counter.find(name="x") ?? Counter.add(name="x")
    c.value += 1
    return c.value
}
'''))
c, s = Checks("09"), start(prog)
s.post("/register", json={"name": "alice", "password": "password1"})
quiet = []
for _ in range(20):
    t = time.perf_counter(); s.post("/count"); quiet.append(time.perf_counter() - t)
stop = time.time() + 5


def attacker():
    h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=60)
    while time.time() < stop:
        h.request("POST", "/login", body=json.dumps({"name": "alice", "password": "wrongpass1"}))
        h.getresponse().read()


T = [threading.Thread(target=attacker) for _ in range(32)]
[t.start() for t in T]
time.sleep(1.5)
busy = []
for _ in range(20):
    t = time.perf_counter(); s.post("/count", timeout=60); busy.append(time.perf_counter() - t)
[t.join() for t in T]
q, b = statistics.median(quiet) * 1000, statistics.median(busy) * 1000
c(b < 20, "while one client sends wrong passwords on 32 connections, another client's write takes under 20 ms",
  f"median {b:.0f} ms (without the attack {q:.1f} ms)")
s.close()
verdict(c)
