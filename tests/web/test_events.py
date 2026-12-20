"""Routes with `-> Events`: what clients read while the route runs, other requests meanwhile, clients that leave,
failures, the end of the service, and that an event is sent only after its changes are stored.

    python3 tests/web/test_events.py path/to/zepto        also with the race detector
"""
import http.client, json, os, signal, sys, threading, time
from hunt_lib import Checks, args, build, log_text, races, start

PROGRAM = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "testing", "events", "main.zepto")).read()

class Stream:
    def __init__(self, s, path, method="GET"):
        self.c = http.client.HTTPConnection("127.0.0.1", s.port, timeout=10)
        self.c.request(method, path); self.r = self.c.getresponse()
    def event(self):
        """The next event as (name, data), or None at the end. Comments are skipped."""
        name, data = None, []
        while True:
            l = self.r.readline().decode()
            if l == "": return None
            l = l.rstrip("\n")
            if l.startswith("event: "): name = l[7:]
            elif l.startswith("data: "): data.append(l[6:])
            elif l == "" and data: return name, "\n".join(data)
    def close(self): self.r.close(); self.c.close()

def moving(s):
    """Whether a stream still runs: each of them counts."""
    n = s.get("/beats").json(); time.sleep(.2); return s.get("/beats").json() - n

def until(f, seconds=5):
    end = time.time() + seconds
    while time.time() < end:
        if f(): return True
        time.sleep(.02)
    return False

def check(c, s, tag):
    c(s.post("/polls").json() == 1, "a poll" + tag)
    a = Stream(s, "/polls/1/live")
    h = {k.lower(): v for k, v in a.r.getheaders()}
    c(a.r.status == 200 and h["content-type"] == "text/event-stream" and h["cache-control"] == "no-store", "the head of the answer" + tag, h)
    c(a.event() == (None, '{"votes": 0, "last": null}'), "the first event" + tag)
    c(s.post("/polls/1/votes?option=3").status == 204, "other requests run while the stream sleeps" + tag)
    c(a.event() == (None, '{"votes": 1, "last": 3}'), "the stream sees their changes" + tag)
    many = [Stream(s, "/polls/1/live") for _ in range(40)]
    c(all(m.event() == (None, '{"votes": 1, "last": 3}') for m in many), "many streams at once" + tag)
    s.parallel([lambda: s.post("/polls/1/votes?option=1") for _ in range(60)])
    def last(m):
        while True:
            n, d = m.event()
            if json.loads(d)["votes"] == 61: return True
    c(all(last(m) for m in many), "all of them reach the last state" + tag)
    for m in many[:39]: m.close()
    c(s.delete("/polls/1").status == 204 and a.event()[1:] != () and many[39].event() == ("end", "gone") and many[39].event() is None, "a named event, then the end" + tag)
    a.close()

    l = Stream(s, "/lines")
    c([l.event() for _ in range(5)] == [(None, "one\ntwo\nthree"), (None, ""), (None, "[1, 2]"), (None, "5"), None], "lines and values" + tag)
    c(s.get("/polls/9/live").status == 404 and s.get("/early").status == 409 and s.get("/titles").json() == [], "a failure before the first event is an ordinary answer, and undone" + tag)
    st = Stream(s, "/steps")
    c([st.event(), st.event(), st.event()] == [(None, "2"), (None, "caught"), None], "a failure after it ends the stream" + tag)
    c(s.get("/titles").json() == ["second"], "each part is stored or undone by itself" + tag, s.get("/titles").text)
    c("after the beginning" in log_text(s), "and is in the log" + tag)
    c(s.get("/bad").status == 500 and "`send` works only in a route" in log_text(s), "send in another route" + tag)
    c(s.get("/wait").status == 500 and "`sleep` would hold up all other requests" in log_text(s), "sleep in another route" + tag)
    c(s.request("HEAD", "/lines").status == 200, "HEAD" + tag)

    e = [Stream(s, "/endless") for _ in range(10)]
    c(all(x.event() for x in e) and moving(s) > 10, "ten endless streams" + tag)
    for x in e: x.close()
    c(until(lambda: moving(s) == 0) and "a try caught" not in log_text(s), "a route stops when its client has gone, and `try` does not keep it" + tag)

    x = Stream(s, "/count"); n = int(x.event()[1])                       # every event says what must be stored by then
    for _ in range(20): n = int(x.event()[1])
    s.proc.send_signal(signal.SIGKILL); s.proc.wait()
    while (ev := x.event() if n else None): n = int(ev[1])
    s.start()
    c(s.get("/titles").json().count("counted") >= n > 20, "what an event says is on the disk" + tag, n)

    x = Stream(s, "/endless"); x.event(); t = time.time(); s.proc.send_signal(signal.SIGTERM)
    try: code = s.proc.wait(5)
    except Exception: code = "still runs"
    c(code == 0 and time.time() - t < 2, "SIGTERM ends the streams and the service" + tag, (code, time.time() - t))

zepto, _ = args()
c = Checks("test_events")
for race in (False, True):
    s = start(build(zepto, PROGRAM, race=race))
    check(c, s, " (race detector)" if race else "")
    if race: c(races(s) == 0, "no data race", log_text(s)[-1500:])
    s.close()
c.done()
