"""A text from a request that is no real date, given to a function for dates: 400 and what is wrong, as up to version 0.2.6; 0.2.7
answered 500 "internal error". What the route changed is undone, and outside a request the message is the same as before."""
import os, subprocess, sys, tempfile
from pathlib import Path
from urllib.parse import quote
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
PROGRAM = '''
table Row { note: str }
route GET "/health" () -> str { return "ok" }
route GET "/rows" () -> int { return len(Row) }
route GET "/add" (d: str, n: int = 1) -> str { return add_days(d, n) }
route GET "/weekday" (d: str) -> int { return weekday(d) }
route GET "/between" (d: str) -> int { return days_between("2026-01-01", d) }
route GET "/from" (d: str) -> int { return days_between(d, "2026-01-01") }
route GET "/unix" (d: str) -> int { return unix_time(d) }
route POST "/keep" (d: str) -> str { Row.add(note=d)
    return add_days(d, 1) }
route GET "/caught" (d: str) -> str { try { return add_days(d, 1) } catch e { return f"caught: {e}" } }
route GET "/other" (d: str) -> int { let n = 0
    try { n = weekday(d) } catch _ {}
    return [1][n + 5] }
fn main() {
    if args()[0] == "try" { print(add_days(args()[1], int(args()[2]))) } else { serve(port=int(args()[0]), data=args()[1]) }
}
'''
WRONG = ["2026-02-30", "2026-13-01", "x", "", "2026-1-1", "0000-01-01", "2026-01-01T25:00", "2026-01-01 "]


def main():
    c = Checks("20_wrong_dates")
    with tempfile.TemporaryDirectory(prefix="t20-") as work:
        Path(work, "p.zepto").write_text(PROGRAM)
        p = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=work, capture_output=True, text=True)
        assert p.returncode == 0, p.stderr
        s = Server([work + "/p"]); s.start()
        try:
            def get(path, status, body):
                r = s.get(path); c(r.status == status and r.json() == body if status != 200 else (r.status, r.text) == (200, body), path, (r.status, r.text))
            for d in WRONG:
                e = {"error": f"not a date or time: '{d}'"}
                for path in ("add", "weekday", "unix"): get(f"/{path}?d={quote(d)}", 400, e)
                if d[:10] != "2026-01-01":  # days_between looks at the day alone
                    for path in ("between", "from"): get(f"/{path}?d={quote(d)}", 400, e)
            for path in ("/add?d=9999-12-31", "/add?d=0001-01-01&n=-1", "/add?d=2026-01-01&n=4000001"): get(path, 400, {"error": "the date is out of range"})
            get("/add?d=2026-02-28", 200, "2026-03-01"); get("/weekday?d=2026-12-24", 200, "3")
            r = s.post("/keep?d=2026-02-30"); c(r.status == 400, "a route that has added a row", r.status)
            get("/rows", 200, "0")
            get("/caught?d=2026-02-30", 200, "caught: not a date or time: '2026-02-30'")
            r = s.get("/other?d=x"); c(r.status == 500, "another error behind a caught one stays a 500", (r.status, r.text))
            c("GET /other" in s.output() and "GET /add" not in s.output(), "the log names only the error of the program", s.output())
        finally: s.close()
        for day, n, says in (("2026-02-30", "1", "not a date or time: '2026-02-30'"), ("9999-12-31", "1", "the date is out of range")):
            p = subprocess.run([work + "/p", "try", day, n], capture_output=True, text=True)
            c(p.returncode == 1 and p.stderr.startswith("runtime error: " + says + "\n"), "without a request", p.stderr)
    c.done()


main()
