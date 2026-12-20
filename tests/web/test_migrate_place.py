"""A migrate that fails names the line of its body where it failed, and the id of the row.

    python3 tests/web/test_migrate_place.py path/to/zepto
"""
import os, subprocess, tempfile
from hunt_lib import Checks, args
from webtest import Server

V1 = '''table Item { name: str }

route POST "/items" (name: str = body) -> 201 {str: int} { return {"id": Item.add(name=name).id} }

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''
MIGRATE = '''migrate "sizes from names" (row: Item) {
    let n = len(row.name)
    if n > 2 {
        row.name = row.name.upper()
    }
    row.size = int(row.name)
}

'''
V2 = MIGRATE + V1.replace("table Item { name: str }", "table Item { name: str, size: int }").replace("Item.add(name=name)", "Item.add(name=name, size=0)")


def main():
    zepto, _ = args()
    c = Checks("test_migrate_place")
    with tempfile.TemporaryDirectory() as d:
        bins = []
        for i, src in enumerate((V1, V2)):
            open(f"{d}/p.zepto", "w").write(src)
            r = subprocess.run([os.path.abspath(zepto), "build", f"{d}/p.zepto", "-o", f"{d}/v{i}"], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            bins.append(f"{d}/v{i}")
        s = Server([bins[0]]).start()
        c(s.post("/items", json={"name": "7"}).status == 201 and s.post("/items", json={"name": "tea"}).status == 201, "two rows")
        s.stop()
        p = subprocess.run([bins[1], "0", s.dir], capture_output=True, text=True, timeout=60)
        c(p.returncode != 0 and "failed for row 2 of `Item`" in p.stderr and "at p.zepto:6" in p.stderr, "the message names the row and the line", p.stderr)
        s.close()
    c.done()


main()
