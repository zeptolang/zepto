"""Files with ids at the edges, and what a new row gets then: C and Go.   ids.py ACC_GO REAL     in the container"""
import resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no core files of crashes
import json, os, shutil, signal, sys, tempfile
G, C = sys.argv[1], sys.argv[2]; sys.argv = ["exchange.py", G, C, "1"]
import exchange
box = tempfile.mkdtemp(); C0 = exchange.Native(box + "/h"); C0.end(signal.SIGTERM); head = open(box + "/h/tables.jsonl", "rb").read(); bad = 0
row = lambda i: b'[["Team", {"id": %d, "name": "n%d", "note": null}]]\n' % (i, i)
big = 2**63 - 1
for name, lines in {"id 2^63-1": row(big), "only marked 2^63-1": b'[["Team", %d]]\n' % big, "id 2^63-2": row(big - 1), "id 0": row(0), "id -5": row(-5), "id -5, 0, 3": row(3) + row(-5) + row(0), "min": row(-2**63) + row(big), "order": row(9) + row(2) + row(5), "deleted highest": row(9) + b'[["Team", 9]]\n', "deleted twice, never there": b'[["Team", 4], ["Team", 4], ["Team", 12]]\n',
                    "same row twice in a line": b'[["Team", {"id": 1, "name": "a", "note": null}], ["Team", {"id": 1, "name": "b", "note": "x"}]]\n', "empty lines": b"\n  \n[]\n" + row(1) + b"\r\n", "spaces": b' [ [ "Team" , { "id" : 1 , "name" : "a" , "note" : null } ] ] \n'}.items():
    out = []
    for b in (exchange.Go, exchange.Native):
        d = f"{box}/{b.name}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d); open(d + "/tables.jsonl", "wb").write(head + lines)
        x = b(d); r = [x.run(json.dumps([{"k": "add", "t": "Team", "v": {"name": f"new{k}"}}]).encode()) for k in range(3)]
        r += [x.run(json.dumps([{"k": "del", "t": "Team", "id": i}]).encode()) for i in (big, 0, -5, 1)] + [x.dump().split("\n")[0]]
        x.end(signal.SIGKILL); x = b(d); r.append(x.dump().split("\n")[0]); x.end(signal.SIGKILL); r.append(open(d + "/tables.jsonl", "rb").read()[len(head):]); out.append(r)
    ok = out[0] == out[1]; bad += not ok; print("ok " if ok else "DIFFERS", name, [a for a in out[1][:3]], out[1][-2][:200], *([] if ok else [out[0], out[1]]), sep="  ")
shutil.rmtree(box); print("IDS OK" if not bad else "IDS: DIFFERENCES"); sys.exit(bad != 0)
