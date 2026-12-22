"""Bytes that are not UTF-8, from a header or from the raw body, and names that no file can have are the fault of
the request: the answer was 500 and is 400, and nothing is stored."""
import http.client, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "found"))
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table T { s: str }

route POST "/header" (req: Request) { T.add(s=req.header("X-Key") ?? "") }

route POST "/body" (req: Request) { T.add(s=req.text()) }

route POST "/file/{name}" (name: str, req: Request) { write_file("/tmp/./" + name, req.text()) }

route POST "/lost" (req: Request) { write_file("/tmp/zepto-none/x", req.text()) }

route GET "/all" () -> [str] { return [t.s for t in T] }
'''))
s, c = start(prog), Checks("bytes from requests")

def ask(path, body=b"", key=None):
    k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=10)
    k.putrequest("POST", path)
    if key is not None: k.putheader("X-Key", key)
    k.putheader("Content-Length", str(len(body))); k.endheaders(body)
    r = k.getresponse(); text = r.read().decode(); k.close()
    return r.status, text

# a name may have 255 characters on macOS and 255 bytes on Linux
for what, got in (("a header", ask("/header", key=b"\xff\xfe")), ("the body", ask("/body", b"\xff\xfe")), ("a long name", ask("/file/" + "a" * 300, b"x"))):
    c(got[0] == 400 and "/tmp" not in got[1], f"{what}: 400, without a path of the server", got)
c(ask("/file/a%00b", b"x") == (404, '{"error": "not found"}'), "a name with 0 is the name of nothing", ask("/file/a%00b", b"x"))
c(ask("/lost", b"x")[0] == 500, "a missing folder is the fault of the program")
c(ask("/header", key="é".encode())[0] == 204 and ask("/body", "é".encode())[0] == 204, "text is stored")
c(s.get("/all").json() == ["é", "é"], "and nothing else", s.get("/all").text)
s.close()
verdict(c)
