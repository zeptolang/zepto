"""Writes the first inputs of the fuzzers: python3 seeds.py OUT makes OUT/web, OUT/form, OUT/json, OUT/fetch, OUT/dns, OUT/text."""
import gzip, os, sys, zlib

out = sys.argv[1]


def write(kind, items):
    os.makedirs(f"{out}/{kind}", exist_ok=True)
    for i, b in enumerate(items):
        with open(f"{out}/{kind}/seed{i:03}", "wb") as f:
            f.write(b)


def req(line, *headers, body=b""):
    return line + b" HTTP/1.1\r\nHost: x\r\n" + b"".join(h + b"\r\n" for h in headers) + b"\r\n" + body


def post(path, kind, body, *headers):
    return req(b"POST " + path, b"Content-Type: " + kind, b"Content-Length: %d" % len(body), *headers, body=body)


item = b'{"a":"x\\u00e9","n":12,"f":1.5e2,"l":[1,2,-3],"m":{"k":"v"},"b":true,"kids":[{"a":"y"}]}'
multi = (b'--XX\r\nContent-Disposition: form-data; name="a"\r\n\r\nhello\r\n--XX\r\nContent-Disposition: form-data; name="f"; '
         b'filename="a/b.txt"\r\nContent-Type: text/plain\r\n\r\nbytes\r\n--XX--\r\n')
qp = (b'--XX\r\nContent-Disposition: form-data; name*=utf-8\'\'a%20b; x="\\"q"\r\nContent-Transfer-Encoding: quoted-printable\r\n'
      b'X: 1\r\n continued\r\n\r\na=3Db=\r\nc  \r\n--XX--\r\n')
form = b"a=1+2&n=3&l=1&l=2&a=%41&b=true"
chunk = b"5\r\nhello\r\n3;ext=1\r\nabc\r\n0\r\nTrailer: x\r\n\r\n"
get = req(b"GET /a/b%20c?q=%3Cb%3E&n=5&f=1.5&c=v", b"Cookie: s=1; t=2", b"X: 1", b"X: 2")
web = [
    get, get + get, req(b"GET /", b"Connection: close"), req(b"HEAD /a/x"), req(b"GET /none"), req(b"DELETE /w"),
    post(b"/w", b"text/plain", b"hello"), post(b"/j", b"application/json", item), post(b"/j", b"application/x-www-form-urlencoded", form),
    post(b"/j", b"multipart/form-data; boundary=XX", multi), post(b"/u", b"multipart/form-data; boundary=\"XX\"", multi),
    post(b"/u", b"multipart/form-data; boundary=XX", qp), post(b"/w", b"text/plain", b"y" * 700), post(b"/w", b"text/plain", b"y" * 600) + get,
    req(b"POST /w", b"Transfer-Encoding: chunked", body=chunk), req(b"POST /w", b"Transfer-Encoding: chunked", body=chunk) + get,
    req(b"POST /w", b"Transfer-Encoding: chunked", b"Content-Length: 5", body=chunk), req(b"POST /none", b"Transfer-Encoding: chunked", body=chunk) + get,
    req(b"POST /w", b"Content-Length: 5", b"Content-Length: 6", body=b"hello"), req(b"POST /w", b"Expect: 100-continue", b"Content-Length: 5", body=b"hello") + get,
    req(b"POST /w", b"Transfer-Encoding: chunked", body=b"400\r\n" + b"z" * 1024 + b"\r\n0\r\n\r\n") + get,
    b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n" + get, b"GET http://h/a/b HTTP/1.1\r\nHost: y\r\nA: b\r\n c\r\n\r\n", req(b"GET /x"),
    b"POST /w HTTP/1.1\nHost: x\nContent-Length: 2\n\nab\r\n\r\nGET / HTTP/1.1\r\nHost: x\r\n\r\n", b"CONNECT h:1 HTTP/1.1\r\nHost: h\r\n\r\n", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n",
]
write("web", [bytes([o]) + w for i, w in enumerate(web) for o in ((1 + i % 5) | 8 * (i & 1) | 16 * (i & 2),)])

media = [b"text/html; charset=utf-8", b"multipart/form-data; boundary=XX", b'a/b; x="q\\"r"; y*0=a; y*1=b; z*=utf-8\'en\'%41', b'multipart/form-data; boundary="a b"; name=x']
write("form", [b"\0" + m for m in media] + [b"\1" + multi, b"\1" + qp, b"\2" + b"a=b; c=\"d\"; e", b"\3" + b"value", b"\1--XX\r\n\r\n\r\n--XX--",
                                            b"\1" + b"".join(b'--XX\r\nContent-Disposition: form-data; name="a%d"\r\n\r\n%d\r\n' % (i, i) for i in range(5)) + b"--XX--"])
js = [item, b"[]", b'[1,[2,[3,{"a":[]}]]]', b'{"n":9007199254740993}', b'{"f":-0.0,"l":[1e3,2.0]}', b'{"a":"\\ud83d\\ude00\\n"}', b'{"a":null,"f":null}', b"1e400", b'"x"', b"123456789012345678901234567890",
      b'{"kids":' * 20 + b"[]" + b"}" * 20, b'{"m":{"a":"b","a":"c"}} x']
write("json", [bytes([o]) + j for j in js for o in (0, 1)])
ok = b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n"
gz = gzip.compress(b"hello hello hello " * 20, mtime=0)
stored = zlib.compressobj(0, zlib.DEFLATED, 31)
stored = stored.compress(b"abc" * 30) + stored.flush()
fixed = zlib.compressobj(9, zlib.DEFLATED, 31, 8, zlib.Z_FIXED)
fixed = fixed.compress(b"some text, some text") + fixed.flush()
fetch = [ok + b"Content-Length: 5\r\n\r\nhello", ok + b"Transfer-Encoding: chunked\r\n\r\n" + chunk, ok + b"\r\nuntil the end", b"HTTP/1.1 204 No Content\r\n\r\n", b"HTTP/1.1 100 Continue\r\n\r\n" + ok + b"Content-Length: 1\r\n\r\nx",
         ok + b"Set-Cookie: a=b\r\nSet-Cookie: c=d\r\nX: y\r\n z\r\nContent-Length: 0\r\n\r\n", b"HTTP/1.0 302 Found\r\nLocation: http://a/\r\n\r\n"]
fetch += [ok + b"Content-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(g) + g for g in (gz, stored, fixed, gz + fixed)]
urls = [b"http://a.example/x?y=1 2", b"https://u:p%40@[::1]:8443/a%20b/\xc3\xa9?q#f", b"http://1.2.3.4", b"HTTP://A:/"]
write("fetch", [bytes([i % 6 | (i % 3) << 3]) + f for i, f in enumerate(fetch)] + [b"\x40" + u for u in urls])
# what follows the id and the question in an answer: flags and counts, then the records
name = b"\xc0\x0c"
rec = lambda t, d: name + bytes([0, t, 0, 1, 0, 0, 0, 9]) + len(d).to_bytes(2, "big") + d
head = lambda an, code=0: bytes([0x81, 0x80 | code, 0, 1, 0, an, 0, 0, 0, 0])
write("dns", [head(1) + rec(1, b"\1\2\3\4"), head(1) + rec(28, bytes(16)) + b"x", head(2) + rec(5, b"\1a\xc0\x10") + rec(1, b"\1\2\3\4"), head(0, 3), head(0), b"[fe80::1%3]:53"])
text = [b"\0http://a/?x=1&amp;y=2", b"\0&#106;avascript:alert(1)", b"\1<a href='x'>&\"", b"\2a,b\r\n\"c \"\"d\"\"\",=1+1\n", b"\3http://u:p@[::1%25en0]:80/a%20b?q#f", b"\0 java&Tab;script&colon;x", b"\3http://xn--a.example:443/../x"]
write("text", text)
