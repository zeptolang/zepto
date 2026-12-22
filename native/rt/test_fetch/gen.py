"""Random input for `harness answers` and `harness urls`; what Go made of it is in answers.want.gz and urls.want.gz.
    gen.py answers COUNT SEED > FILE      gen.py urls COUNT SEED > FILE"""
import gzip, random, sys, zlib

r = random.Random(int(sys.argv[3]))
NAMES = ["Content-Type", "content-type", "X-A", "x-a", "X-B", "Set-Cookie", "set-cookie", "Connection", "Pragma", "Cache-Control", "Trailer", "Upgrade", "Content-Encoding", "Location",
         "Transfer-Encoding", "Content-Length", "a", "A-b-C", "X Y", "x_y", "", "X-\xe9", "X:", "ETAG", "Date"]
VALUES = ["", "a", "text/html", "close", "keep-alive", "Keep-Alive, close", "no-cache", "a, b", " x ", "\tx\t", "x\x00y", "x\x01", "x\ry", "x\x7f", "\xe9\xff", "chunked", "CHUNKED", "gzip", "GZIP",
          "identity", "chunked, gzip", "X-T", "Content-Length", "X-T, trailer", "upgrade", "Upgrade", "websocket", "/x", "h:/%zz", '"q"', "x" * 90, "5", "0", "+5", "-1", "5, 5", "9223372036854775807",
          "9223372036854775808", "0x5", "5 ", "007"]
NL = ["\r\n"] * 30 + ["\n", "\r", "\r\r\n", "", "\n\n"]

def data():
    k = r.random()
    if k < .3: return b""
    if k < .6: return bytes(r.randrange(97, 123) for _ in range(r.randrange(1, 40)))
    if k < .9: return bytes(r.randrange(256) for _ in range(r.randrange(1, 400)))
    return (b"abcdefgh%d" % r.randrange(9)) * r.randrange(1, 900)

def zipped(d):
    if r.random() < .2: d += d
    c = zlib.compressobj(r.randrange(0, 10), zlib.DEFLATED, 31, r.choice([1, 8, 9]), r.choice([0, 1, 2, 3, 4]))
    z = b"".join([c.compress(d[:len(d) // 2]), c.flush(r.choice([zlib.Z_SYNC_FLUSH, zlib.Z_FULL_FLUSH])) if r.random() < .3 else b"", c.compress(d[len(d) // 2:]), c.flush()])
    if r.random() < .15:    # a header with more in it
        flags = r.randrange(32)
        h = bytes([31, 139, 8, flags]) + bytes(6)
        if flags & 4: h += b"\x03\x00abc"
        if flags & 8: h += b"n" * r.choice([0, 5, 511, 512]) + b"\0"
        if flags & 16: h += b"comment\0"
        if flags & 2: h += (zlib.crc32(h) & 0xffff).to_bytes(2, "little") if r.random() < .8 else b"xx"
        z = h + z[10:]
    if r.random() < .15: z += zipped(b"second")
    if r.random() < .05: z += r.choice([b"\0", b"junk", b"\0" * 12])
    if r.random() < .25: z = mutate(z, r.choice([1, 1, 2, 5]))
    return z

def chunks(d):
    out, at = b"", 0
    while at < len(d):
        n = r.choice([1, 2, 10, 100, 5000, len(d)])
        c = d[at:at + n]
        at += n
        size = b"%x" % len(c)
        k = r.random()
        if k < .05: size = size.upper() + b";ext=1"
        elif k < .07: size = b"000" + size + b" \t"
        elif k < .08: size = b"0" * 17 + size
        elif k < .09: size = r.choice([b"", b"g", b"-1", b" 5", b"5" * 16, b";x", b"1" + b";" + b"x" * r.choice([4000, 4092, 4093, 4094, 4095, 9000])])
        out += size + (b"\r\n" if r.random() < .995 else r.choice([b"\n", b"\r", b"\r\r\n"])) + c + (b"\r\n" if r.random() < .995 else r.choice([b"\n", b"", b"xx"]))
    k = r.random()
    out += b"0\r\n" if k < .97 else r.choice([b"", b"0\n", b"0", b"00;a\r\n"])
    if r.random() < .1: out += r.choice([b"X-T: 1\r\n", b"X-T: 1\r\nY: 2\r\n", b"bad\r\n", b" a: b\r\n", b"X-T: " + b"v" * r.choice([4000, 4085, 4086, 4087, 4088, 4089, 5000]) + b"\r\n", b"a b: c\r\n d\r\n", b": x\r\n"])
    return out + (b"\r\n" if r.random() < .97 else r.choice([b"", b"\r", b"\n", b"\r\nmore"]))

def mutate(b, n):
    b = bytearray(b)
    for _ in range(n):
        if not b: break
        i, k = r.randrange(len(b)), r.randrange(5)
        if k == 0: b[i] = r.randrange(256)
        elif k == 1: del b[i:i + r.randrange(1, 6)]
        elif k == 2: b[i:i] = bytes(r.randrange(256) for _ in range(r.randrange(1, 5)))
        elif k == 3: b[i] ^= 1 << r.randrange(8)
        else: b[i:i] = b[i:i + r.randrange(1, 30)]
    return bytes(b)

def head(status):
    version = r.choice(["HTTP/1.1"] * 20 + ["HTTP/1.0"] * 4 + ["HTTP/2.0", "HTTP/0.9", "http/1.1", "HTTP/1.2", "HTTP/1", "HTTP/1.10", "HTP"])
    return version + r.choice([" "] * 30 + ["  ", "", "\t"]) + status + r.choice([" OK", " OK", "", " ", "  Not Found"])

def answer():
    out = b""
    for _ in range(r.choice([0] * 9 + [1, 3])):   # answers before the real one
        out += (head(r.choice(["100", "102", "103", "199"])) + "\r\n" + r.choice(["", "", "X-Early: 1\r\n", "Content-Length: 5\r\n", "Transfer-Encoding: x\r\n"]) + "\r\n").encode("latin1")
    status = r.choice(["200"] * 12 + ["201", "204", "304", "301", "302", "307", "404", "500", "101", "999", "099", "20", "2000", "abc", "+20", "-20", "", "1e2", "000"])
    d = data()
    lines, body = [], d
    kind = r.random()
    gz = r.random() < .35
    if gz: lines.append("Content-Encoding: " + r.choice(["gzip"] * 8 + ["GZIP", "gzip, x", "deflate"])); body = zipped(d)
    if kind < .4:
        lines.append("Transfer-Encoding: " + r.choice(["chunked"] * 12 + ["Chunked", "gzip", "chunked, chunked"]))
        if r.random() < .05: lines.append("Transfer-Encoding: chunked")
        if r.random() < .1: lines.append("Content-Length: " + r.choice(["5", "x"]))
        body = chunks(body)
    elif kind < .75:
        n = len(body) + r.choice([0] * 15 + [1, -1, 100, 11 << 20])
        lines.append("Content-Length: %d" % n)
        if r.random() < .05: lines.append("content-length:  %d " % r.choice([n, n + 1]))
    for _ in range(r.randrange(5)):
        n, v = r.choice(NAMES[:14] if r.random() < .8 else NAMES), r.choice(VALUES)
        lines.append(n + r.choice([": "] * 20 + [":", " : ", ":\t", ""]) + v + r.choice([""] * 30 + ["\r\n more", "\r\n\t\r\n x", "\n\tmore"]))
    r.shuffle(lines)
    text = head(status) + r.choice(NL)
    for l in lines: text += l + (r.choice(NL) if r.random() < .3 else "\r\n")
    text += "\r\n" if r.random() < .99 else r.choice(["", "\n", " \r\n\r\n"])
    out += text.encode("latin1") + body
    k = r.random()
    if k < .12: out = mutate(out, r.choice([1, 1, 1, 3, 10]))
    elif k < .2: out = out[:r.randrange(len(out) + 1)]
    elif k < .22: out += b"garbage"
    elif k < .225: out = bytes(r.randrange(256) for _ in range(r.randrange(200)))
    return out

PIECES = ["http", "https", "HTTP", "ftp", "1a", "", "://", ":/", ":", "//", "/", "?", "#", "@", "[", "]", "::1", "fe80::1", "%25", "%", "%20", "%41", "%zz", "%2", "%C3%A9", "%2F", "%0a", "a", "b.c",
          "localhost", "127.0.0.1", "1.2.3.256", "::ffff:1.2.3.4", "en0", "3", ":80", ":0080", ":99999", ":x", ":", " ", "\n", "\x7f", "\t", "\xe9", "<", ">", '"', "'", "(", "!", "*", "^", "|", "\\", "{", "~", "+",
          "&", "=", ";", ",", "..", ".", "-", "_", "user", "user:pw", "q=1", "x y"]

def address():
    if r.random() < .25: return "".join(r.choice(PIECES) for _ in range(r.randrange(1, 9)))
    host = r.choice(["h", "a.b", "h:80", "h:", ":80", "", "[::1]", "[::1]:8", "[::1]x", "[fe80::1%25en0]:1", "[fe80::1%en0]", "[1:2:3:4:5:6:7:8]", "[1.2.3.4]", "[::1.2.3.4]", "[::]", "[1::2::3]", "[12345::]", "A.B", "h:1:2", "%41", "a%C3%A9", "a b", "a%25b"])
    if r.random() < .2: host = r.choice(["u@", "u:p@", "u:@", ":p@", "@", "a@b:c@", "u%40x:p%3a@", "u%zz@", "u^@", "u p@"]) + host
    path = "".join(r.choice(["/"] * 6 + PIECES[11:]) for _ in range(r.randrange(5)))
    return r.choice(["http://"] * 8 + ["https://", "HttP://", "x+y://"]) + host + r.choice(["", "/", "/", "/"]) + path

out = sys.stdout
for _ in range(int(sys.argv[2])):
    if sys.argv[1] == "urls":
        out.write((address().encode("latin1" if r.random() < .5 else "utf-8").hex() or "-") + "\n")
    else:
        b = answer()
        out.write("%s %d %s\n" % (r.choice(["GET"] * 9 + ["HEAD"]), r.choice([0] * 8 + [1, 2]), b.hex() or "-"))
