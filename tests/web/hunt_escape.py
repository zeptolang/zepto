"""Escaping in answers: html"..." in text, attributes and links, nested Html and lists of Html;
csv_text with formulas; headers, redirect and Response with line breaks (response splitting);
passwords, tokens and req.bearer().

    python3 tests/web/hunt_escape.py path/to/zepto [--quick]

The places where html"..." is not safe are in found/07; here are the places that are.
"""
import collections, csv, html, io, re, time
from html.parser import HTMLParser
from urllib.parse import quote
from hunt_lib import Checks, args, build, raw, start

zepto, opt = args()
c = Checks("hunt_escape")
s = start(build(zepto, "hunt.zepto"))


class Parse(HTMLParser):
    """Collects what a browser would see: tags, attributes and text."""
    def __init__(self):
        super().__init__(convert_charrefs=True); self.tags, self.attrs, self.text = [], [], []
    def handle_starttag(self, tag, attrs): self.tags.append(tag); self.attrs += attrs
    def handle_startendtag(self, tag, attrs): self.handle_starttag(tag, attrs)
    def handle_data(self, d): self.text.append(d)
    def handle_comment(self, d): self.text.append(d)


ATTACKS = ['<script>alert(1)</script>', '"><img src=x onerror=alert(1)>', "'><img src=x onerror=alert(1)>", '</title><script>x</script>',
           '</textarea><script>x</script>', '--><script>x</script>', '&lt;script&gt;', '<!--', ']]><x>', '\u2028<b>', 'a\x00<b>', '<svg/onload=x>',
           '" onmouseover="x', "' onmouseover='x", '`onmouseover=x', '<a href="javascript:x">', '\xff']
for v in ATTACKS:
    page = s.get("/echo?s=" + quote(v)).text
    p = Parse(); p.feed(page)
    c(p.tags == ["p", "p", "a", "a", "iframe", "i"], f"/echo {v!r}: no new tags", p.tags)
    c(all(not k.startswith("on") for k, _ in p.attrs), f"/echo {v!r}: no event attributes", p.attrs)
    c(all(k in ("title", "href", "src") for k, _ in p.attrs), f"/echo {v!r}: no new attributes", p.attrs)
    title = dict(p.attrs).get("title")
    c(title == v.replace("\x00", "\x00") or v in ("\xff", "a\x00<b>") , f"/echo {v!r}: the title attribute holds the value exactly", title)

LINKS = {"http://a.example/x?y=1&z=2": True, "https://a.example": True, "HTTPS://a.example": True, "mailto:a@b.example": True, "/rel/path": True,
         "rel": True, "?q=1": True, "#frag": True, "//other.example/x": True, "./javascript:x": True,
         "javascript:alert(1)": False, "JaVaScRiPt:alert(1)": False, " javascript:alert(1)": False, "\tjavascript:alert(1)": False,
         "java\tscript:alert(1)": False, "java\nscript:alert(1)": False, "\x01javascript:alert(1)": False, "java\x00script:alert(1)": False,
         "vbscript:x": False, "data:text/html,<script>x</script>": False, "file:///etc/passwd": False, "jar:x": False, "x-unknown:y": False}
for v, kept in LINKS.items():
    p = Parse(); p.feed(s.get("/echo?s=" + quote(v)).text)
    hrefs = [x for k, x in p.attrs if k in ("href", "src")]
    if kept:
        c(all(h == v for h in hrefs), f"link {v!r} is kept as it is", hrefs)
    else:
        c(all(not re.match(r"\s*[a-z]+:", h.replace("\t", "").replace("\n", "").replace("\x00", ""), re.I) for h in hrefs), f"link {v!r} is removed", hrefs)

# nested Html, lists of Html, and a stored value in many places of one page
s.post("/products", json={"sku": "x1", "title": '<b>"T" & \'t\'</b>', "stock": 1, "tags": ["<i>", "a&b"], "link": "javascript:alert(1)"})
page = s.get("/products/1/page").text
p = Parse(); p.feed(page)
c(p.tags.count("li") == 2 and p.tags.count("b") == 2 and "i" not in p.tags, "lists of Html stay markup, values in them do not", p.tags)
c(page.count("&lt;b&gt;&#34;T&#34; &amp; &#39;t&#39;&lt;/b&gt;") >= 4, "the title is escaped in title, h1, attributes, comment and textarea", page[:300])
c("javascript" not in page, "a stored javascript: link does not reach the page", page)
c(s.get("/echo?s=" + quote("<b>")).text.count("&lt;b&gt;") == 6, "an inserted Html value is not escaped twice", s.get("/echo?s=%3Cb%3E").text)
c(s.get("/products/1/page").headers.get("content-type", "").startswith("text/html"), "pages are text/html")
c(s.get("/products/1/page").headers.get("x-content-type-options") == "nosniff", "answers have nosniff")
c(s.get("/products/1").headers.get("content-type", "").startswith("application/json"), "JSON is application/json")
c(s.get("/health").headers.get("content-type", "").startswith("text/plain"), "str is text/plain")
c(s.get("/products/99").headers.get("content-type", "").startswith("application/json"), "errors are application/json")

# CSV: no formulas for a spreadsheet, and the text reads back
cells = ["=1+1", "+1+1", "-1+1", "@SUM(A1)", "\t=1", "\r=1", '=HYPERLINK("http://x")', "-1 +cmd|' /C calc'!A0", "=", "+", "-", "@",
         "-nan", "+1_000", "-0x10", "+ 1", "- 1", '"=1"', ",=1", "-1,=1"]
numbers = ["-1", "+1", "1e5", "-1e5", "-.5", "0", "-0", "1.5"]
plain = ["text", "a,b", 'say "hi"', "line\nbreak", "", " =1", "\n=1", "１", "|calc", ";x"]
body = "\r\n".join('"' + x.replace('"', '""') + '"' for x in cells + numbers + plain)
rows = list(csv.reader(io.StringIO(s.post("/csv", data=body).text, newline="")))
for x, r in zip(cells + numbers + plain, rows):
    r = r or [""]          # an empty cell is an empty line
    if x in cells:
        c(not r[0][:1] in ("=", "+", "-", "@", "\t", "\r"), f"csv: {x!r} cannot run as a formula", r)
        c(r[0].lstrip("'") == x, f"csv: {x!r} keeps its text after the quote mark", r)
    else:
        c(r[0] == x, f"csv: {x!r} stays as it is", r)
c(len(rows) == len(cells + numbers + plain), "csv: one row per row", len(rows))
s.post("/products", json={"sku": "f1", "title": "=cmd|' /C calc'!A0", "stock": 2})
c("'=cmd" in s.get("/export.csv").text, "csv export of stored data is harmless", s.get("/export.csv").text)

# headers: line breaks never start a new header line
def head(path):
    out = raw(s.port, f"GET {path} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".encode())
    return out.split(b"\r\n\r\n")[0].split(b"\r\n")


for path in ["/go?to=" + quote("http://a/\r\nSet-Cookie: evil=1"), "/go?to=" + quote("http://a/\nSet-Cookie: evil=1"),
             "/go?to=" + quote("http://a/\rSet-Cookie: evil=1"), "/header?value=" + quote("v\r\nSet-Cookie: evil=1"),
             "/header?name=" + quote("X-A\r\nSet-Cookie: evil=1") + "&value=v", "/type?t=" + quote("text/html\r\nSet-Cookie: x=1"),
             "/header?value=" + quote("v\r\n\r\n<script>x</script>")]:
    lines = head(path)
    c(lines[0].startswith(b"HTTP/1.1 "), f"{path[:40]}: an answer", lines[:1])
    c(not any(l.lower().startswith(b"set-cookie") for l in lines[1:]), f"{path[:40]}: no header line of the attacker", lines)
    c(s.get(path).body.find(b"<script>") < 0, f"{path[:40]}: no body of the attacker", "")
c(s.get("/go?to=/x").headers.get("location") == "/x", "redirect sets Location")
c(s.get("/go?to=/x").status == 302, "redirect answers 302")

# passwords and tokens
h1, h2 = s.get("/hash?p=secret").json()["hash"], s.get("/hash?p=secret").json()["hash"]
c(h1 != h2 and "secret" not in h1, "two hashes of one password differ (salt) and do not contain it", (h1, h2))
c(s.post("/check", json={"p": "secret", "hash": h1}).json()["ok"] is True, "check_password accepts the password")
for wrong in ["Secret", "secret ", "", "secre"]:      # "secret\x00" is equal to "secret" in HMAC, as in Python
    c(s.post("/check", json={"p": wrong, "hash": h1}).json()["ok"] is False, f"check_password refuses {wrong!r}")
for bad in ["", "x", "pbkdf2-sha256$0$00$00", "pbkdf2-sha256$-1$00$00", "pbkdf2-sha256$1$zz$zz", "pbkdf2-sha256$$$", "$$$$$$",
            h1.replace("pbkdf2-sha256", "md5"), "pbkdf2-sha256$1$$", "pbkdf2-sha256$1$00$"]:
    a = s.post("/check", json={"p": "secret", "hash": bad})
    c(a.status == 200 and a.json()["ok"] is False, f"check_password with a broken hash {bad[:30]!r}: false, no error", f"{a.status} {a.text[:100]}")
toks = [s.get("/token").text for _ in range(200)]
c(all(len(t) == 32 and t.isalnum() and t.isascii() for t in toks) and len(set(toks)) == 200, "random_token(): 32 letters and digits, all different")
c(len(s.get("/token?n=1").text) == 1 and len(s.get("/token?n=10000").text) == 10000, "random_token(n) has n characters")
text = "".join(s.get("/token?n=10000").text for _ in range(20))
cnt = collections.Counter(text)
chi = sum((v - len(text) / 62) ** 2 / (len(text) / 62) for v in cnt.values())
c(len(cnt) == 62 and chi < 110, "random_token uses all 62 characters evenly (chi-square, 61 df)", chi)
for hdr, want in [("Bearer abc", "abc"), ("bearer abc", "abc"), ("BEARER abc", "abc"), ("Bearer   abc  ", "abc"), ("Bearer", ""), ("Bearer ", ""),
                  ("Basic abc", ""), ("abc", ""), ("Bearerabc", ""), ("Bearer a b", "a b"), ("", "")]:
    a = s.get("/bearer", headers={"Authorization": hdr})
    c(a.status == 200 and a.json()["token"] == want, f"req.bearer() of {hdr!r} is {want!r}", a.text[:100])
a = s.get("/me", token="x" * 100000)
c(a.status == 401, "a long unknown token: 401", a.status)
c(s.alive(), "the service lives at the end", s.output())
s.close()
c.done()
