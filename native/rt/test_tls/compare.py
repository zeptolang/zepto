"""compare.py SERVER BLOB HARNESS [-q]: every case of server/main.go through tls.c and through the http.Client of the
Go build. Both must accept and refuse the same; a difference needs a reason in KNOWN. -q: only what is wrong."""
import sys
from common import Server, ask, request

KNOWN = {  # name: (ours, theirs, why)
    "key-p521": ("ERR", "OK", "ring has no P-521"),
    "curve-p521": ("ERR", "OK", "ring has no P-521; a server that has only this one curve is hard to find"),
    "weak-rsa1024": ("ERR", "OK", "Go takes RSA keys from 1024 bits on; 2048 has been the least for public sites since 2014"),
    "weak-issuer-rsa1024": ("ERR", "OK", "as weak-rsa1024"),
    "tls-1.2-cbc": ("ERR", "OK", "rustls has only suites with authenticated encryption; CBC is Go's last choice"),
    "leaf-is-a-ca": ("ERR", "OK", "webpki refuses the certificate of an authority as that of a server, unless it is itself in the list of roots"),
    "end-cut-no-length-1.2": ("ERR", "OK", "Go gives half an answer as if it were whole; fetch.h asks for an error"),
    "end-cut-no-length-1.3": ("ERR", "OK", "as 1.2"),
}


def main():
    quiet = "-q" in sys.argv
    server, blob, harness = [a for a in sys.argv[1:] if a != "-q"]
    s = Server(server)
    cases = [c for c in s.cases if not c[0].startswith("=")]
    lines = [request("https://%s:%s%s" % (c[2], c[1], c[3]), timeout="0.7" if c[4] == "time" else "10") for c in cases]
    ours = ask([harness, blob, "cases"], lines, s.env)
    theirs = ask([server, "client"], lines, s.env)
    s.stop()
    bad = 0
    if len(ours) != len(cases) or len(theirs) != len(cases):
        print("answers: %d and %d of %d" % (len(ours), len(theirs), len(cases)))
        bad = 1
    for c, a, b in zip(cases, ours, theirs):
        name, want = c[0], c[4]
        texts = [x[1].split(": ", 1)[1].replace(c[1], "PORT") if x[0] == "ERR" else "%d %r %s" % (x[1], x[2][:12], x[3].get("X-Tls", "")) for x in (a, b)]
        known = KNOWN.get(name)
        why = ""
        if known and (a[0], b[0]) == known[:2]:
            why = "known: " + known[2]
        elif a[0] != b[0] or (a[0] == "OK" and (a[1:3] != b[1:3] or a[3].get("X-Tls") != b[3].get("X-Tls"))):
            why = "DIFFERENT"
        elif want == "ok" and a[0] != "OK" or want in ("no", "time") and a[0] != "ERR":
            why = "NOT AS MEANT (%s)" % want
        elif want == "time" and "no answer within" not in texts[0]:
            why = "NOT A TIMEOUT"
        if why and not why.startswith("known"):
            bad += 1
        if not quiet or why:
            print("%-34s %s" % (name, why))
            print("    ours: %s" % texts[0])
            print("    Go:   %s" % texts[1])
    print("%d cases, %d accepted, %d refused, %d wrong" % (len(cases), sum(a[0] == "OK" for a in ours), sum(a[0] == "ERR" for a in ours), bad))
    print("COMPARE OK" if not bad else "COMPARE FAILED")
    sys.exit(bool(bad))


main()
