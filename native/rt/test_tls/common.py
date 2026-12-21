"""What the test scripts share: the server with its certificates, and the harness."""
import os, subprocess, sys, tempfile, time

NAMES = ["localhost", "a.example.test", "a.b.example.test", "example.test", "n77.example.test", "my_host.example.test", "LOCALHOST"]


def hx(s):
    return s.encode().hex() or "-"


def unhx(s):
    return b"" if s == "-" else bytes.fromhex(s)


class Server:
    def __init__(self, binary):
        self.dir = d = tempfile.mkdtemp(prefix="ztls")
        self.sha1(d)
        self.p = subprocess.Popen([binary, "serve", d], stdin=subprocess.PIPE)
        while not os.path.exists(d + "/cases"):
            time.sleep(0.05)
            if self.p.poll() is not None:
                sys.exit("the server did not start")
        self.cases = [l.split() for l in open(d + "/cases")]  # name port host path want
        with open(d + "/hosts", "w") as f:
            for n in NAMES:
                f.write("127.0.0.1 %s\n" % n)
        self.env = dict(os.environ, SSL_CERT_FILE=d + "/ca.pem", SSL_CERT_DIR=d + "/none", ZTLS_HOSTS=d + "/hosts")

    def sha1(self, d):
        """Certificates signed with SHA-1: one of a server, and one of an issuer in between."""
        def ssl(*a):
            subprocess.run(["openssl", *a], cwd=d, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        open(d + "/ca.ext", "w").write("basicConstraints=critical,CA:TRUE\nkeyUsage=keyCertSign\n")
        open(d + "/leaf.ext", "w").write("subjectAltName=DNS:localhost\n")
        ssl("req", "-x509", "-newkey", "rsa:2048", "-nodes", "-keyout", "sha1-root.key", "-out", "sha1-root.pem", "-subj", "/CN=SHA-1 root", "-days", "30")
        for name, by, digest, ext in [("inter", "sha1-root", "-sha1", "ca.ext"), ("sha1", "sha1-root", "-sha1", "leaf.ext"), ("sha1-issuer", "inter", "-sha256", "leaf.ext")]:
            ssl("req", "-newkey", "rsa:2048", "-nodes", "-keyout", name + ".key", "-out", name + ".csr", "-subj", "/CN=" + name)
            ssl("x509", "-req", digest, "-in", name + ".csr", "-CA", by + ".pem", "-CAkey", by + ".key", "-set_serial", str(hash(name) % 10**6), "-days", "30", "-extfile", ext, "-out", name + ".pem")
        open(d + "/sha1-issuer.pem", "a").write(open(d + "/inter.pem").read())

    def port(self, name):
        return next(int(c[1]) for c in self.cases if c[0] == name)

    def stop(self):
        self.p.stdin.close()
        self.p.wait()
        subprocess.run(["rm", "-rf", self.dir])


def request(url, method="GET", body="", timeout="10", close=False):
    """close: a connection of its own, which is not kept for the next request."""
    return " ".join([hx(url), hx(method), hx(body), timeout] + ([hx("Connection"), hx("close")] if close else []))


def ask(command, lines, env):
    """One answer per line: ("OK", status, body, headers) or ("ERR", text)."""
    r = subprocess.run(command, input="\n".join(lines) + "\n", capture_output=True, text=True, env=env)
    if r.returncode or r.stderr:
        print(r.stderr[-3000:], "exit", r.returncode)
    out = []
    for l in r.stdout.splitlines():
        f = l.split(" ")
        if f[0] == "ERR":
            out.append(("ERR", unhx(f[1]).decode("utf-8", "replace")))
        else:
            h = [unhx(x).decode() for x in f[4:]]
            out.append(("OK", int(f[1]), unhx(f[3]), dict(zip(h[::2], h[1::2]))))
    return out
