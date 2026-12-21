"""End-to-end tests for native `fetch` (HTTP + HTTPS via rustls) and `fake_fetch`:
  1. CLI HTTP `fetch` differential tests vs Go 0.2.6 (GET/POST/PUT/HEAD, headers,
     gzip, chunked, redirect, 404/500/204, timeouts, refused connection, fake_fetch),
     plus DNS failure and password redaction.
  2. Mach-O / ELF layout check: fetch binaries carry TLS segments (+ _dlopen/_dlsym on
     macOS) while non-fetch binaries carry none.
  3. Concurrent `fetch` inside HTTP routes via `rt_wait`: 20 slow fetches in parallel
     while `/fast` stays responsive, plus SIGTERM cancelling in-flight fetches with
     `"the service stops"`.
  4. End-to-end local HTTPS (`rt_tls_link` + `tls_arm64.elf`) on both Linux and macOS:
     self-signed cert refusal, untrusted CA refusal (exercising macOS SecTrust via
     dyld `_dlopen`/`_dlsym` when SSL_CERT_FILE is unset), custom CA (`SSL_CERT_FILE`)
     GET/POST parity vs Go, and 10 concurrent HTTPS fetches inside HTTP routes.

Usage (Linux container or macOS host):
    python3 tests/native/webfetch.py build/zepto
    python3 tests/native/webfetch.py build/zepto-darwin

Ends with WEBFETCH OK or WEBFETCH FAILED."""
import concurrent.futures
import gzip
import http.server
import os
import re
import shlex
import shutil
import signal
import socket
import ssl
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import webdiff

CLI_PROG = r'''
fn run_req(url: str, method: str, body: str, hdrs: {str: str}, to: float) -> str {
    try {
        let r = fetch(url, method=method, body=body, headers=hdrs, timeout=to)
        let xh = r.headers.get("X-Resp", "-")
        return f"OK {r.status} ct={r.type} xr={xh} body={r.body}"
    } catch e {
        return f"ERR {e}"
    }
}

fn main() {
    let a = args()
    let mode = a[0]
    if mode == "http" {
        let base = a[1]
        let closed = a[2]
        print("get:", run_req(base + "/echo?k=v&a=1", "GET", "", {}, 5.0))
        print("post:", run_req(base + "/echo", "POST", "hello post", {"X-Req": "abc"}, 5.0))
        print("put:", run_req(base + "/echo", "PUT", "put-data", {"X-Req": "p"}, 5.0))
        print("head:", run_req(base + "/echo", "HEAD", "", {}, 5.0))
        print("gzip:", run_req(base + "/gzip", "GET", "", {}, 5.0))
        print("chunked:", run_req(base + "/chunked", "GET", "", {}, 5.0))
        print("redir:", run_req(base + "/redir", "GET", "", {}, 5.0))
        print("s404:", run_req(base + "/status/404", "GET", "", {}, 5.0))
        print("s500:", run_req(base + "/status/500", "GET", "", {}, 5.0))
        print("s204:", run_req(base + "/status/204", "GET", "", {}, 5.0))
        print("timeout:", run_req(base + "/slow?ms=400", "GET", "", {}, 0.1))
        print("to0:", run_req(base + "/echo", "GET", "", {}, 0.0))
        print("toneg:", run_req(base + "/echo", "GET", "", {}, -1.0))
        print("refused:", run_req(closed + "/x", "GET", "", {}, 2.0))
        try {
            fake_fetch("https://x.test/", Response("ok"))
            print("fake: UNEXPECTED OK")
        } catch e {
            print("fake:", e)
        }
        return
    }
    if mode == "redact" {
        print(run_req("http://alice:TOPSECRET@" + a[1] + "/secret", "GET", "", {}, 2.0))
        return
    }
    if mode == "dns" {
        print(run_req("http://no-such-host.invalid/", "GET", "", {}, 2.0))
        return
    }
    if mode == "https" {
        print(run_req(a[1], a[2], a[3], {"X-Req": "tls"}, 5.0))
        return
    }
    if mode == "upload413" {
        let big = "x" * int(a[2])
        print(run_req(a[1], "POST", big, {"X-Req": "big"}, 5.0))
        return
    }
}
'''

SVC_PROG = r'''
let upstream = ""
let tls_upstream = ""

route GET "/fast" () -> str {
    return "fast"
}

route GET "/proxy/{id}" (id: str) -> str {
    let r = fetch(upstream + "/slow?ms=350&id=" + id, timeout=5.0)
    return "id=" + id + ":" + str(r.status) + ":" + r.body
}

route GET "/hang" () -> str {
    let r = fetch(upstream + "/hang", timeout=10.0)
    return r.body
}

route GET "/https_proxy/{id}" (id: str) -> str {
    let r = fetch(tls_upstream + "/slow?ms=150&id=" + id, timeout=5.0)
    return "tls=" + id + ":" + str(r.status) + ":" + r.body
}

fn main() {
    let a = args()
    upstream = a[2]
    tls_upstream = a[3]
    serve(port=int(a[0]), data=a[1])
}
'''

NONFETCH_PROG = r'''
fn main() {
    print(1 + 2)
}
'''


def is_macho(path):
    with open(path, "rb") as f:
        return f.read(4) in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf")


def find_dx():
    here = os.path.dirname(os.path.abspath(__file__))
    for rel in (("..", "..", "..", "bin", "dx"), ("..", "..", "..", "..", "bin", "dx")):
        p = os.path.normpath(os.path.join(here, *rel))
        if os.path.exists(p):
            return p
    return None


def build_pair(zepto, src_path, out_nat, out_ref, workdir):
    """Build native binary (out_nat) and Go reference binary (out_ref)."""
    if sys.platform != "darwin":
        webdiff.build([zepto, "build", "--native", src_path], out_nat)
        webdiff.build([zepto, "build", src_path], out_ref)
        return
    # On macOS: build native directly if zepto is Mach-O, else via bin/dx with ZEPTO_TARGET=darwin/arm64.
    # Go reference is always built in the container with GOOS=darwin GOARCH=arm64.
    dx = find_dx()
    if is_macho(zepto):
        webdiff.build([zepto, "build", "--native", src_path], out_nat)
        linux_zepto = os.path.join(os.path.dirname(zepto), "zepto")
    else:
        linux_zepto = zepto
        assert dx, "bin/dx not found"
        cmd = "cd %s && ZEPTO_TARGET=darwin/arm64 %s build --native %s -o %s" % (
            shlex.quote(workdir), shlex.quote(linux_zepto), shlex.quote(src_path), shlex.quote(out_nat))
        p = subprocess.run([dx, "sh", "-c", cmd], capture_output=True, text=True)
        if p.returncode != 0:
            sys.exit("WEBFETCH FAILED: %s\n%s%s" % (cmd, p.stdout, p.stderr))
    if dx and os.path.exists(linux_zepto):
        cmd = "cd %s && GOOS=darwin GOARCH=arm64 %s build %s -o %s" % (
            shlex.quote(workdir), shlex.quote(linux_zepto), shlex.quote(src_path), shlex.quote(out_ref))
        p = subprocess.run([dx, "sh", "-c", cmd], capture_output=True, text=True)
        if p.returncode != 0:
            sys.exit("WEBFETCH FAILED: %s\n%s%s" % (cmd, p.stdout, p.stderr))


class QuietThreadingHTTPServer(http.server.ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

    def __init__(self, addr, handler, stop_event, ssl_ctx=None):
        self.stop_event = stop_event
        self.ssl_ctx = ssl_ctx
        super().__init__(addr, handler)

    def process_request_thread(self, request, client_address):
        if self.ssl_ctx is not None:
            try:
                request = self.ssl_ctx.wrap_socket(request, server_side=True)
            except OSError:
                self.shutdown_request(request)
                return
        super().process_request_thread(request, client_address)

    def handle_error(self, request, client_address):
        pass  # expected during TLS refusal / SIGTERM cancel tests


class UpstreamHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def _read_body(self):
        n = int(self.headers.get("Content-Length", "0"))
        return self.rfile.read(n) if n > 0 else b""

    def _send(self, status, body, ctype="text/plain; charset=utf-8", extra=None, head_only=False):
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        if extra:
            for k, v in extra.items():
                self.send_header(k, v)
        if status != 204:
            self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        if not head_only and status != 204 and body:
            self.wfile.write(body)

    def _dispatch(self, method):
        u = urllib.parse.urlsplit(self.path)
        qs = urllib.parse.parse_qs(u.query)
        head_only = method == "HEAD"
        if u.path == "/early413":
            self.close_connection = True
            self._send(413, b"too large", extra={"X-Resp": "early413"}, head_only=head_only)
            return
        body = self._read_body()

        if u.path == "/echo":
            xr = self.headers.get("X-Req", "-")
            payload = ("%s %s q=%s xr=%s body=%s" % (
                method, u.path, u.query, xr, body.decode("utf-8", "replace"))).encode("utf-8")
            self._send(200, payload, extra={"X-Resp": "ok-" + method.lower()}, head_only=head_only)
        elif u.path == "/gzip":
            raw = b"compressed hello from zepto test!" * 4
            gz = gzip.compress(raw)
            self._send(200, gz, extra={"Content-Encoding": "gzip", "X-Resp": "gz"}, head_only=head_only)
        elif u.path == "/chunked":
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Transfer-Encoding", "chunked")
            self.send_header("X-Resp", "chk")
            self.send_header("Connection", "close")
            self.end_headers()
            if not head_only:
                for chunk in (b"part1-", b"part2-", b"part3"):
                    self.wfile.write(("%x\r\n" % len(chunk)).encode() + chunk + b"\r\n")
                self.wfile.write(b"0\r\n\r\n")
        elif u.path == "/redir":
            self.send_response(302)
            self.send_header("Location", "/echo?from=redir")
            self.send_header("Content-Length", "0")
            self.send_header("Connection", "close")
            self.end_headers()
        elif u.path.startswith("/status/"):
            code = int(u.path.split("/")[-1])
            self._send(code, b"" if code == 204 else ("code=%d" % code).encode(), head_only=head_only)
        elif u.path == "/slow":
            ms = int(qs.get("ms", ["100"])[0])
            cid = qs.get("id", ["0"])[0]
            self.server.stop_event.wait(ms / 1000.0)
            self._send(200, ("slow-" + cid).encode(), head_only=head_only)
        elif u.path == "/hang":
            self.server.stop_event.wait(30.0)
            try:
                self._send(200, b"unhung", head_only=head_only)
            except OSError:
                pass
        else:
            self._send(404, b"not found", head_only=head_only)

    def do_GET(self): self._dispatch("GET")
    def do_POST(self): self._dispatch("POST")
    def do_PUT(self): self._dispatch("PUT")
    def do_HEAD(self): self._dispatch("HEAD")


def start_http(stop_event, ssl_ctx=None):
    srv = QuietThreadingHTTPServer(("127.0.0.1", 0), UpstreamHandler, stop_event, ssl_ctx=ssl_ctx)
    th = threading.Thread(target=srv.serve_forever, daemon=True)
    th.start()
    return srv, srv.server_address[1]


def make_certs(d):
    """Create a local CA, a localhost server cert signed by that CA, and a separate self-signed cert."""
    def ossl(*a):
        subprocess.run(["openssl", *a], cwd=d, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    open(d + "/ca.ext", "w").write("basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign,cRLSign\n")
    open(d + "/srv.ext", "w").write(
        "basicConstraints=CA:FALSE\nkeyUsage=digitalSignature\nextendedKeyUsage=serverAuth\n"
        "subjectAltName=DNS:localhost,IP:127.0.0.1\n"
    )
    # Local CA (ECDSA P-256)
    ossl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", "ca.key")
    ossl("req", "-new", "-x509", "-key", "ca.key", "-out", "ca.pem", "-days", "30",
         "-subj", "/CN=Zepto Local Test CA", "-addext", "basicConstraints=critical,CA:TRUE",
         "-addext", "keyUsage=critical,keyCertSign,cRLSign")
    # Valid localhost cert signed by ca.pem
    ossl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", "srv.key")
    ossl("req", "-new", "-key", "srv.key", "-out", "srv.csr", "-subj", "/CN=localhost")
    ossl("x509", "-req", "-in", "srv.csr", "-CA", "ca.pem", "-CAkey", "ca.key", "-CAcreateserial",
         "-out", "srv.pem", "-days", "30", "-extfile", "srv.ext")
    # Self-signed localhost cert (untrusted)
    ossl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", "self.key")
    ossl("req", "-new", "-x509", "-key", "self.key", "-out", "self.pem", "-days", "30",
         "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1")


def req_bytes(method, path):
    return ("%s %s HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n" % (method, path)).encode()


def exchange(port, path, timeout=10.0):
    s = webdiff.connect(port, timeout)
    s.settimeout(timeout)
    try:
        s.sendall(req_bytes("GET", path))
        out = b""
        while True:
            chunk = s.recv(65536)
            if not chunk:
                break
            out += chunk
        return out
    finally:
        s.close()


def check_binary_layout(fetch_bin, nonfetch_bin):
    bad = 0
    if sys.platform == "darwin":
        for path in (fetch_bin, nonfetch_bin):
            p = subprocess.run(["codesign", "-v", path], capture_output=True, text=True)
            if p.returncode != 0:
                print("FAIL codesign -v %s: %s" % (path, p.stderr))
                bad += 1
        fc = subprocess.run(["otool", "-l", fetch_bin], capture_output=True, text=True).stdout
        nc = subprocess.run(["otool", "-l", nonfetch_bin], capture_output=True, text=True).stdout
        for seg in ("__TLSTEXT", "__TLSDATA"):
            if seg not in fc:
                print("FAIL fetch Mach-O missing %s" % seg); bad += 1
            if seg in nc:
                print("FAIL non-fetch Mach-O unexpectedly has %s" % seg); bad += 1
        fi = subprocess.run(["dyld_info", "-imports", fetch_bin], capture_output=True, text=True).stdout
        ni = subprocess.run(["dyld_info", "-imports", nonfetch_bin], capture_output=True, text=True).stdout
        for sym in ("_dlopen", "_dlsym"):
            if sym not in fi:
                print("FAIL fetch Mach-O missing import %s" % sym); bad += 1
            if sym in ni:
                print("FAIL non-fetch Mach-O unexpectedly imports %s" % sym); bad += 1
        if bad == 0:
            print("1. Mach-O layout (fetch=__TLSTEXT/__TLSDATA+_dlopen/_dlsym, non-fetch=clean, codesign OK): OK")
    else:
        fc = subprocess.run(["readelf", "-lW", fetch_bin], capture_output=True, text=True).stdout
        nc = subprocess.run(["readelf", "-lW", nonfetch_bin], capture_output=True, text=True).stdout
        f_loads = sum(1 for l in fc.splitlines() if l.strip().startswith("LOAD "))
        n_loads = sum(1 for l in nc.splitlines() if l.strip().startswith("LOAD "))
        if f_loads != 6 or n_loads != 4:
            print("FAIL ELF LOAD count: fetch=%d (want 6), non-fetch=%d (want 4)" % (f_loads, n_loads))
            bad += 1
        else:
            print("1. ELF layout (fetch=6 PT_LOAD, non-fetch=4 PT_LOAD): OK")
    return bad


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    zepto = os.path.abspath(sys.argv[1])
    t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    stop_event = threading.Event()
    servers = []
    bad = 0
    try:
        cli_src = os.path.join(t, "cli.zepto")
        svc_src = os.path.join(t, "svc.zepto")
        nof_src = os.path.join(t, "nof.zepto")
        open(cli_src, "w").write(CLI_PROG)
        open(svc_src, "w").write(SVC_PROG)
        open(nof_src, "w").write(NONFETCH_PROG)

        cli_nat, cli_ref = os.path.join(t, "cli-nat"), os.path.join(t, "cli-ref")
        svc_nat, svc_ref = os.path.join(t, "svc-nat"), os.path.join(t, "svc-ref")
        nof_nat, nof_ref = os.path.join(t, "nof-nat"), os.path.join(t, "nof-ref")

        build_pair(zepto, cli_src, cli_nat, cli_ref, t)
        build_pair(zepto, svc_src, svc_nat, svc_ref, t)
        build_pair(zepto, nof_src, nof_nat, nof_ref, t)
        has_ref = os.path.exists(cli_ref)

        # 1. Binary layout checks
        bad += check_binary_layout(cli_nat, nof_nat)

        # Start local HTTP upstream + two local HTTPS upstreams (valid CA + self-signed)
        cert_dir = os.path.join(t, "certs")
        os.makedirs(cert_dir)
        make_certs(cert_dir)

        http_srv, http_port = start_http(stop_event)
        servers.append(http_srv)

        ctx_good = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx_good.load_cert_chain(os.path.join(cert_dir, "srv.pem"), os.path.join(cert_dir, "srv.key"))
        tls_srv, tls_port = start_http(stop_event, ssl_ctx=ctx_good)
        servers.append(tls_srv)

        ctx_self = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx_self.load_cert_chain(os.path.join(cert_dir, "self.pem"), os.path.join(cert_dir, "self.key"))
        self_srv, self_port = start_http(stop_event, ssl_ctx=ctx_self)
        servers.append(self_srv)

        closed_port = webdiff.free_port()
        http_base = "http://127.0.0.1:%d" % http_port
        closed_base = "http://127.0.0.1:%d" % closed_port

        # 2. CLI HTTP fetch differential test vs Go 0.2.6
        p_nat = subprocess.run([cli_nat, "http", http_base, closed_base], capture_output=True, text=True, timeout=15)
        if p_nat.returncode != 0:
            print("FAIL cli-nat http rc=%d stderr=%s" % (p_nat.returncode, p_nat.stderr))
            bad += 1
        elif has_ref:
            p_ref = subprocess.run([cli_ref, "http", http_base, closed_base], capture_output=True, text=True, timeout=15)
            if (p_nat.returncode, p_nat.stdout, p_nat.stderr) != (p_ref.returncode, p_ref.stdout, p_ref.stderr):
                print("FAIL cli HTTP diff vs Go:\n--- ref ---\n%s\n--- nat ---\n%s" % (p_ref.stdout, p_nat.stdout))
                bad += 1
            else:
                print("2. CLI HTTP fetch (15 cases: GET/POST/PUT/HEAD/gzip/chunked/redir/404/500/204/timeout/refused/fake_fetch) exact parity vs Go: OK")
        else:
            print("2. CLI HTTP fetch (native only, no ref): OK")

        # 2b. Password redaction + DNS failure
        p_red = subprocess.run([cli_nat, "redact", "127.0.0.1:%d" % closed_port], capture_output=True, text=True, timeout=10)
        if p_red.returncode != 0 or not p_red.stdout.startswith("ERR ") or "TOPSECRET" in p_red.stdout:
            print("FAIL password redaction: rc=%d out=%r" % (p_red.returncode, p_red.stdout))
            bad += 1
        else:
            print("2b. Password redaction in error message (%s): OK" % p_red.stdout.strip())

        p_dns = subprocess.run([cli_nat, "dns"], capture_output=True, text=True, timeout=10)
        if p_dns.returncode != 0 or not p_dns.stdout.startswith("ERR "):
            print("FAIL DNS error handling: rc=%d out=%r" % (p_dns.returncode, p_dns.stdout))
            bad += 1
        else:
            print("2c. DNS error handling (%s): OK" % p_dns.stdout.strip())

        # 3. End-to-end local HTTPS via rt_tls_link + tls_arm64.elf
        ca_env = dict(os.environ, SSL_CERT_FILE=os.path.join(cert_dir, "ca.pem"), SSL_CERT_DIR=os.path.join(cert_dir, "empty"))
        sys_env = {k: v for k, v in os.environ.items() if k not in ("SSL_CERT_FILE", "SSL_CERT_DIR")}

        # 3a. Self-signed cert MUST be refused (even with ca.pem)
        p_ss = subprocess.run([cli_nat, "https", "https://localhost:%d/echo" % self_port, "GET", ""],
                              capture_output=True, text=True, env=ca_env, timeout=10)
        if p_ss.returncode != 0 or not p_ss.stdout.startswith("ERR ") or "self-signed" not in p_ss.stdout:
            print("FAIL HTTPS self-signed refusal: rc=%d out=%r err=%r" % (p_ss.returncode, p_ss.stdout, p_ss.stderr))
            bad += 1
        else:
            print("3a. HTTPS self-signed cert refused (%s): OK" % p_ss.stdout.strip())

        # 3b. Private CA cert MUST be refused by system trust store (exercises macOS SecTrust via dlopen/dlsym!)
        p_sys = subprocess.run([cli_nat, "https", "https://localhost:%d/echo" % tls_port, "GET", ""],
                               capture_output=True, text=True, env=sys_env, timeout=10)
        if p_sys.returncode != 0 or not p_sys.stdout.startswith("ERR "):
            print("FAIL HTTPS system-trust refusal: rc=%d out=%r err=%r" % (p_sys.returncode, p_sys.stdout, p_sys.stderr))
            bad += 1
        else:
            print("3b. HTTPS system trust store refused private CA (%s): OK" % p_sys.stdout.strip())

        # 3c. Custom CA (SSL_CERT_FILE=ca.pem) HTTPS GET & POST (exact parity vs Go on Linux;
        # Go's crypto/x509 on Darwin ignores SSL_CERT_FILE and only uses SecTrust).
        for m, b in (("GET", ""), ("POST", "secret-over-tls")):
            url = "https://localhost:%d/echo?tls=1" % tls_port
            want = "OK 200 ct=text/plain; charset=utf-8 xr=ok-%s body=%s /echo q=tls=1 xr=tls body=%s\n" % (
                m.lower(), m, b)
            pn = subprocess.run([cli_nat, "https", url, m, b], capture_output=True, text=True, env=ca_env, timeout=10)
            if pn.returncode != 0 or pn.stdout != want:
                print("FAIL HTTPS %s with custom CA: rc=%d\n  want: %r\n  got:  %r\n  err:  %r" % (
                    m, pn.returncode, want, pn.stdout, pn.stderr))
                bad += 1
            elif has_ref and sys.platform != "darwin":
                pr = subprocess.run([cli_ref, "https", url, m, b], capture_output=True, text=True, env=ca_env, timeout=10)
                if pn.stdout != pr.stdout:
                    print("FAIL HTTPS %s diff vs Go:\n  ref: %r\n  nat: %r" % (m, pr.stdout, pn.stdout))
                    bad += 1
        if bad == 0:
            print("3c. HTTPS GET & POST with SSL_CERT_FILE custom CA: OK")

        # 3d. Early 413 on large (256 KB) HTTP & HTTPS POST uploads (Task E1 regression)
        for label, url, check_go in (
            ("HTTP", http_base + "/early413", has_ref),
            ("HTTPS", "https://localhost:%d/early413" % tls_port, has_ref and sys.platform != "darwin"),
        ):
            want = "OK 413 ct=text/plain; charset=utf-8 xr=early413 body=too large\n"
            pn = subprocess.run([cli_nat, "upload413", url, "262144"],
                                capture_output=True, text=True, env=ca_env, timeout=10)
            if pn.returncode != 0 or pn.stdout != want:
                print("FAIL early-413 %s 256KB upload: rc=%d\n  want: %r\n  got:  %r\n  err:  %r" % (
                    label, pn.returncode, want, pn.stdout, pn.stderr))
                bad += 1
            elif check_go:
                pr = subprocess.run([cli_ref, "upload413", url, "262144"],
                                    capture_output=True, text=True, env=ca_env, timeout=10)
                if pn.stdout != pr.stdout:
                    print("FAIL early-413 %s diff vs Go:\n  ref: %r\n  nat: %r" % (label, pr.stdout, pn.stdout))
                    bad += 1
        if bad == 0:
            print("3d. Early-413 on 256 KB HTTP & HTTPS POST uploads: OK")

        # 4. Concurrent HTTP & HTTPS `fetch` inside routes + SIGTERM cancellation
        svc_work = os.path.join(t, "svc-work")
        os.makedirs(svc_work)
        svc_port = webdiff.free_port()
        out_f = open(os.path.join(svc_work, ".out"), "wb+")
        err_f = open(os.path.join(svc_work, ".err"), "wb+")
        proc = subprocess.Popen(
            [svc_nat, str(svc_port), "data", http_base, "https://localhost:%d" % tls_port],
            cwd=svc_work, stdout=out_f, stderr=err_f, env=ca_env,
        )
        try:
            for _ in range(200):
                if proc.poll() is not None:
                    err_f.seek(0)
                    raise RuntimeError("svc exited early: " + err_f.read().decode("utf-8", "replace"))
                try:
                    webdiff.connect(svc_port, 1).close()
                    break
                except OSError:
                    time.sleep(0.05)

            # 4a. 20 concurrent slow HTTP fetches (350 ms each) + 10 /fast probes while in-flight
            fast_ms = []
            t0 = time.monotonic()
            with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
                slow_futs = [pool.submit(exchange, svc_port, "/proxy/%d" % i) for i in range(20)]
                time.sleep(0.08)  # let slow fetches enter rt_wait
                for _ in range(10):
                    ft0 = time.monotonic()
                    r = exchange(svc_port, "/fast")
                    fast_ms.append((time.monotonic() - ft0) * 1000.0)
                    if b"200 OK" not in r or not r.endswith(b"fast"):
                        print("FAIL /fast during 20 slow fetches: %r" % r)
                        bad += 1
                slow_res = [f.result() for f in slow_futs]
            dt_20 = time.monotonic() - t0
            for i, r in enumerate(slow_res):
                want = ("id=%d:200:slow-%d" % (i, i)).encode()
                if b"200 OK" not in r or not r.endswith(want):
                    print("FAIL /proxy/%d: %r" % (i, r))
                    bad += 1
            med_fast = statistics.median(fast_ms)
            if dt_20 > 2.0 or med_fast > 25.0:
                print("FAIL concurrency timing: 20x350ms took %.3fs (want <2.0s), /fast median=%.2fms" % (dt_20, med_fast))
                bad += 1
            else:
                print("4a. 20 concurrent slow HTTP fetches in routes: total=%.3fs, /fast median=%.2fms max=%.2fms: OK" % (
                    dt_20, med_fast, max(fast_ms)))

            # 4b. 10 concurrent HTTPS fetches (150 ms each) inside routes
            t0 = time.monotonic()
            with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
                tls_futs = [pool.submit(exchange, svc_port, "/https_proxy/%d" % i) for i in range(10)]
                tls_res = [f.result() for f in tls_futs]
            dt_tls = time.monotonic() - t0
            for i, r in enumerate(tls_res):
                want = ("tls=%d:200:slow-%d" % (i, i)).encode()
                if b"200 OK" not in r or not r.endswith(want):
                    print("FAIL /https_proxy/%d: %r" % (i, r))
                    bad += 1
            if dt_tls > 2.0:
                print("FAIL concurrent HTTPS timing: 10x150ms took %.3fs" % dt_tls)
                bad += 1
            else:
                print("4b. 10 concurrent HTTPS fetches in routes: total=%.3fs: OK" % dt_tls)

            # 4c. SIGTERM cancels in-flight fetches with "fetch ...: the service stops"
            hang_socks = []
            for _ in range(3):
                s = webdiff.connect(svc_port, 5)
                s.sendall(req_bytes("GET", "/hang"))
                hang_socks.append(s)
            time.sleep(0.15)
            tsig = time.monotonic()
            proc.send_signal(signal.SIGTERM)
            rc = proc.wait(timeout=10)
            dsig = time.monotonic() - tsig
            for s in hang_socks:
                s.close()
            err_f.seek(0)
            stderr = err_f.read().decode("utf-8", "replace")
            cancels = len(re.findall(r"fetch http://127\.0\.0\.1:\d+/hang: the service stops", stderr))
            if rc != 0 or dsig > 3.0 or cancels != 3:
                print("FAIL SIGTERM fetch cancel: rc=%d dt=%.3fs cancels=%d stderr=%r" % (rc, dsig, cancels, stderr))
                bad += 1
            else:
                print("4c. SIGTERM cancelled 3 in-flight fetches cleanly (rc=0, dt=%.3fs, 3x 'the service stops'): OK" % dsig)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            out_f.close()
            err_f.close()
    finally:
        stop_event.set()
        for srv in servers:
            srv.shutdown()
            srv.server_close()
        shutil.rmtree(t, ignore_errors=True)

    print("WEBFETCH OK" if bad == 0 else "WEBFETCH FAILED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
