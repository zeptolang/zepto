#!/usr/bin/env python3
"""A program says the same on ARM64 and on x86-64, whichever way it was built.

  both.py run ZEPTO OUT.gz [GROUP...]   on Linux: builds and runs everything with this zepto and writes what came out
  both.py compare A.gz B.gz ...         every result must be in all of these files, and the same; ends with SAME OK

Groups: files (the programs of this repository, with their inputs, each built with and without --release), random (2,000
programs of tests/native/rand.py), ir (300 modules of compiler/x86/tests/irrand.py for the generator alone), tls (a server of
Python with every kind of key and cipher), c (fma and rounding of the runtime in C). files and c need clang, files lld too.
Continuous integration runs it on real processors of both kinds and compares. Here a Mac and an emulator have to do:
EMULATED=1 repeats a build or a program once that ends with signal 11 and no output, as the emulator does with 5 of 1,000.
PART=1: compare takes files without all groups, and of one system.
JOBS: programs at a time (default: one per processor). SLOW: seconds that a program may take (default 60)."""
import base64, glob, gzip, hashlib, importlib.util, json, os, re, shutil, ssl, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))
SLOW = float(os.environ.get("SLOW", "60"))
MOST = 4_000_000  # bytes of output; a program that prints more is stopped, and this much is compared
JOBS = int(os.environ.get("JOBS", os.cpu_count()))
TLS = [("tls13-ecdsa", "ec", None), ("tls13-rsa", "rsa", None)] + [
    (f"tls12-{key}-{c}", key, f"ECDHE-{'ECDSA' if key == 'ec' else 'RSA'}-{c}")
    for key in ("ec", "rsa") for c in ("AES128-GCM-SHA256", "AES256-GCM-SHA384", "CHACHA20-POLY1305")]
again = []


def result(command, source, stdin="/dev/null", cwd=None, **env):
    """What a program did: [hash of its source, exit status, stdout, stderr]"""
    for attempt in range(2):
        with open(stdin, "rb") as f:
            p = subprocess.Popen(command, stdin=f, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, env={"PATH": "/usr/bin:/bin", **env})
        slow, err = [], []
        late = threading.Timer(SLOW, lambda: (slow.append(1), p.kill()))
        late.start()
        reader = threading.Thread(target=lambda: err.append(p.stderr.read(MOST)))
        reader.start()
        out = p.stdout.read(MOST)
        reader.join(None if len(out) < MOST else 0.2)
        endless = len(out) == MOST or bool(err) and len(err[0]) == MOST  # some random programs print for ever
        if endless:
            p.kill()
        status = p.wait()
        reader.join()
        late.cancel()
        p.stdout.close()
        p.stderr.close()
        if endless:
            status, err = "endless", [b""]
        elif slow:
            return [source, "too slow", "", ""]
        if not (os.environ.get("EMULATED") and status == -11 and not out and not err[0]):
            break
        again.append(command[0])
    return [source, status, short(out), short(re.sub(rb"(?m)^gc: .*\n", b"", err[0]))]


def short(text):
    """As it is, or the hash and the end of a long one."""
    if len(text) > 20000:
        text = hashlib.sha256(text).hexdigest().encode() + b" of " + str(len(text)).encode() + b" bytes, the last:\n" + text[-300:]
    return base64.b85encode(text).decode()


def build(*command):
    p = subprocess.run(command, cwd=root, capture_output=True, text=True, errors="replace")
    if os.environ.get("EMULATED") and (p.returncode in (-11, 139) or "Segmentation fault" in p.stderr):
        again.append(command[0])
        p = subprocess.run(command, cwd=root, capture_output=True, text=True, errors="replace")
    return p


def hashed(path):
    return hashlib.sha256(open(os.path.join(root, path), "rb").read()).hexdigest()[:16]


def program(zepto, work, name, path, inputs, releases):
    out = []
    said = re.match(r"#.*ZEPTO_MEMORY=(\w+)", open(os.path.join(root, path)).readline())  # a program that fills its memory says how much it gets
    limit = {"ZEPTO_MEMORY": said[1]} if said else {}
    for how in ([], ["--release"])[:1 + releases]:
        exe = f"{work}/{hashlib.sha256((name + str(how)).encode()).hexdigest()[:16]}"
        b = build(zepto, "build", *how, path, "-o", exe)
        key = f"{name}{' --release' if how else ''}"
        if b.returncode:
            out.append((key, [hashed(path), f"build: {b.returncode}", "", base64.b85encode(b.stderr.encode()).decode()]))
            continue
        for i in inputs:
            os.mkdir(exe + ".cwd")
            out.append((f"{key} < {os.path.basename(i)}", result([exe], hashed(path), i, exe + ".cwd", **limit)))
            shutil.rmtree(exe + ".cwd")
        os.remove(exe)
    return out


def files(zepto, work, pool, target):
    jobs = []
    for d in ("tests/native", "tests", "tests/both", "examples", "native/release_test", "compiler/native/tests/_cases", "compiler/x86/tests"):
        for f in sorted(glob.glob(f"{root}/{d}/*.zepto")):
            if os.path.basename(f) in ("test_events.zepto", "test_web.zepto", "tls.zepto"):  # they wait for somebody, or never compiled
                continue
            stem = glob.escape(f[:-6])
            jobs.append((os.path.relpath(f, root), sorted(glob.glob(stem + ".in") + glob.glob(stem + "-*.in")) or ["/dev/null"]))
    subprocess.run([zepto, "build", "--release", "tests/example.zepto", "-o", work + "/first"], cwd=root, check=True)  # the runtime, once
    return sum(pool.map(lambda j: program(zepto, work, j[0], j[0], j[1], True), jobs), [])


def random(zepto, work, pool, target):
    d = work + "/random"
    subprocess.run([sys.executable, root + "/compiler/x86/tests/random_programs.py", d, "2000", "1"], check=True)
    return sum(pool.map(lambda f: program(zepto, work, "random/" + os.path.basename(f), f, ["/dev/null"], False), sorted(glob.glob(d + "/*.zepto"))), [])


def ir(zepto, work, pool, target):
    spec = importlib.util.spec_from_file_location("irrand", root + "/compiler/x86/tests/irrand.py")
    irrand = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(irrand)
    lib = os.path.dirname(os.path.dirname(os.path.realpath(zepto))) + "/lib/zepto"

    def one(k):
        exe = f"{work}/ir{k}"
        text = irrand.module(k, target)
        open(exe + ".ir", "w").write(text)
        source = hashlib.sha256(text.replace(target, "").encode()).hexdigest()[:16]
        b = build(lib + "/zc", "link", exe + ".ir", "-o", exe, "--rt", f"{lib}/rt_{target.split('/')[1]}.elf")
        r = [source, f"link: {b.returncode} {b.stderr[-300:]}", "", ""] if b.returncode else result([exe], source)
        return f"ir/{k}", r
    return list(pool.map(one, range(300)))


class Answer(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    body = b"".join(hashlib.sha256(b"%d" % i).hexdigest().encode() for i in range(50000))  # 3.2 MB

    def do_GET(self):
        self.reply(self.body)

    def do_POST(self):
        self.reply(hashlib.sha256(self.rfile.read(int(self.headers["Content-Length"]))).hexdigest().encode())

    def reply(self, body):
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


def tls(zepto, work, pool, target):
    def openssl(*a):
        subprocess.run(["openssl", *a], cwd=work, check=True, capture_output=True)
    open(work + "/leaf.ext", "w").write("subjectAltName=DNS:localhost\nbasicConstraints=CA:FALSE\n")
    kinds = {"ec": ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256"], "rsa": ["-newkey", "rsa:2048"]}
    for k, new in kinds.items():
        openssl("req", "-x509", *new, "-nodes", "-keyout", k + "-ca.key", "-out", k + "-ca.pem", "-subj", f"/CN=test {k}", "-days", "2")
        openssl("req", *new, "-nodes", "-keyout", k + ".key", "-out", k + ".csr", "-subj", "/CN=localhost")
        openssl("x509", "-req", "-in", k + ".csr", "-CA", k + "-ca.pem", "-CAkey", k + "-ca.key", "-set_serial", "7", "-days", "2", "-extfile", "leaf.ext", "-out", k + ".pem")
    open(work + "/roots.pem", "w").write("".join(open(f"{work}/{k}-ca.pem").read() for k in kinds))
    source = "tests/both/tls.zepto"
    subprocess.run([zepto, "build", source, "-o", work + "/tls"], cwd=root, check=True)
    out = []
    for name, key, cipher in TLS:
        c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        c.load_cert_chain(f"{work}/{key}.pem", f"{work}/{key}.key")
        c.minimum_version = c.maximum_version = ssl.TLSVersion.TLSv1_2 if cipher else ssl.TLSVersion.TLSv1_3
        if cipher:
            c.set_ciphers(cipher)
        server = ThreadingHTTPServer(("127.0.0.1", 0), Answer)
        server.daemon_threads = True
        server.socket = c.wrap_socket(server.socket, server_side=True, do_handshake_on_connect=False)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        open(work + "/urls", "w").write(f"https://localhost:{server.server_port}/\n")
        r = result([work + "/tls"], hashed(f"{root}/{source}"), work + "/urls", SSL_CERT_FILE=work + "/roots.pem")
        server.shutdown()
        server.server_close()
        if not base64.b85decode(r[2]).startswith(b"200 3200000 "):
            r[1] = f"FAILED ({r[1]})"
        out.append((f"tls/{name}", r))
    return out


def c(zepto, work, pool, target):
    """native/rt/x86.c does in C, or with the instruction where cpuid says that there is one, what ARM64 has as instructions."""
    clang = os.environ.get("CLANG", "clang").split()
    flags = ["-O2", "-ffp-contract=off", "-fno-builtin", "-fno-math-errno"]
    parts = [root + "/native/x86/fma_test.c"]
    if target.endswith("amd64"):
        subprocess.run([*clang, *flags, "-std=c11", "-ffreestanding", "-fPIC", "-fno-stack-protector", "-DZEPTO_RT_VISIBLE", "-c", root + "/native/rt/x86.c", "-o", work + "/x86.o"], check=True)
        parts.append(work + "/x86.o")
    subprocess.run([*clang, *flags, *parts, "-o", work + "/fma"], check=True)
    return [(f"c/fma and rounding, seed {seed}", result([work + "/fma", "5000000", str(seed)], hashed(parts[0]))) for seed in (1, 2, 3)]


GROUPS = {f.__name__: f for f in (files, random, ir, tls, c)}
LEAST = {"files": 200, "random": 70, "ir": 300, "tls": len(TLS), "c": 3}  # fewer results mean that something was not run


def run(zepto, out, groups):
    zepto = os.path.abspath(zepto)
    target = open(os.path.dirname(os.path.dirname(os.path.realpath(zepto))) + "/lib/zepto/TARGET").read().strip()
    results = {}
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(JOBS) as pool:
        for g in groups or GROUPS:
            got = GROUPS[g](zepto, work, pool, target)
            results.update(got)
            print(f"{target}: {g}: {len(got)} results", flush=True)
    if again:
        print(f"{len(again)} programs were run twice, because the emulator fell over")
    with gzip.GzipFile(out, "wb", mtime=0) as f:
        f.write(json.dumps({"target": target, "results": results}, sort_keys=True).encode())


def compare(paths):
    all_ = [json.load(gzip.open(p)) for p in paths]
    names = sorted(set().union(*(a["results"] for a in all_)))
    bad = 0
    count = dict.fromkeys(LEAST, 0)  # programs that ran

    def wrong(name, text):
        nonlocal bad
        bad += 1
        if bad <= 20:
            print(f"DIFFERS {name}: {text}")
    for n in names:
        if any(n not in a["results"] for a in all_):
            wrong(n, "only on " + ", ".join(a["target"] for a in all_ if n in a["results"]))
            continue
        # a build with --release must also do what the other one does
        rows = [(a["target"], a["results"][n]) for a in all_]
        plain = n.replace(" --release", "", 1)
        if plain != n and plain in all_[0]["results"]:
            rows.append((all_[0]["target"] + " without --release", all_[0]["results"][plain]))
        t, r = rows[0]
        group = n.split("/")[0] if n.split("/")[0] in LEAST else "files"
        done = r[1] == "endless" or isinstance(r[1], int) and r[1] >= 0
        count[group] += done
        # A fault even if it is one on both: a signal, not built, too slow, a wrong answer over https. Random programs may be
        # refused or run too long, files may end with an error, which is what some are for; nothing else may.
        if not (done if group == "files" else done or r[1] in ("build: 1", "too slow") if group == "random" else r[1] == 0):
            wrong(n, f"{t}: exit status {r[1]} {base64.b85decode(r[3])[-300:].decode(errors='replace')}")
            continue
        for u, s in rows[1:]:
            if r != s:
                k = [k for k in range(4) if r[k] != s[k]][0]
                show = (lambda x: x) if k < 2 else (lambda x: base64.b85decode(x)[-300:])
                wrong(n, f"{('source (another version of Python or of the file)', 'exit status', 'stdout', 'stderr')[k]}\n    {t}: {show(r[k])}\n    {u}: {show(s[k])}")
                break
    print(" and ".join(a["target"] for a in all_) + ": " + ", ".join(f"{k} {v}" for k, v in count.items()))
    few = [k for k in LEAST if count[k] < LEAST[k] and not (os.environ.get("PART") and count[k] == 0)]
    if few:
        print("too few results: " + ", ".join(few))
    same = len({a["target"] for a in all_}) < 2 and not os.environ.get("PART")
    if same:
        print("these are results of one system, not of two")
    ok = not bad and not few and not same and any(count.values())
    print(f"SAME OK: {len(names)} results" if ok else f"SAME FAILED: {bad} of {len(names)} differ")
    sys.exit(not ok)


if sys.argv[1:2] == ["run"] and len(sys.argv) > 3 and all(g in GROUPS for g in sys.argv[4:]):
    run(sys.argv[2], sys.argv[3], sys.argv[4:])
elif sys.argv[1:2] == ["compare"] and len(sys.argv) > 2:
    compare(sys.argv[2:])
else:
    sys.exit(__doc__)
