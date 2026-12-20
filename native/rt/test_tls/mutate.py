"""mutate.py SERVER [NAME..]: breaks the code on purpose, one place at a time, in a copy, and sees whether the
tests notice. Each line: the break, and the first tests that failed."""
import os, re, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
native = os.path.abspath(here + "/../..")
server = os.path.abspath(sys.argv[1])
CERTS, CONN, TLS, ROOTS = "tls/src/certs.rs", "tls/src/conn.rs", "rt/tls.c", "rt/roots.c"

BREAKS = [  # name, file, text, instead
    ("any name", CERTS, "        cert.verify_is_valid_for_subject_name(name)\n    }", "        let _ = name;\n        Ok(())\n    }"),
    ("any date of a root", CERTS, "    if time.as_secs() > r.not_after {", "    if false {"),
    ("any chain", CERTS, "            cert.verify_for_usage(self.algorithms.all, &self.roots.anchors, others, now, ForServers, None, Some(&each))?;", "            let _ = cert.verify_for_usage(self.algorithms.all, &self.roots.anchors, others, now, ForServers, None, Some(&each));"),
    ("any date of a certificate", CERTS, "others, now, ForServers, None, Some(&each))?;", "others, at_fixed(), ForServers, None, Some(&each))?;"),
    ("any purpose", CERTS, "            none = false;", "            let _ = &mut none;"),
    ("any signature of the handshake", CERTS, "        verify_tls13_signature(message, cert, dss, &self.algorithms)", "        let _ = (message, cert, dss);\n        Ok(HandshakeSignatureValid::assertion())"),
    ("no list of blocked keys", CERTS, "        self.blocked.chunks_exact(32).any(|b| b == h)", "        self.blocked.len() == 1 && h[0] == 0"),
    ("a cut is an end", TLS, "        if (state < 0) return state; // WIRE_CUT: the socket ended without close_notify", "        if (state < 0) return state == WIRE_CUT ? 0 : state;"),
    ("close_notify forgotten", CONN, "Ok(ConnectionState::PeerClosed) => *flags |= ENDED,", "Ok(ConnectionState::PeerClosed) => {}"),
    ("constant random numbers", TLS, "        p += r, n -= (u64)r;", "        memset(p, 7, (u64)r), p[0] = 1;\n        p += r, n -= (u64)r;"),
    ("random numbers half", TLS, "        p += r, n -= (u64)r;", "        if (k == 32) memset(p + 4, 0, 28);\n        p += r, n -= (u64)r;"),
    ("no random numbers, go on", TLS, '        if (r <= 0 || r > k) die("the system gives no random numbers", 34);', "        if (r <= 0 || r > k) r = k;"),
    ("no roots, go on", TLS, "    if (!system && roots_read(add_root, why) < 0) {", "    if (!system && roots_read(add_root, why) < -1) {"),
    ("roots never read again", TLS, "        if (roots_stamp() == config_stamp) return true;", "        return true;"),
    ("failure counts as done", TLS, "        if (state & TLS_FAILED) return failed(w, t);\n        if (r < 0) return r;", "        if (r < 0) return r;"),
    ("heap of a connection kept", TLS, "        tls_free(t, sizeof *t, 16);\n        heap_close(h);\n        w->state = 0;", "        w->state = 0;"),
    ("connection not freed", TLS, "        CALL(free, void, void *)(t->conn);\n", ""),
    ("written before it is sent", TLS, "    i64 r = flush(w, t);\n    if (r <= 0) return r == 0 ? WIRE_WANT_WRITE : r;\n    r = t->taken", "    i64 r = t->taken"),
    ("dot at the end of a name", TLS, "    if (n > 1 && s->p[n - 1] == '.') n--;\n", ""),
    ("no ALPN", "tls/src/lib.rs", '    config.alpn_protocols.push(b"http/1.1".to_vec());\n', ""),
    ("leaf in the list only if it is no CA", CERTS, "self.roots.more.iter().find(|r| r.hash == hash)", "self.roots.more.iter().find(|r| r.hash == hash && r.hash[0] == 0 && r.hash[1] == 0)"),
    ("PEM: one broken block ends it", ROOTS, "            p = q - 1; // the next line may begin another one\n            continue;", "            break;"),
]
BREAKS = [b for b in BREAKS if len(sys.argv) == 2 or b[0] in sys.argv[2:]]

missed = []
t = tempfile.mkdtemp(prefix="zmut")
for name, path, old, new in BREAKS:
    shutil.rmtree(t)
    shutil.copytree(native + "/rt", t + "/rt")
    shutil.copytree(native + "/tls", t + "/tls", ignore=shutil.ignore_patterns("target", "*.elf"))
    text = open(t + "/" + path).read()
    if text.count(old) != 1:
        sys.exit("%s: the text stands %d times in %s" % (name, text.count(old), path))
    text = text.replace(old, new)
    if "at_fixed" in new:
        text += "\nfn at_fixed() -> UnixTime {\n    UnixTime::since_unix_epoch(Duration::from_secs(u64::from(include!(\"now\") as u32)))\n}\n"
        import time
        open(t + "/tls/src/now", "w").write(str(int(time.time()) - 7200))
    open(t + "/" + path, "w").write(text)
    blob = native + "/tls/tls_arm64.elf"
    if path.startswith("tls/"):
        r = subprocess.run(["sh", t + "/tls/build.sh"], capture_output=True, text=True)
        blob = t + "/tls/tls_arm64.elf"
        if r.returncode:
            sys.exit(name + ": " + r.stderr[-2000:] + r.stdout[-500:])
    subprocess.run(["sh", t + "/rt/test_tls/build.sh", t + "/h"], check=True, stderr=subprocess.DEVNULL)
    seen = []
    for script, args in [("compare.py", ["-q"]), ("more.py", ["only=fresh,norandom,blocked,roots,raw,echo,loop", "loop=200"])]:
        try:
            out = subprocess.run([sys.executable, t + "/rt/test_tls/" + script, server, blob, t + "/h", *args], capture_output=True, text=True, timeout=90).stdout
        except subprocess.TimeoutExpired:
            seen.append("a test hangs")
            continue
        seen += re.findall(r"^(\S+) +(?:DIFFERENT|NOT)", out, re.M) + re.findall(r"^(\w+(?: \w+)?) +FAILED ", out, re.M)
        if "OK" not in out.splitlines()[-1] and not seen:
            seen.append("the program crashes")
    print("%-40s %s" % (name, "noticed by " + ", ".join(sorted(set(seen))[:6]) if seen else "NOT NOTICED"), flush=True)
    if not seen:
        missed.append(name)
shutil.rmtree(t)
print("%d breaks, %d not noticed" % (len(BREAKS), len(missed)))
print("MUTATE OK" if not missed else "MUTATE FAILED")
sys.exit(bool(missed))
