"""fetch(url, public=true), and the addresses that fetch never asks: python3 public_test.py HARNESS

Nothing leaves this computer: a connection to 9.9.9.9 goes to 127.0.0.1 (test_connect in harness.c).
The last line is PUBLIC OK or PUBLIC FAILED."""
import http.server, os, subprocess, sys, tempfile, threading

ADDRESSES = {
    "never": """169.254.169.254 169.254.170.2 169.254.170.23 100.100.100.200 168.63.129.16 192.0.0.192 fd00:ec2::254 fd00:ec2::23 fd20:ce::254
        fd00:42::42 fe80::a9fe:a9fe fd00:a9fe:a9fe::1 fd00:c1::a9fe:a9fe ::ffff:169.254.169.254 ::ffff:a9fe:a9fe ::169.254.169.254 64:ff9b::169.254.169.254 2002:a9fe:a9fe::1 0:0:0:0:0:ffff:a9fe:a9fe""",
    "inner": """127.0.0.1 127.255.255.255 0.0.0.0 0.1.2.3 10.0.0.1 10.255.255.255 100.64.0.1 100.127.255.255 169.254.1.1 172.16.0.1 172.31.255.255
        192.0.0.1 192.0.2.1 192.88.99.1 192.168.0.1 192.168.255.255 198.18.0.1 198.19.255.255 198.51.100.7 203.0.113.9 224.0.0.1 239.255.255.255 240.0.0.1
        255.255.255.255 :: ::1 ::ffff:127.0.0.1 ::ffff:10.0.0.1 ::127.0.0.1 64:ff9b::10.0.0.1 64:ff9b:1::1 2002:7f00:1::1 2002:c0a8:101::1 2001::1 2001:1ff::1
        2001:db8::1 3fff::1 fc00::1 fd12:3456::1 fe80::1 fe80::a9fe:a9ff fd00:c1::1 febf::1 fec0::1 ff02::1 100::1 4000::1""",
    "public": """1.1.1.1 9.9.9.9 11.0.0.1 100.63.255.255 100.128.0.1 126.0.0.1 128.0.0.1 169.253.1.1 169.255.1.1 172.15.255.255 172.32.0.1 191.255.0.1
        192.0.1.1 192.0.3.1 192.88.98.1 192.167.1.1 192.169.0.1 198.17.0.1 198.20.0.1 198.51.99.1 203.0.112.1 223.255.255.255 ::ffff:9.9.9.9 64:ff9b::9.9.9.9
        2002:909:909::1 2001:200::1 2001:4860:4860::8888 2606:4700::1111 2a00::1 3ffe::1 3fff:1000::1""",
}
REFUSED = "is not a public address, and `public=true` asks only those"
KEYS = "gives out the keys of this machine in a cloud: `fetch` does not ask it"


class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    asked = []

    def do_GET(self):
        self.asked.append(self.path)
        self.send_response(200)
        self.send_header("Content-Length", "2")
        self.end_headers()
        self.wfile.write(b"ok")

    def log_message(self, *a):
        pass


def main():
    bad = []

    def run(*words):
        r = subprocess.run([sys.argv[1], "public", hosts, *words], capture_output=True, text=True, timeout=60)
        if r.returncode:
            bad.append(f"exit {r.returncode}: {r.stderr[-300:]}")
        return r.stdout.splitlines()

    hosts = tempfile.mkdtemp() + "/hosts"
    with open(hosts, "w") as f:
        f.write("9.9.9.9 outside mixed\n10.1.2.3 mixed inside\n127.0.0.1 mixed\n::1 mixed\n169.254.169.254 meta half\n127.0.0.1 half here\n::ffff:127.0.0.1 mapped\n")
    s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=s.serve_forever, daemon=True).start()
    p = s.server_port
    for want, words in ADDRESSES.items():
        words = words.split()
        got = run(*words)
        bad += [f"{g}, not {want}" for w, g in zip(words, got) if g != f"{w} {want}"] + ["lines are missing"] * (len(got) != len(words))
    cases = [
        (f"+http://9.9.9.9:{p}/1", "200"),
        (f"+http://outside:{p}/2", "200"),
        (f"+http://mixed:{p}/3", "200"),  # only the public one of its addresses is asked
        (f"-http://here:{p}/4", "200"),
        (f"+http://here:{p}/no", f"ERR fetch http://here:{p}/no: 127.0.0.1 {REFUSED}"),  # nor over the connection that is still open
        (f"-http://here:{p}/5", "200"),
        (f"+http://127.0.0.1:{p}/no", f"ERR fetch http://127.0.0.1:{p}/no: 127.0.0.1 {REFUSED}"),
        (f"+http://mapped:{p}/no", f"ERR fetch http://mapped:{p}/no: 127.0.0.1 {REFUSED}"),
        (f"+http://inside:{p}/no", f"ERR fetch http://inside:{p}/no: 10.1.2.3 {REFUSED}"),
        (f"+http://[::1]:{p}/no", f"ERR fetch http://[::1]:{p}/no: [::1] {REFUSED}"),
        (f"+http://:{p}/no", f"ERR fetch http://:{p}/no: this computer {REFUSED}"),
        (f"+http://u:secret@inside:{p}/no", f"ERR fetch http://u:xxxxx@inside:{p}/no: 10.1.2.3 {REFUSED}"),
        (f"-http://meta:{p}/no", f"ERR fetch http://meta:{p}/no: 169.254.169.254 {KEYS}"),
        (f"-http://[fd00:ec2::254]:{p}/no", f"ERR fetch http://[fd00:ec2::254]:{p}/no: [fd00:ec2::254] {KEYS}"),
        (f"+http://169.254.169.254:{p}/no", f"ERR fetch http://169.254.169.254:{p}/no: 169.254.169.254 {KEYS}"),
        (f"-http://half:{p}/6", "200"),
    ]
    got = run(*[c[0] for c in cases])
    bad += [f"{g}\n        wanted: {want}" for (w, want), g in zip(cases, got) if g != f"{w} {want}"] + ["lines are missing"] * (len(got) != len(cases))
    if Handler.asked != [f"/{i}" for i in range(1, 7)]:
        bad.append(f"the server was asked for {Handler.asked}")
    for b in bad:
        print("  FAIL:", b)
    print("PUBLIC FAILED" if bad else "PUBLIC OK")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
