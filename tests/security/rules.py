"""What a service refuses by itself: `python3 tests/security/rules.py zepto [--binary] [--only=NAME,...]`.

Values in requests that have no honest use and that most programs would not think of. With --binary the first argument is
a service (rules.zepto) that has been built already.
"""
import os, socket, sys
from costs import ask, build, guard, request
from webtest import Server


def answer(s, method, path, body=b"", headers=()):
    out = ask(s.port, request(method, path, headers, body), 20)[1]
    head, _, text = out.partition(b"\r\n\r\n")
    return head[9:12].decode("latin1"), text


def path_values(s):
    """a path parameter is no way out of a folder; other slashes stay possible"""
    bad = []
    for path, want in {
        "a.txt": "5:a.txt", "AC%2FDC": "5:AC/DC", "a%2F.%2Fb": "5:a/./b", "a%2F": "2:a/", "...": "3:...", "..a%2Fb..": "7:..a/b..", ".": "1:.", "plain": "plain",
        "..": None, "%2e%2e": None, ".%2E": None, "..%2Fetc": None, "a%2F..": None, "a%2F..%2Fb": None, "..%2f..%2fetc%2fpasswd": None,
        "..%5Cetc": None, "a%5Cb": None, "%2Fetc%2Fpasswd": None, "%2F": None, "a%00.txt": None, "%00": None,
        "a/..": None, "../a": None, "a/b": "a|b", "a%2Fb/c": "a/b|c", "a/%2Fc": None,
    }.items():
        status, text = answer(s, "GET", "/file/" + path)
        if (status, text) != (("200", want.encode()) if want is not None else ("404", b'{"error": "not found"}')):
            bad.append(f"{path}: {status} {text[:60]}")
    return bad


def long_numbers(s):
    """a `big` in a request has at most 10,000 digits; a program may still read longer ones itself"""
    bad = []
    for name, path, body, want in [
        ("10,000 digits", "/digits", b'{"n":' + b"9" * 10000 + b"}", ("200", b"10000")),
        ("and a sign", "/digits", b'{"n":-' + b"9" * 10000 + b"}", ("200", b"10001")),
        ("10,001 digits", "/digits", b'{"n":' + b"9" * 10001 + b"}", ("400", b'{"error": "n is too large: whole numbers in requests may have at most 10000 digits"}')),
        ("in a list", "/digits", b'{"n":1,"of":[1,-' + b"9" * 900000 + b"]}", ("400", b'{"error": "of[1] is too large: whole numbers in requests may have at most 10000 digits"}')),
        ("read by the program", "/text", b'{"n":' + b"9" * 10001 + b"}", ("200", b"10001")),
    ]:
        got = answer(s, "POST", path, body, [("Content-Type", "application/json")])
        if got != want:
            bad.append(f"{name}: {got[0]} {got[1][:90]}")
    return bad


def inner_addresses(s):
    """fetch(url, public=true) asks no address of this computer or network, and fetch never the one that gives out keys"""
    bad, here = [], f"http://127.0.0.1:{s.port}/health"
    for url, public, want in [
        (here, "false", "ok"),
        (here, "true", f"refused: fetch {here}: 127.0.0.1 is not a public address, and `public=true` asks only those"),
        (f"http://localhost:{s.port}/health", "true", " is not a public address, and `public=true` asks only those"),
        ("http://169.254.169.254/latest", "false", "refused: fetch http://169.254.169.254/latest: 169.254.169.254 gives out the keys of this machine in a cloud: `fetch` does not ask it"),
    ]:
        status, text = answer(s, "GET", f"/ask?public={public}&url={url}")
        if status != "200" or not text.decode().endswith(want):
            bad.append(f"{url} public={public}: {status} {text[:200]}")
    return bad


CASES = [path_values, long_numbers, inner_addresses]


def main():
    opts = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
    binary = os.path.abspath(sys.argv[1] if opts.get("binary") is not None else build(os.path.abspath(sys.argv[1]), "rules.zepto"))
    failed = 0
    for case in CASES:
        if opts.get("only") and case.__name__ not in opts["only"].split(","):
            continue
        s = guard(Server([binary]).start())
        bad = case(s)
        if s.proc.poll() is not None:
            bad.append(f"the service ended with {s.proc.returncode}")
        s.close()
        failed += bool(bad)
        print(f"{'FAIL' if bad else 'ok  '} {case.__name__}" + "".join("\n     " + b for b in bad), flush=True)
    print(f"rules: {failed} failed" if failed else "RULES OK")
    sys.exit(failed > 0)


if __name__ == "__main__":
    main()
