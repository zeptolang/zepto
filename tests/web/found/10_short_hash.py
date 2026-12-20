"""check_password believes a hash whose key part is cut short: "pbkdf2-sha256$120000$<salt>$<1 byte>"
matches about one password in 256, and a hash cut by a few characters still matches. It also takes
the number of rounds from the hash (1 is fine for it). A program that stores hashes from elsewhere
(an import, a column that was cut) gets weak checks without a sign. Expected: a hash that
hash_password could not have made is refused."""
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
route GET "/hash" (p: str) -> str { return hash_password(p) }
route POST "/check" (p: str = body, hash: str = body) -> bool { return check_password(p, hash) }
'''))
c, s = Checks("10"), start(prog)
h = s.get("/hash?p=secret").text
kind, rounds, salt, key = h.split("$")
c(s.post("/check", json={"p": "secret", "hash": h}).text == "true", "the real hash matches")
for what, bad in [("cut by 2 characters", h[:-2]), ("cut to 1 byte", f"{kind}${rounds}${salt}${key[:2]}"),
                  ("1 round", None), ("no salt", None)]:
    if what == "1 round":
        import hashlib
        bad = f"{kind}$1${salt}${hashlib.pbkdf2_hmac('sha256', b'secret', bytes.fromhex(salt), 1).hex()}"
    if what == "no salt":
        import hashlib
        bad = f"{kind}$120000$${hashlib.pbkdf2_hmac('sha256', b'secret', b'', 120000).hex()}"
    ok = s.post("/check", json={"p": "secret", "hash": bad}).text
    c(ok == "false", f"a hash {what} is refused", ok)
s.close()
verdict(c)
