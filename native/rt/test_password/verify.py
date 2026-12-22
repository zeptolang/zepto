"""Checks the hashes that `harness make` prints ("M password hash", the password in hexadecimal) with Python's hashlib."""
import hashlib, sys
n = bad = 0
salts = set()
for line in sys.stdin:
    mark, password, made = line.rstrip("\n").split(" ")
    kind, rounds, salt, key = made.split("$")
    want = hashlib.pbkdf2_hmac("sha256", bytes.fromhex(password), bytes.fromhex(salt), int(rounds), 32).hex()
    if (mark, kind, rounds, len(salt), key) != ("M", "pbkdf2-sha256", "600000", 32, want) or salt in salts:
        bad += 1
        print("REFUSED BY PYTHON:", line, end="")
    salts.add(salt)
    n += 1
print(f"{n} hashes of password.c, {bad} refused by Python")
sys.exit(bad > 0 or n == 0)
