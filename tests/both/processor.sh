#!/bin/sh
# What only a real processor shows: which instructions it has, whether the runtime uses them, and how long a login takes.
#   tests/both/processor.sh ZEPTO        on Linux; needs clang (CLANG=...) and Python 3; ends with PROCESSOR OK
[ -x "${1:-}" ] || { echo "usage: tests/both/processor.sh path/to/zepto" >&2; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
here=$(cd "$(dirname "$0")" && pwd) rt=$(cd "$here/../../native/rt" && pwd) bad=0
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
fail() { echo "FAIL $*"; bad=1; }

echo "== $(uname -srm), $(sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | head -n 1)"
has() { grep -E '^(flags|Features)' /proc/cpuinfo | head -n 1 | grep -qw "$1"; }
case $(uname -m) in
x86_64) sha=sha_ni; for f in ssse3 sse4_1 sha_ni fma avx avx2 avx512f; do has $f && echo "   has $f" || echo "   HAS NO $f"; done ;;
*) sha=sha2; has $sha && echo "   has $sha" || echo "   HAS NO $sha" ;;
esac

echo "== native/rt/password.c: keys and hashes made by Python (OpenSSL)"
python3 - "$t/cases" <<'P' || exit 1
import hashlib, random, sys
r = random.Random(1)
key = lambda p, s, n: hashlib.pbkdf2_hmac("sha256", p, s, n).hex()
out = []
for i in range(5000):  # K: the key itself
    p, s, n = r.randbytes(r.choice([r.randrange(30), 55 + r.randrange(15), r.randrange(300)])), r.randbytes(r.randrange(150)), 1 + r.randrange(400)
    out.append(f"K {p.hex()} {s.hex()} {n} {key(p, s, n)}")
for i in range(12):  # C: check_password, right and wrong
    p, s, n = r.randbytes(r.randrange(80)), r.randbytes(16), [600000, 100000, 100001][i % 3]
    h = f"pbkdf2-sha256${n}${s.hex()}${key(p, s, n)}".encode().hex()
    out += [f"C {p.hex()} {h} 1", f"C {(p + b'x').hex()} {h} 0"]
open(sys.argv[1], "w").write("\n".join(out) + "\n")
P
for v in "asked -DASKED" "plain -DZEPTO_PLAIN_SHA"; do # as cpuid says, and without the instructions
    name=${v% *}
    ${CLANG:-clang} -std=gnu11 -DZEPTO_RT_VISIBLE ${v#* } -I"$rt" -O2 "$rt/test_password/harness.c" -o "$t/$name" || exit 1
    "$t/$name" check < "$t/cases" > "$t/said" 2>&1 || fail "keys, $name"
    echo "   $name: $(tail -n 5 "$t/said")"
done
"$t/asked" bench > "$t/bench" || fail "bench"
cat "$t/bench"
if has $sha; then
    head -n 1 "$t/bench" | grep -q "SHA-256 instructions" || fail "the processor has $sha, but the runtime does not use it"
fi

echo "== the same in a program, by hash_password and check_password"
cat > "$t/login.zepto" <<'P'
fn main() {
    let hash = hash_password("correct horse")
    print(check_password("correct horse", hash), check_password("correct hors", hash))
}
P
"$zepto" build "$t/login.zepto" -o "$t/login" && python3 - "$t/login" <<'P' || fail "a program"
import subprocess, sys, time
start = time.time()
said = subprocess.run(sys.argv[1:], capture_output=True, text=True)
print(f"   {(time.time() - start) / 3 * 1000:.0f} ms for a hash or a check")
sys.exit((said.returncode, said.stdout) != (0, "true false\n") and str(said))
P

echo "== how long a build takes (best of 9)"
python3 - "$zepto" "$here/../.." "$t/out" <<'P' || fail "a build"
import subprocess, sys, time
z, root, out = sys.argv[1:]
for name, *how in [("zepto build", "build"), ("zepto build --release", "build", "--release")]:
    best = 1e9
    for _ in range(9):
        start = time.time()
        subprocess.run([z, *how, "examples/shop.zepto", "-o", out], cwd=root, check=True)
        best = min(best, time.time() - start)
    print(f"   {name} examples/shop.zepto: {best * 1000:.0f} ms")
P
[ $bad = 0 ] && echo "PROCESSOR OK" || { echo "PROCESSOR FAILED"; exit 1; }
