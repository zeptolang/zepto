#!/bin/bash
# Tests the SHA-256 instructions of x86-64 in native/rt/password.c, on the Mac through Rosetta:
#   native/x86/sha.sh [CASES]                 ends with SHA OK.  CASES: a file with more cases, such as native/rt/test_password/cases.gz unpacked
# Rosetta has no such instructions and says so: what a program does there on its own is the plain code. So the
# instructions run twice with help: as C functions in their place (many rounds), and as the real machine code, each one
# carried out by a handler of SIGILL (few rounds); see sha_emu.h. On a processor that has them they run as they are.
here=$(cd "$(dirname "$0")" && pwd); rt=$here/../rt
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
bad=0
cc() { clang -target x86_64-apple-macos11 -std=gnu11 -O2 -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I"$rt" "$@"; }
h=$rt/test_password/harness.c emu=$here/sha_emu.h
ring=$(ls -d "${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/ring-0.17.14 2>/dev/null | head -1) # what native/tls is built from
test_c() {
    [ -n "$ring" ] || { cc -include "$emu" "$here/sha_test.c" -o "$t/test"; return; }
    mkdir "$t/ring_core_generated" && : > "$t/ring_core_generated/prefix_symbols_asm.h" # its names stay as they are
    # Its loop counts before its last SHA instructions and jumps after them; Rosetta loses the flags there, so look again.
    awk '/^\tjnz\tL\$oop_shaext$/ {print "\ttestq\t%rdx,%rdx"} 1' "$ring/pregenerated/sha256-x86_64-macosx.S" > "$t/ring.S"
    clang -target x86_64-apple-macos11 -I"$ring/include" -I"$t" -c "$t/ring.S" -o "$t/ring.o" &&
        cc '-DRING="sha256_block_data_order_hw"' -include "$emu" "$here/sha_test.c" "$t/ring.o" -o "$t/test"
}
pids=
cc "$h" -o "$t/asked" & pids="$pids $!"
cc -DZEPTO_PLAIN_SHA "$h" -o "$t/plain" & pids="$pids $!"
cc -DSHA_MODEL -include "$emu" "$h" -o "$t/model" & pids="$pids $!"
cc -include "$emu" "$h" -o "$t/trap" & pids="$pids $!"
test_c & pids="$pids $!"
for p in $pids; do wait "$p" || { echo "SHA FAILED: does not build"; exit 1; }; done

# Keys and hashes by Python (OpenSSL), and the published ones. K: PBKDF2 itself; C: check_password.
python3 - "$t" <<'P' || exit 1
import hashlib, random, sys
r = random.Random(1)
known = [("passwd", "salt", 1, "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc"),  # RFC 7914
    ("Password", "NaCl", 80000, "4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56"),
    ("password", "salt", 1, "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"),
    ("password", "salt", 2, "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"),
    ("password", "salt", 4096, "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"),
    ("passwordPASSWORDpassword", "saltSALTsaltSALTsaltSALTsaltSALTsalt", 4096, "348c89dbcbd32b2f32d814b8116e84cf2b17347ebc1800181c4e2a1fb8dd53e1")]
key = lambda p, s, n: hashlib.pbkdf2_hmac("sha256", p, s, n)
def k(n):
    p, s = r.randbytes(r.choice([r.randrange(30), 55 + r.randrange(15), r.randrange(300)])), r.randbytes(r.randrange(150))
    return "K %s %s %d %s\n" % (p.hex(), s.hex(), n, key(p, s, n).hex())
few = ["K %s %s %d %s\n" % (p.encode().hex(), s.encode().hex(), n, h) for p, s, n, h in known]
open(sys.argv[1] + "/few", "w").writelines(few[:1] + few[2:4] + [k(1 + i % 12) for i in range(150)])
many = few + [k(1 + r.randrange(400)) for _ in range(2000)]
for i in range(9):
    p, s, n = r.randbytes(r.randrange(80)), r.randbytes(16), [600000, 100000, 100001][i % 3]
    h = "pbkdf2-sha256$%d$%s$" % (n, s.hex())
    many.append("C %s %s 1\n" % (p.hex(), (h + key(p, s, n).hex()).encode().hex()))
    many.append("C %s %s 0\n" % ((p + b"x").hex(), (h + key(p, s, n).hex()).encode().hex()))
open(sys.argv[1] + "/many", "w").writelines(many)
P

echo "== which processors get the instructions"
"$t/test" decide 2>/dev/null || bad=1
echo "== the software instructions under code that real processors run every day (ring)"
if [ -n "$ring" ]; then "$t/test" ring || bad=1; else echo "NOT CHECKED: no source of ring 0.17.14 in ~/.cargo"; fi
run() { "$t/$2" check < "$3" > "$t/$2.$1" 2>&1 || echo "FAILED" >> "$t/$2.$1"; }
for v in asked plain model; do run a $v "$t/many" & [ -z "$1" ] || run b $v "$1" & done
run a trap "$t/few" &
{ "$t/test" image "$rt/rt_amd64.elf" || echo FAILED; } > "$t/image" 2>&1 &
{
    if [ ! -x "${LLVM:-/opt/homebrew/opt/llvm@22/bin}/clang" ]; then echo "NOT CHECKED whether it is made from these sources: no LLVM of build.sh"
    elif sh "$here/build.sh" "$t/new.elf" > /dev/null && cmp "$t/new.elf" "$rt/rt_amd64.elf"; then echo "made from these sources: built again, the same bytes"
    else echo "FAILED: not made from these sources, run native/x86/build.sh"; fi
} > "$t/made" 2>&1 &
wait
for v in "asked:as cpuid says" "plain:the plain code" "model:the instructions as C functions" "trap:the machine code of the instructions"; do
    echo "== password.c, ${v#*:}"; cat "$t/${v%%:*}".*
done
echo "== native/rt/rt_amd64.elf"; cat "$t/image" "$t/made"
grep -q FAILED "$t"/*.[ab] "$t/image" "$t/made" && bad=1
[ $bad = 0 ] && echo "SHA OK" || echo "SHA FAILED"
exit $bad
