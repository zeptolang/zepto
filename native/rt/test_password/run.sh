#!/bin/sh
# Tests native/rt/password.c, on a Mac or on Linux:   native/rt/test_password/run.sh
# cases.gz has hashes and checks as Zepto 0.2.6 made them with Go's crypto/pbkdf2, the keys known from RFC 7914 among them
# (by the generator in this folder of version 0.2.7, `cases 1500 1`);
# the hashes that password.c makes are checked with Python's hashlib. PW_VARIANTS picks among fast, plain and san.
# The last line is PASSWORD OK or PASSWORD FAILED.
cd "$(dirname "$0")" || exit 1
status=0 b=../../../build/test_password
mkdir -p "$b" && b=$(cd "$b" && pwd) || exit 1
failed() {
    echo "FAILED: $*"
    status=1
}
CC=${CC:-cc}
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I.."
$CC $F -O2 harness.c -o "$b/fast" && $CC $F -O2 -DZEPTO_PLAIN_SHA harness.c -o "$b/plain" &&
    $CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all harness.c -o "$b/san" || { echo "PASSWORD FAILED"; exit 1; }
gzip -dc cases.gz >"$b/cases"
for v in ${PW_VARIANTS:-fast plain san}; do
    printf '%s: ' "$v"
    "$b/$v" check <"$b/cases" || failed "$v"
    "$b/$v" caught || failed "$v, out of memory"
done
for v in fast plain; do
    "$b/$v" make 40 1 >"$b/made-$v"
    python3 verify.py <"$b/made-$v" || failed "hashes of $v"
done
"$b/fast" bench
"$b/plain" bench
[ $status -eq 0 ] && echo "PASSWORD OK" || echo "PASSWORD FAILED"
exit $status
