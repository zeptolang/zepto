#!/bin/sh
# Tests native/rt/password.c against runtime/web.go, both ways: hashes of each side are checked by the other.
#   native/rt/test_password/run.sh        on the Mac: clang and the sanitizers here, Go in the container through DX
#                                         (default ../../../../bin/dx); in the container: DX= native/rt/test_password/run.sh
# PW_N (default 8000) is the number of keys with few rounds, PW_SEED (default 1) picks the cases. The last line is
# PASSWORD OK or PASSWORD FAILED.
cd "$(dirname "$0")" || exit 1
dx=${DX-$(cd ../../../../bin && pwd)/dx}
box() { if [ -n "$dx" ]; then "$dx" "$@"; else "$@"; fi; }
n=${PW_N:-8000} seed=${PW_SEED:-1} status=0
b=../../../build/test_password
mkdir -p "$b/gen" && b=$(cd "$b" && pwd) || exit 1
failed() {
    echo "FAILED: $*"
    status=1
}
CC=${CC:-cc}
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I.."
$CC $F -O2 harness.c -o "$b/fast" && $CC $F -O2 -DZEPTO_PLAIN_SHA harness.c -o "$b/plain" &&
    $CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all harness.c -o "$b/san" || { echo "PASSWORD FAILED"; exit 1; }

if [ -z "$SKIP_GO" ]; then # SKIP_GO=1: the cases of the last run again (breaks.sh)
    grep -v '^//go:build' gen.go >"$b/gen/gen.go"
    { printf 'package main\n\nimport (\n\t"crypto/pbkdf2"\n\t"crypto/rand"\n\t"crypto/sha256"\n\t"crypto/subtle"\n\thexenc "encoding/hex"\n\t"fmt"\n\t"strconv"\n\t"strings"\n)\n\n'
      awk '/^const passwordRounds/ {on = 1} /^func sha256_/ {on = 0} on' ../../../runtime/web.go; } >"$b/gen/reference.go"
    (cd "$b/gen" && box go build -o ../pwgen gen.go reference.go) && box "$b/pwgen" cases "$n" "$seed" >"$b/cases" || failed "no cases"
fi
for v in ${PW_VARIANTS:-fast plain san}; do
    printf '%s: ' "$v"
    "$b/$v" check <"$b/cases" || failed "$v"
done
if [ -z "$SKIP_GO" ]; then
    for v in fast plain; do
        "$b/$v" make 60 "$seed" >"$b/made-$v"
        box "$b/pwgen" verify <"$b/made-$v" || failed "hashes of $v"
    done
    "$b/fast" bench
    "$b/plain" bench
    box "$b/pwgen" bench
fi
[ $status -eq 0 ] && echo "PASSWORD OK" || echo "PASSWORD FAILED"
exit $status
