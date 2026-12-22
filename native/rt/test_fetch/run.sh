#!/bin/sh
# All tests of fetch (fetch.c, dns.c, wait.c): on the Mac, or in the dev container through bin/heavy.
#     sh native/rt/test_fetch/run.sh WORK [SEED]
# WORK is a folder for programs and data, in the working copy so that the container sees it. prog.zepto is built by the frozen
# Zepto 0.2.6, whose fetch was Go's net/http, for both systems, in the container first (it needs Go there):
#     bin/dx env ZEPTO_REF=path/to/zepto-026 sh native/rt/test_fetch/run.sh WORK ref
# answers.*.gz and urls.*.gz have what Go 1.27 made of 6,000 answers and 12,000 addresses at random (gen.py, seed 1).
# ZEPTO_GOCHECK names the frozen gocheck, which was written in Go: its resolver answers the names of dns_test.py too.
# Nothing leaves the computer: see compare.py. The last line is FETCH OK or FETCH FAILED.
mkdir -p "$1"
work=$(cd "$1" && pwd)
ref=$ZEPTO_REF
[ -z "$ref" ] || ref=$(cd "$(dirname "$ref")" && pwd)/$(basename "$ref")
cd "$(dirname "$0")" || exit 1
seed=${2:-1}
if [ "$2" = ref ]; then
    [ -x "$ref" ] || { echo "run.sh: set ZEPTO_REF to the frozen Zepto 0.2.6"; exit 2; }
    set -e
    cp prog.zepto "$work/prog.zepto"
    cd "$work"
    GOOS=darwin GOARCH=arm64 "$ref" build prog.zepto -o prog-mac
    "$ref" build prog.zepto -o prog-linux
    exit
fi
gzip -dc answers.in.gz >"$work/a.txt"; gzip -dc answers.want.gz >"$work/a.go"
gzip -dc urls.in.gz >"$work/u.txt"; gzip -dc urls.want.gz >"$work/u.go"
status=0
part() {
    echo "== $*"
    "$@" || status=1
}
[ "$(uname)" = Darwin ] && prog=prog-mac || prog=prog-linux names=--names
part sh build.sh "$work/ha" asan
part sh build.sh "$work/h"
"$work/ha" answers <"$work/a.txt" >"$work/a.c" || status=1
"$work/ha" urls <"$work/u.txt" >"$work/u.c" || status=1
"$work/ha" fakes | cmp - fakes.expected || status=1 # the lines that `zepto test fakes.zepto` gives through Go
part python3 same.py "$work/a.txt" "$work/a.go" "$work/a.c"
part python3 same.py "$work/u.txt" "$work/u.go" "$work/u.c"
part python3 compare.py "$work/$prog" "$work/ha" --random 600 --seed "$seed" $names 2>/dev/null
part python3 reuse_test.py "$work/ha"
part python3 regress_test.py "$work/ha" "$work/h"
part python3 dns_test.py "$work/ha" ${ZEPTO_GOCHECK:+--go "$ZEPTO_GOCHECK"} # the frozen gocheck, where there is one (Linux)
part python3 public_test.py "$work/ha"
part python3 many.py "$work/ha"
part python3 many.py "$work/h"
[ $status = 0 ] && echo "FETCH OK" || echo "FETCH FAILED"
exit $status
