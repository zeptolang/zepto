#!/bin/sh
# All tests of fetch (fetch.c, dns.c, wait.c): on the Mac, or in the dev container through bin/heavy.
#     sh native/rt/test_fetch/run.sh WORK [SEED]
# WORK is a folder for programs and data, in the working copy so that the container sees it. The parts that
# need Go are made in the container first (on the Mac too):
#     bin/dx sh native/rt/test_fetch/run.sh WORK go
# Nothing leaves the computer: see compare.py. The last line is FETCH OK or FETCH FAILED.
mkdir -p "$1"
work=$(cd "$1" && pwd)
cd "$(dirname "$0")" || exit 1
here=$PWD
root=$here/../../..
seed=${2:-1}
if [ "$2" = go ]; then
    set -e
    (cd "$root" && go build -o "$work/zepto" .)
    (cd gocheck && go build -o "$work/gocheck" main.go)
    cp prog.zepto "$work/prog.zepto"
    cd "$work"
    GOOS=darwin GOARCH=arm64 ./zepto build prog.zepto -o prog-mac
    ./zepto build prog.zepto -o prog-linux
    (cd "$here" && python3 gen.py answers "${COUNT:-60000}" "${SEED:-1}" >"$work/a.txt" && python3 gen.py urls 100000 "${SEED:-1}" >"$work/u.txt")
    export GODEBUG=urlstrictcolons=0 # as in programs of the Go build (their go.mod says go 1.24)
    ./gocheck answers <a.txt >a.go
    ./gocheck urls <u.txt >u.go
    exit
fi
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
if [ "$names" ]; then part python3 dns_test.py "$work/ha" --go "$work/gocheck"; else part python3 dns_test.py "$work/ha"; fi
part python3 public_test.py "$work/ha"
part python3 many.py "$work/ha"
part python3 many.py "$work/h"
[ $status = 0 ] && echo "FETCH OK" || echo "FETCH FAILED"
exit $status
