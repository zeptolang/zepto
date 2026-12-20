#!/bin/sh
# The lock of compiled programs on its own, under the race detector.   usage: tests/lock/run.sh
here=$(cd "$(dirname "$0")" && pwd); d=$(mktemp -d) && trap 'rm -rf "$d"' EXIT
cp "$here/../../runtime/lock.go" "$d/" && cp "$here/lock_test.go.txt" "$d/lock_test.go" && printf 'package main\n\nfunc main() {}\n' > "$d/main.go"
cd "$d" && printf 'module lock\n\ngo 1.27\n' > go.mod && CGO_ENABLED=1 go test -race -v -timeout 60s .
