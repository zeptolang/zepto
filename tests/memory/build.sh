#!/bin/sh
# Builds what bench.py runs. In the container for the runtime and Go:
#   build.sh rt SRC OUT.elf [nosync]     the runtime of SRC (native/rt of some commit); nosync: fsync does nothing, to measure the memory and not the disk
#   build.sh go OUT GOOS                 the service in Go
set -e
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
case $1 in
rt)
    cp "$2"/*.c "$2"/*.h "$2"/build.sh "$t"
    if [ "$4" = nosync ]; then
        sed -i 's/^i64 sys_fsync(i64 fd) {$/i64 sys_fsync(i64 fd) {\n    if (fd >= 0) return 0;/' "$t/journal.c"
        grep -q 'if (fd >= 0) return 0;' "$t/journal.c"
    fi
    sh "$t/build.sh" && cp "$t/rt_arm64.elf" "$3" ;;
go)
    cp "$here/gosvc/main.go" "$t" && printf 'module gosvc\ngo 1.27\n' > "$t/go.mod"
    out=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
    cd "$t" && CGO_ENABLED=0 GOOS=$3 GOARCH=arm64 go build -o "$out" . ;;
*) sed -n 2,5p "$0"; exit 2 ;;
esac
