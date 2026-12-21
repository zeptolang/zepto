#!/bin/sh
# Builds what bench.py runs. In the container for the runtime and Go:
#   build.sh rt SRC OUT.elf [nosync]     the runtime of SRC (native/rt of some commit); nosync: fsync does nothing, to measure the memory and not the disk
#   build.sh rt SRC OUT.elf stress       a collection at every STRESS-th allocation (an environment variable), what the tables free is overwritten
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
    if [ "$4" = stress ]; then
        sed -i 's/^void \*rt_alloc(u64 size, int kind) {$/Str *env_(Str *name);\ni64 strToInt(Str *s);\nstatic i64 stress = -1, stress_n;\nvoid *rt_alloc(u64 size, int kind) {\n    if (stress < 0) {\n        stress = 0;\n        Str *v = env_(S("STRESS"));\n        stress = v ? strToInt(v) : 0;\n    }\n    if (stress > 0 \&\& ++stress_n % stress == 0) rt_gc();/' "$t/gc.c"
        sed -i 's/^void rt_gc_poll(void) {$/void rt_gc_poll(void) {\n    if (stress > 0 \&\& ++stress_n % stress == 0) rt_gc();/' "$t/gc.c"
        [ "$(grep -c 'stress_n % stress' "$t/gc.c")" = 2 ]
        sed -i 's/^CFLAGS="/CFLAGS="-DSTORE_POISON /' "$t/build.sh"
        grep -q STORE_POISON "$t/build.sh"
    fi
    sh "$t/build.sh" && cp "$t/rt_arm64.elf" "$3" ;;
go)
    cp "$here/gosvc/main.go" "$t" && printf 'module gosvc\ngo 1.27\n' > "$t/go.mod"
    out=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
    cd "$t" && CGO_ENABLED=0 GOOS=$3 GOARCH=arm64 go build -o "$out" . ;;
*) sed -n 2,6p "$0"; exit 2 ;;
esac
