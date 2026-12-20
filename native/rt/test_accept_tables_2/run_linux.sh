#!/bin/sh
# Build ref_adv.zepto (with Go 0.2.5) and harness_adv.c (with production flags + ACC_STRESS GC hook) and run compare_go.py.
# Usage: sh run_linux.sh path/to/zepto-025 [OUT]
set -e
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
here=$(cd "$(dirname "$0")" && pwd)
out=${2:-/tmp/accept-tables-2-linux}
rm -rf "$out" && mkdir -p "$out/src" "$out/go"

cp "$here"/../*.c "$here"/../*.h "$out/src/"
cp "$here/harness_adv.c" "$out/src/"
cp "$here/ref_adv.zepto" "$out/go/main.zepto"

at() { echo "\"main.zepto:$(grep -n "^table $1 " "$out/go/main.zepto" | cut -d: -f1)\""; }

# Inject ACC_STRESS hook into gc.c (same technique as test_accept/build_real.sh)
sed -i 's/^void \*rt_alloc(u64 size, int kind) {/i64 acc_stress;\nstatic i64 acc_count;\nvoid *rt_alloc(u64 size, int kind) {\n    if (acc_stress \&\& ++acc_count % acc_stress == 0) rt_gc();/' "$out/src/gc.c"

(cd "$out/go" && "$zepto" build main.zepto -o "$out/ref_adv")

cd "$out/src"
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -Wall -Wextra -Werror"
DEFINES="-DAT_ADV=$(at Adv) -DAT_IDTAB=$(at IdTab) -DAT_IDCHILD=$(at IdChild) -DAT_UNITAB=$(at UniTab)"
pids=""
for f in *.c; do
    gcc $CFLAGS $DEFINES -c "$f" -o "${f%.c}.o" &
    pids="$pids $!"
done
for p in $pids; do wait "$p"; done
gcc -o "$out/harness_adv" ./*.o

python3 "$here/compare_go.py" "$out/ref_adv" "$out/harness_adv"
