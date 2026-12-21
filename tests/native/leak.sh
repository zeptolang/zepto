#!/bin/sh
# The native program must not keep what it no longer uses (in the dev container from the working copy):
#   bin/heavy tests/native/leak.sh build/zepto
# leak.zepto allocates several GB; the collector reports its totals with ZEPTO_GC_STATS=1. The check: the
# output is right, at most 64 MB were alive after any collection and at most 256 MB were ever mapped.
[ -x "$1" ] || { echo "usage: tests/native/leak.sh path/to/zepto"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d "$(dirname "$1")/leak.XXXXXX") && trap 'rm -rf "$t"' EXIT
"$1" build --native "$here/leak.zepto" -o "$t/leak" || exit 1
ZEPTO_GC_STATS=1 "$t/leak" > "$t/out" 2> "$t/err" || { echo "LEAK FAILED: the program failed"; cat "$t/err"; exit 1; }
cat "$t/out" "$t/err"
python3 - "$t/out" "$t/err" <<'PY'
import re, sys
out, err = open(sys.argv[1]).read().split(), open(sys.argv[2]).read()
n = [int(x) for x in re.findall(r"\d+", err.split("\n")[0])]
ok = out == ["18000049", "80000780"] and len(n) == 5 and n[1] > 2 << 30 and n[2] < 64 << 20 and n[4] < 256 << 20
print("LEAK OK: %.1f GB allocated in all, %.1f MB alive at most, %.1f MB mapped" % (n[1] / 2**30, n[2] / 2**20, n[4] / 2**20) if ok else "LEAK FAILED")
sys.exit(0 if ok else 1)
PY
