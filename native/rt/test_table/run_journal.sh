#!/bin/sh
# journal.c against the last compiler written in Go: the same operations on a compiled service and on harness_journal.c must give the same
# answers and the same tables.jsonl, also after restarts, kills, failed writes and fsyncs, and on damaged files.
#   run_journal.sh path/to/zepto-026 [seeds=4] [lines=400] [damaged=150]        KEEP=dir: where the programs are built
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
[ $# -gt 0 ] && shift
cd "$(dirname "$0")" || exit 1
t=${KEEP:-$(mktemp -d)} && mkdir -p "$t"
[ -n "$KEEP" ] || trap 'rm -rf "$t"' EXIT
at() { echo "\"main.zepto:$(grep -n "^table $1 " ref_journal.zepto | cut -d: -f1)\""; }
# the same program twice, the second time with two migrates in its first two lines (they run one time, on stored data only)
build() { [ -x "$t/$1" ] || (mkdir -p "$t/$1.d" && cat > "$t/$1.d/main.zepto" && cd "$t/$1.d" && ZEPTO_RUNTIME_TESTS=1 "$zepto" build main.zepto -o "$t/$1") || exit 1; }
build ref < ref_journal.zepto
{ echo 'migrate "first \"one\"" { for r in Key { r.n = 1 } }'; echo 'migrate "second" { for r in Key { r.n = 2 } }'; cat ref_journal.zepto; } | build refm
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -Wall -Wextra -Werror -DSTORE_POISON"
mkdir -p "$t/o"
for f in ../*.c harness_journal.c; do
    gcc $CFLAGS -DZEPTO_RUNTIME_TESTS -DAT_ALL="$(at All)" -DAT_KEY="$(at Key)" -DAT_REF="$(at Ref)" -c "$f" -o "$t/o/$(basename "$f" .c).o" &
done
wait
gcc -o "$t/harness" "$t"/o/*.o && gcc -O1 -Wall -include signal.h -o "$t/trace" trace.c || exit 1
python3 test_journal.py "$t" "$@"
