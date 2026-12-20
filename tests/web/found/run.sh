#!/bin/sh
# Runs every finding in tests/web/found and says how many still reproduce.
#   usage: tests/web/found/run.sh path/to/zepto [NN ...]      (some tests are heavy)
# A test exits 0 when its promise holds (fixed), 1 when the problem is still there, 2 when it could not run.
[ -x "$1" ] || { echo "usage: tests/web/found/run.sh path/to/zepto [NN ...]"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
cd "$(dirname "$0")" || exit 1
command -v timeout > /dev/null || timeout() { shift; "$@"; } # macOS has none
n=0 bad=0 broken=0
for t in [0-9][0-9]_*.py; do
    if [ $# -gt 0 ]; then case " $* " in *" ${t%%_*} "*) ;; *) continue ;; esac; fi
    n=$((n + 1))
    out=$(timeout 600 python3 "$t" "$zepto" 2>&1); code=$?
    case $code in
        0) echo "fixed      $t" ;;
        1) echo "REPRODUCES $t: $(echo "$out" | tail -1)"; bad=$((bad + 1)) ;;
        *) echo "COULD NOT RUN $t (exit $code): $(echo "$out" | tail -3)"; broken=$((broken + 1)) ;;
    esac
done
echo "$bad of $n reproduce${broken:+, $broken could not run}" | sed 's/, 0 could not run//'
[ $bad = 0 ] && [ $broken = 0 ]
