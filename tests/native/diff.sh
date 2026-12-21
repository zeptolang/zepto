#!/bin/sh
# The acceptance check of the native backend, in the dev container from the working copy:
#   bin/heavy tests/native/diff.sh build/zepto                 everything below
#   bin/heavy tests/native/diff.sh build/zepto PATH...         only these programs or directories
# Every program is built through Go and with --native; stdout, exit status and error message must
# agree (see diff.py for what is counted separately). Ends with DIFF OK or DIFF FAILED.
[ -x "$1" ] || { echo "usage: tests/native/diff.sh path/to/zepto [programs or directories]"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
shift
# The reference is the Go build of branch next (tests/native/ref.sh makes build/zepto-next), else of this compiler.
ref=$(dirname "$zepto")/zepto-next
[ -n "$ZEPTO_REF" ] || { [ -x "$ref" ] && export ZEPTO_REF="$ref"; }
echo "reference: Go build of ${ZEPTO_REF:-$zepto}"
if [ $# -gt 0 ]; then exec python3 "$here/diff.py" "$zepto" "$@"; fi
root=$(cd "$here/../.." && pwd)
bad=0
echo "== tests/*.zepto, tests/native and examples"
python3 "$here/diff.py" "$zepto" "$root/tests" "$root/examples" || bad=1
echo "== stack overflow (tests/native/overflow.sh)"
sh "$here/overflow.sh" "$zepto" || bad=1
echo "== tests/perf (each kernel)"
for k in sieve lcs matmul map; do
    python3 "$here/diff.py" "$zepto" --args $k "$root/tests/perf/p.zepto" > "$here/../../build/perf.diff" || bad=1
    echo "$k: $(tail -3 "$here/../../build/perf.diff" | head -2 | tr '\n' ' ')"
done
bench=${ZEPTO_BENCH:-$root/../../zepto-bench}
if [ -d "$bench/results" ]; then
    echo "== programs written by models ($bench/results)"
    python3 "$here/diff.py" "$zepto" --tasks "$bench/tasks" --tasks "$bench/../langbench" "$bench/results" || bad=1
fi
echo "== without native/opt.go (ZEPTO_NATIVE_OPT=0): tests/native and 1,000 random programs"
python3 "$here/diff.py" "$zepto" --noopt "$root/tests/native" || bad=1
python3 "$here/rand.py" "$zepto" 1000 --noopt --seed 5 || bad=1
echo "== random programs (tests/native/rand.py, ${ZEPTO_RANDOM:-100000} of them)"
python3 "$here/rand.py" "$zepto" "${ZEPTO_RANDOM:-100000}" || bad=1
[ $bad = 0 ] && echo "DIFF OK" || echo "DIFF FAILED"
exit $bad
