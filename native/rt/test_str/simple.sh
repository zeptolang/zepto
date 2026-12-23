#!/bin/sh
# Builds simple.c (the functions that look at 16 bytes at a time, against simple slow ones) and runs it: as it is, with
# the address and undefined behaviour sanitizers, on a Mac with ARM64 also for x86-64; each with random texts of its own.
#   native/rt/test_str/simple.sh [CASES] [SEED]        the last line is SIMPLE OK or FAILED
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -r -- "${t:?}"' EXIT
n=${1:-300000} seed=${2:-1}
one() { # NAME CASES SEED FLAGS...
    name=$1 cases=$2 s=$3; shift 3
    ${CC:-cc} -std=gnu11 -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -I.. "$@" simple.c ../float.c ../math.c -o "$t/$name" -lm >"$t/$name.txt" 2>&1 && "$t/$name" "$cases" "$s" >>"$t/$name.txt" 2>&1
    echo $? >"$t/$name.exit"
}
one plain "$n" "$seed" -O2 -Wall & one checked $((n / 5)) $((seed + 1)) -g -O1 -DSB_COPY=5000 -DPART_ALL=20 -fsanitize=address,undefined -fno-sanitize-recover=all &
all="plain checked"
if [ "$(uname -sm)" = "Darwin arm64" ]; then one x86-64 "$n" $((seed + 2)) -O2 -arch x86_64 & all="$all x86-64"; fi
wait
bad=0
for a in $all; do
    echo "== $a"; tail -12 "$t/$a.txt" | cut -c1-400
    [ "$(cat "$t/$a.exit")" = 0 ] || bad=1
done
[ $bad = 0 ] && echo "SIMPLE OK" || { echo "SIMPLE FAILED"; exit 1; }
