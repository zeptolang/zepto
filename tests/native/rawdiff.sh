#!/bin/sh
# The reviewer's differential test on raw sockets (tests/native/rawdiff.py) over the reviewer's services
# (tests/native/rv/r1..r10), in the dev container from the working copy:
#   bin/heavy tests/native/rawdiff.sh build/zepto N SEED [r1 r2 ...]
# Builds every service natively and through Go into a folder of build/, runs rawdiff.py on each.
# Ends with RAWDIFF OK or RAWDIFF FAILED.
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); n=$2; seed=$3; shift 3
here=$(cd "$(dirname "$0")" && pwd)
names=${*:-r1_params r2_bodies r3_forms r4_answers r5_html r6_errors r7_state r8_auth r9_big r10_rec}
sbin=$(mktemp -d "$(dirname "$zepto")/rv-XXXXXX")
bad=0
for s in $names; do
    "$zepto" build --native "$here/rv/$s.zepto" -o "$sbin/$s.nat" && "$zepto" build "$here/rv/$s.zepto" -o "$sbin/$s.ref" >/dev/null || { echo "$s: build failed"; bad=1; continue; }
    (cd "$sbin" && python3 "$here/rawdiff.py" "$sbin" "$s" "$n" "$seed") > "$sbin/$s.log" 2>&1 || bad=1
    grep -E -A3 "^DIFF" "$sbin/$s.log" | cut -c1-400 | head -16; grep -E "differ|RAWDIFF|SIGTERM|^  (ref|nat) \[|^   " "$sbin/$s.log" | cut -c1-300
done
rm -r "$sbin"
[ $bad = 0 ] && echo "RAWDIFF OK" || echo "RAWDIFF FAILED"
exit $bad
