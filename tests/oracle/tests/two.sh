#!/bin/sh
# two.sh SNIPPETS: both.py -d on two halves at the same time
cd "$(dirname "$0")/.."; d=$(mktemp -d)
awk -v d="$d" '{print > (d "/p" (NR%2))}' "$1"
python3 tests/both.py -d < $d/p0 > $d/r0 & python3 tests/both.py -d < $d/p1 > $d/r1; wait
cat $d/r0 $d/r1 | cut -c1-${2:-260}
