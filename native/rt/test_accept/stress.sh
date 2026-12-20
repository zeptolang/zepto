#!/bin/sh
# stress.sh BUILD SCRIPTS...    a collection at every 1st, 7th and 50th allocation, with and without arenas, against the model
b=$1; shift
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
for s in "$@"; do for n in 1 7 50; do for a in "" arena; do
    [ $n = 1 ] && head -60 "$s" > "$t/s" || cp "$s" "$t/s"
    ACC_STRESS=$n "$b/real" script "$t/s" $a > "$t/o" 2> "$t/e" || { echo "ended with $?"; head -c 300 "$t/e"; }
    echo "$(basename "$s") every $n $a: $(python3 "$(dirname "$0")/model.py" check "$t/s" "$t/o" | cut -c1-400)"
done; done; done
