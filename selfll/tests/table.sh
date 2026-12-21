#!/bin/sh
# The table of lines of zc against the frozen Go lltable (release-full), on every linked program in work folders of
# same.py (the .dwarf of macOS, the .first of Linux): table.sh ZC GO-LLTABLE DIR...
# Also `-code` on the programs. Exit 1 on any difference.
zc=$1 go=$2; shift 2
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
n=0 bad=0 codes=0
for d in "$@"; do
    for f in "$d"/*.dwarf "$d"/*.first; do
        [ -f "$f" ] || continue
        "$go" "$f" "$t/go" 2> /dev/null; a=$?
        "$zc" lltable "$f" "$t/zc" 2> /dev/null; b=$?
        n=$((n + 1))
        if [ $a != $b ] || { [ $a = 0 ] && ! cmp -s "$t/go" "$t/zc"; }; then
            echo "DIFFERS $f (go $a, zc $b)"; bad=$((bad + 1))
        fi
        p=${f%.dwarf}; p=${p%.first}
        if [ -f "$p" ]; then
            "$go" -code "$p" > "$t/cgo" 2>&1; "$zc" lltable -code "$p" > "$t/czc" 2>&1
            codes=$((codes + 1))
            cmp -s "$t/cgo" "$t/czc" || { echo "DIFFERS -code $p"; bad=$((bad + 1)); }
        fi
    done
done
echo "$n tables, $codes -code, $bad differ"
[ $n -gt 0 ] || { echo "no tables found"; exit 3; }
[ $bad = 0 ] && echo "SELFLL TABLE OK" || exit 1
