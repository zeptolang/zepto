#!/bin/sh
# Differential runner comparing native build (build/zepto build --native) against Go reference compiler (zepto-025).
# Usage: sh native/rt/test_accept_maps/run_diff.sh [path/to/zepto [path/to/zepto-025]]
set -e
ulimit -c 0 2>/dev/null || true
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
ZEPTO=${1:-$root/build/zepto}
REF=${2:-$root/../../zepto/build/zepto-025}

[ -x "$ZEPTO" ] || { echo "missing native compiler: $ZEPTO"; exit 2; }
[ -x "$REF" ] || { echo "missing Go reference compiler: $REF"; exit 2; }

t=$(mktemp -d /tmp/accept_maps_diff.XXXXXX)
trap 'rm -rf "$t"' EXIT

run_one() {
    name=$1
    src="$here/$name.zepto"
    echo "=== $name ==="
    "$REF" build "$src" -o "$t/${name}_go"
    "$ZEPTO" build --native "$src" -o "$t/${name}_nat"
    set +e
    "$t/${name}_go" > "$t/${name}_go.out" 2> "$t/${name}_go.err"
    go_rc=$?
    "$t/${name}_nat" > "$t/${name}_nat.out" 2> "$t/${name}_nat.err"
    nat_rc=$?
    set -e
    if [ "$go_rc" = "$nat_rc" ] && cmp -s "$t/${name}_go.out" "$t/${name}_nat.out" && cmp -s "$t/${name}_go.err" "$t/${name}_nat.err"; then
        echo "$name: MATCH (exit=$go_rc, $(wc -l < "$t/${name}_go.out") lines)"
        return 0
    else
        echo "$name: DIFFER (go exit=$go_rc, native exit=$nat_rc)"
        diff -u "$t/${name}_go.out" "$t/${name}_nat.out" | head -40 || true
        if ! cmp -s "$t/${name}_go.err" "$t/${name}_nat.err"; then
            echo "-- stderr diff --"
            diff -u "$t/${name}_go.err" "$t/${name}_nat.err" | head -20 || true
        fi
        return 1
    fi
}

bad=0
run_one diff_maps || bad=1
run_one repro_lifo_crash || bad=1
run_one repro_bool_lists || bad=1
echo "--- pending big/native 2-arg map_values(m, esz) check (informational on deedbc6 base) ---"
run_one repro_bool_values_pending || true
if [ "$bad" = 0 ]; then
    echo "ACCEPT_DIFF OK"
else
    echo "ACCEPT_DIFF FOUND DIFFERENCES"
fi
exit $bad
