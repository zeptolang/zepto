#!/bin/sh
# The tables on shared versions (native/rt/view.c): view.sh rt OUT.elf [EVERY]    in the container: a runtime that checks everything
# after each EVERY-th transaction (1), collects at every STRESS-th allocation, and overwrites what the tables free.
set -e
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
rt=${RT:-$here/../../native/rt}
[ "$1" = rt ] || { sed -n 2,3p "$0"; exit 2; }
cp "$rt"/*.c "$rt"/*.h "$rt/build.sh" "$t"
{ echo "#define VIEW_CHECK ${3:-1}"; cat "$here/c/view_check.c"; } >> "$t/view.c"
sed -i 's/^    view_lame = false;$/&\n    view_check();/; s/^bool view_on, view_lame;$/&\nstatic void view_check(void);/' "$t/view.c"
[ "$(grep -c '^    view_check();' "$t/view.c")" = 1 ]
sh "$here/../memory/build.sh" rt "$t" "$2" stress
