#!/bin/sh
# The tables on shared versions (native/rt/view.c): view.sh rt OUT.elf [EVERY]    in the container: a runtime that checks everything
# after each EVERY-th transaction (1), collects at every STRESS-th allocation, and overwrites what the tables free, also in the shared memory. With HURT=N one
# in N requests for memory of the tables fails, and it says so on stderr: for ../memory/model.py --hurt; with HURT_AT the one that
# --each asks for. It obeys the tests of journal.c.
set -e
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
rt=${RT:-$here/../../native/rt}
[ "$1" = rt ] || { sed -n 2,4p "$0"; exit 2; }
cp "$rt"/*.c "$rt"/*.h "$rt/build.sh" "$t"
{ echo "#define VIEW_CHECK ${3:-1}"; cat "$here/c/view_check.c"; } >> "$t/view.c"
sed -i 's/^    view_lame = false;$/&\n    view_check();/; s/^bool view_on, view_lame, view_direct;$/&\nstatic void view_check(void);/' "$t/view.c"
[ "$(grep -c '^    view_check();' "$t/view.c")" = 1 ]
for f in "store.c/void \*store_alloc" "shared.c/void \*shared_take"; do
    sed -i "s/^${f#*/}(u64 size) {\$/bool hurt(void);\n&\n    if (hurt()) return 0;/" "$t/${f%%/*}"
    grep -q 'if (hurt()) return 0;' "$t/${f%%/*}"
done
sed -i 's/^bool shared_give(const void \*at) {$/&\n    if (calm()) memset(to_write(at), 0xDD, shared_size(at));/' "$t/shared.c"
grep -q '0xDD, shared_size(at)' "$t/shared.c"
# a node that there was no memory for is nobody's: whoever looks at one ends here
echo 'void nowhere_away(void) { if (failed) memset(to_write(area->nowhere), 0xDD, TREE_NODES * TREE_MOST); }' >> "$t/versions.c"
sed -i 's/^static bool sound(Space \*s) { /void nowhere_away(void);\n&nowhere_away(); /' "$t/view.c"
grep -q '{ nowhere_away(); return' "$t/view.c"
# a collection forgets own rows, so none may come while a tree is being changed
sed -i 's/^    void \*p = rt_gc_dead ? .*$/    in_take = true;\n&\n    in_take = false;/; s/^static void \*take(Space \*s, u64 size) {$/bool in_take;\n&/; s/^    void \*p = store_alloc(size);.*$/    in_take = true;\n&\n    in_take = false;/' "$t/vindex.c"
[ "$(grep -c 'in_take = ' "$t/vindex.c")" = 2 ]
sed -i 's/^static void forget_dead(void) {$/extern bool in_take;\nvoid view_halt(void);\n&\n    if (in_take) view_halt();/' "$t/view.c"
grep -q 'if (in_take) view_halt' "$t/view.c"
echo 'void spare_away(void) { if (nspare) store_free(spare[--nspare]); }' >> "$t/vindex.c"
sed -i 's/^    tx.no++;$/&\n    void hurt_from_here(void);\n    hurt_from_here();/' "$t/table.c"
grep -q 'hurt_from_here();' "$t/table.c"
sed -i 's/used - unshared > (rt_limit .* 8 << 20))/used - unshared > 2000)/' "$t/table.c" # what is read goes over a few rows at a time
sed -i 's/some = rt_limit .* 8 << 20;/some = 2000;/' "$t/view.c"
grep -q 'unshared > 2000' "$t/table.c" && grep -q 'some = 2000' "$t/view.c"
sed -i 's/^CFLAGS="/CFLAGS="-DZEPTO_RUNTIME_TESTS /' "$t/build.sh"
sh "$here/../memory/build.sh" rt "$t" "$2" stress
