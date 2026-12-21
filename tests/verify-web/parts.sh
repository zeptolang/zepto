#!/bin/sh
# parts.sh [OLD_COMMIT=265ebde] [N]   html.c and rt_http_date against those of OLD_COMMIT, plain and with ASan/UBSan
old=${1:-265ebde} n=${2:-300000}
cd "$(dirname "$0")/../.." || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
git show "$old:native/rt/html.c" > "$t/old.c" && git show "$old:native/rt/misc.c" > "$t/oldm.c" || exit 1
{ printf '#define address old_address\n#define escapeHTML old_escapeHTML\n#define joinHtml old_joinHtml\n#define entity old_entity\n'; sed 's/^static bool entity(/bool entity(/' "$t/old.c"; } > "$t/old_html.c"
date() { sed -n '/^static i64 floordiv/p; /^static void civil_from_days/,/^}/p; /^#define ABS_DAYS/p; /^#define UNIX_TO_ABS/p; /^static void unix_split/,/^}/p; /^static void put_num/,/^}/p; /^Str \*rt_http_date/,/^}/p' "$1" |
    sed "s/floordiv/$2_floordiv/g; s/civil_from_days/$2_civil/g; s/unix_split/$2_split/g; s/put_num/$2_num/g; s/rt_http_date/$2_date/; s/^#define/#undef ABS_DAYS_x\n&/"; }
date "$t/oldm.c" old > "$t/old_date.c"; date native/rt/misc.c new > "$t/new_date.c"
for san in "" "-fsanitize=address,undefined -DASAN"; do
    cc -std=gnu11 -O1 -g -w $san -DZEPTO_RT_VISIBLE -I native/rt -I "$t" tests/verify-web/parts.c "$t/old_html.c" -o "$t/parts" || exit 1
    [ -n "$san" ] && k=$((n / 20)) || k=$n
    ASAN_OPTIONS=detect_leaks=0 "$t/parts" "$k" || exit 1
done
