#!/bin/sh
# native/rt/test_table/run_journal.sh with arenas as web.c uses them (see table_arena.sh).
#   bin/heavy sh tests/verify/journal_arena.sh zepto-026 [seeds=4] [lines=300] [damaged=100]     the last line is JOURNAL OK
z=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
cd "$(dirname "$0")/../.." || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/native" && cp -r native/rt "$t/native/rt"
python3 - "$t/native/rt/test_table/harness_journal.c" <<'P'
import sys
s = open(sys.argv[1]).read()
a, b = s.index("static u8 *chunk, *from;"), s.index("static void run(Str *line) {")
s = s[:a] + """static i64 held = -1;
static void turn_begins(void) { held = rt_arena_begin(); }
static void turn_ends(void) { if (held >= 0) rt_arena_end(held), held = -1, wiped++; }

""" + s[b:]
open(sys.argv[1], "w").write(s)
P
sh "$t/native/rt/test_table/run_journal.sh" "$z" "$@"
