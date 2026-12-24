#!/bin/sh
# The memory that the workers share (native/rt/shared.c): deaths at every step of a commit, real ones too, and mistakes made on purpose.
#   tests/workers/shared.sh [SIZE=3] [only]      on a Mac and on Linux; only: no mistakes made on purpose
cd "$(dirname "$0")/../.." || exit 1
size=${1:-3}; t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
ulimit -c 0
build() { cc -std=gnu11 -O2 $3 -Wall -Wextra -Wno-misleading-indentation -Werror -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt -DSHARED="\"$1\"" -o "$2" tests/workers/c/shared.c; }
all() { # PROGRAM SIZE
    for s in $(seq "$2"); do
        for a in "steps $s 200 16" "runs $s 40000 16" "runs $s 40000 64" "kills $s 200 256"; do timeout 120 "$1" $a > "$t/out" 2>&1 || { echo "$a: $(tail -1 "$t/out" | cut -c1-150)"; return 1; }; if [ -n "$3" ]; then head -1 "$t/out"; fi; done
    done
}
here=$(pwd)
build "$here/native/rt/shared.c" "$t/san" "-O1 -fsanitize=undefined -fno-sanitize-recover" && all "$t/san" 1 && build "$here/native/rt/shared.c" "$t/good" && all "$t/good" "$size" say || { echo "SHARED FAILED"; exit 1; }
[ "$2" = only ] && { echo "SHARED OK"; exit 0; }
bad=0
try() { # NAME OLD NEW: a mistake that must be found
    python3 - "$t/bad.c" "$2" "$3" <<'P' || exit 1
import sys
s = open("native/rt/shared.c").read(); a, b = sys.argv[2:]
if s.count(a) != 1: sys.exit(f"{s.count(a)} times: {a}")
open(sys.argv[1], "w").write(s.replace(a, b))
P
    if ! build "$t/bad.c" "$t/bad" 2> "$t/err"; then echo "DOES NOT BUILD: $1"; head -3 "$t/err"; bad=1; return; fi
    if all "$t/bad" 3 > "$t/why"; then echo "NOT FOUND: $1"; bad=1; else echo "found: $1: $(cut -c1-140 "$t/why")"; fi
}
try "a word is changed before its note counts" '    ORDER();
    shared_step();
    head->notes = n + 1;' '    ORDER();
    if (n % 2) shared_step();
    head->notes = n + (n % 2 ? 1 : 0);'
try "the notes are taken back in the order in which they came" 'for (u64 n = head->notes; n-- > 0;)' 'for (u64 n = 0; n < head->notes; n++)'
try "a published commit is taken back" 'if (published < head->version)' 'if (published <= head->version)'
try "a commit that was not published stays" 'if (published < head->version)' 'if (published + 1 < head->version)'
try "the links of a page are not noted" '        note(&p->links);
' ''
try "what a page is is not noted" '        note(&p->what);
' ''
try "the bits of a new page are not noted" '        note(&p->bits[i]);
' ''
try "the bit of a block that is given is not noted" '    note(w);
    put(w, *w & ~bit);' '    put(w, *w & ~bit);'
try "the bit of a block that is taken is not noted" '    note(w);
    put(w, *w | (u64)1 << b);' '    put(w, *w | (u64)1 << b);'
try "the last noted word of the commit before" '    last = 0;
' ''
try "each commit has the same number" '    head->attempt++;
' ''
try "free runs do not become one" 'if (KIND(after) == FREE) pull' 'if (false) pull'
try "the run before is not joined" 'if (KIND(before) == FREE || KIND(before) == FREE_END) pg' 'if (KIND(before) == FREE) pg'
try "a large block keeps the mark of a free end" '        put(&page(pg + n - 1)->what, INSIDE);
' ''
try "new pages are not counted" '        if (pg + n > head->top) head->top = pg + n;
' ''
try "the bound is not looked at" '>= n && to_come(pg, n) <= may_come;' '>= n;'
try "the bound counts what is there already" 'k = end <= head->top ? 0 : pg < head->top ? end - head->top : n;' 'k = n;'
try "the bound does not count pages that were given back" 'k += pages[pg].gone;' 'k += 0 * pages[pg].gone;'
try "pages that come do not count for the bound" '        may_come -= come;
' ''
try "a page that is taken again counts as given back" '        if (head->gone) come_back(pg, n);' '        if (0) come_back(pg, n);'
try "more is given back than may go" '                if (k > most) k = most;
' ''
try "only the first of the pages comes back" '        set_gone(i, k, 0);' '        set_gone(i, 1, 0);'
try "pages in use are given back" 'u64 end = pg + PAGES(pages[pg].what);
            if (end > head->top) end = head->top;' 'u64 end = pg + PAGES(pages[pg].what) + 1;
            if (end > head->top) end = head->top;'
try "pages that nobody ever had are given back" '            if (end > head->top) end = head->top;
            for (u64 i = pg, k; most && i < end; i += k) {' '            for (u64 i = pg, k; most && i < end; i += k) {'
try "a death while pages are marked is not noticed" '    if (head->marks) {' '    if (0) {'
try "nobody hears that pages are being marked" '    put(&head->marks, 1);
    ORDER();' '    ORDER();'
try "no room for notes is not looked at" 'if (!calm() || size > npages' 'if (size > npages'
try "no memory, although a longer run is free" 'for (Word *b = own + 1; !pg && b <' 'for (Word *b = own + 1; !pg && !at && b <'
try "no memory, although the list has one that is long enough" 'for (; !pg && at; at' 'for (; !pg && at && 0; at'
try "one block needs more notes than there may be room for" 'CALM = 64' 'CALM = 6'
try "a word of others is changed without room for its note" 'bool shared_note(u64 *word) {
    if (!calm()) return false;' 'bool shared_note(u64 *word) {
    if (!calm()) return true;'
try "a word of others is not noted" '    note(word);
' '    (void)word;
'
[ $bad = 0 ] && echo "SHARED OK, ALL FOUND" || { echo "SHARED FAILED"; exit 1; }
