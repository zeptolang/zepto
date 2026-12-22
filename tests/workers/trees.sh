#!/bin/sh
# The two trees with old versions (native/rt/trees.c) against plain arrays, and mistakes made on purpose that this must find.
#   tests/workers/trees.sh [STEPS=60000]        on a Mac and on Linux, with the address sanitizer
cd "$(dirname "$0")/../.." || exit 1
steps=${1:-60000}; t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
export ASAN_OPTIONS=detect_leaks=0
build() { cc -std=gnu11 -O1 -g -Wall -Wextra -Werror -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -fsanitize=address,undefined -fno-sanitize-recover -I native/rt -o "$2" tests/workers/c/trees.c "$1"; }
all() { # PROGRAM STEPS: every kind of table; stops at the first thing that is wrong
    for a in "1 $2 2000 50" "2 $2 0 400" "3 $2 100000 100000" "4 $2 70 3" "5 $2 5000 1" "6 $2 -1 40" "7 $2 -1 1000000" "8 $2 -1 2"; do timeout 300 "$1" $a > "$t/out" 2>&1 || { echo "$a: $(grep -v 'nodes made$' "$t/out" | grep -m1 -E 'ERROR|error|:' | cut -c1-150)"; return 1; }; done
}
build native/rt/trees.c "$t/good" || exit 1
all "$t/good" "$steps" || { echo "TREES FAILED"; exit 1; }
echo "as they are: OK, 8 kinds of tables, $steps steps each, twice"
bad=0
try() { # NAME OLD NEW: a mistake that must be found
    python3 - "$t/bad.c" "$2" "$3" <<'P' || exit 1
import sys
s = open("native/rt/trees.c").read(); a, b = sys.argv[2:]
if s.count(a) != 1: sys.exit(f"{s.count(a)} times: {a}")
open(sys.argv[1], "w").write(s.replace(a, b))
P
    if ! build "$t/bad.c" "$t/bad" 2> "$t/err"; then echo "DOES NOT BUILD: $1"; head -3 "$t/err"; bad=1; return; fi
    if all "$t/bad" 30000 > "$t/why"; then echo "NOT FOUND: $1"; bad=1; else echo "found: $1: $(cut -c1-120 "$t/why")"; fi
}
try "an old node is changed in place" 'if (n[0] >= s->since)' 'if (n[0] + 1 >= s->since)'
try "a copy keeps its old time" '    w[0] = s->now;' ''
try "a copied node is not dropped" '    s->drop(s, n);
    return w;' '    return w;'
try "negative ids come last" 'return (u64)id ^ (u64)1 << 63;' 'return (u64)id;'
try "a scan begins below the tree with the wrong child" 'if (!covers(x, k)) k = 0;' ''
try "a scan forgets the rest of a node" 'c->at[c->d]++; // this child is entered now' 'c->at[c->d] = FAN;'
try "empty nodes stay" 'path[d - gone]->n == (gone ? 1 : 0)' 'gone < 1 && path[d]->n == 0'
try "the tree never gets lower" 'while (x->shift && ((const INode *)x->top)->n == 1)' 'while (false)'
try "the tree gets lower with the wrong prefix" 'x->prefix = x->prefix << BITS | i' 'x->prefix = x->prefix << BITS'
try "the number of pairs after a split" 'PAIRS(w)[i++] -= n;' 'i++;'
try "a lower pair does not lower the key" 'if (i == 0 && whole(k) < whole(w->k[0])) w->k[0] = k;' ''
try "a neighbour is changed that others see" 'BNode *l = own_node(s, &KIDS(w)[i]);' 'BNode *l = (BNode *)KID(w, i);'
try "a joined node is not dropped" '        s->drop(s, r);
' ''
try "the numbers of joined nodes" 'PAIRS(w)[i] += PAIRS(w)[i + 1];' ''
try "a count ends with its leaf" 'if (i + n < b->n) return n;' 'if (n) return n;'
try "the first id of a value at the end of a leaf" 'if (byval_next(&c, &k)) *first = k.id;' 'if (byval_next(&c, &k)) *first = k.id + 1;'
try "other pairs in the next leaf" 'i == w->n || w->k[i - 1].h == k.h || w->k[i].h == k.h' 'w->k[i - 1].h == k.h || (i < w->n && w->k[i].h == k.h)'
try "other pairs in the leaf before" 'mates = i == 0 || i == w->n || w->k[i - 1].h == k.h' 'mates = i == w->n || (i && w->k[i - 1].h == k.h)'
try "the highest hash" 'h == ~(u64)0 ? byval_all(x) : ' ''
try "a root with one child stays" '!(b = *x)->leaf && b->n == 1' '!(b = *x)->leaf && b->n == 0'
try "a run goes on into the next value" 'if (b->k[n - 1].h != h)' 'if (b->k[n - 1].h != h && i)'
try "a run ends with its leaf" 'if (i >= n) c->d--;
        else if (!b->leaf) c->at' 'if (i >= n) c->d = -1;
        else if (!b->leaf) c->at'
try "a leaf with a gap is copied whole" 'if (!b && n->n == FAN)' 'if (!b && n->n >= FAN - 1)'
try "rows with a gap are copied as one piece" '(u64)k->id == m - 1)' '(u64)k->id <= m)'
try "rows of the next leaf are taken from this one" '++k < end && k->id <= last' '++k < end && k->id <= last + 1'
[ $bad = 0 ] && echo "TREES OK, ALL FOUND" || { echo "TREES FAILED"; exit 1; }
