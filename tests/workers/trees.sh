#!/bin/sh
# The two trees with old versions (native/rt/trees.c) against plain arrays, and mistakes made on purpose that this must find.
#   tests/workers/trees.sh [STEPS=60000] [only]      on a Mac and on Linux; only: no mistakes made on purpose
cd "$(dirname "$0")/../.." || exit 1
steps=${1:-60000}; t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
export ASAN_OPTIONS=detect_leaks=0
build() { cc -std=gnu11 -O1 -g -Wall -Wextra -Werror -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -fsanitize=address,undefined -fno-sanitize-recover -I native/rt -o "$2" tests/workers/c/trees.c "$1"; }
all() { # PROGRAM STEPS: every kind of table; stops at the first thing that is wrong
    for a in "1 $2 2000 50" "2 $2 0 400" "3 $2 100000 100000" "4 $2 70 3" "5 $2 5000 1" "6 $2 -1 40" "7 $2 -1 1000000" "8 $2 -1 2" "9 $(($2 * 2)) 100000 1 $2" "10 $2 -1 1 10000"; do timeout 300 "$1" $a > "$t/out" 2>&1 || { echo "$a: $(grep -v 'nodes made$' "$t/out" | grep -m1 -E 'ERROR|error|:' | cut -c1-150)"; return 1; }; done
}
build native/rt/trees.c "$t/good" || exit 1
all "$t/good" "$steps" || { echo "TREES FAILED"; exit 1; }
# As in the image: gcc's -O2 with these flags finds a wrong use of types that the sanitizers do not see.
cc -std=gnu11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -fno-omit-frame-pointer -DZEPTO_RT_VISIBLE -I native/rt -c -o "$t/fast.o" native/rt/trees.c &&
    cc -std=gnu11 -O1 -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt -o "$t/fast" tests/workers/c/trees.c "$t/fast.o" || exit 1
all "$t/fast" "$steps" || { echo "TREES FAILED with -O2"; exit 1; }
echo "as they are: OK, 10 kinds of tables, $steps steps each, twice, with the address sanitizer and with -O2"
[ "$2" = only ] && { echo "TREES OK"; exit 0; }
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
try "an old node is changed in place" 'if (n[0] >= s->since) return' 'if (n[0] + 1 >= s->since) return'
try "an old node is made longer in place" 'if (n[0] >= s->since && words' 'if (n[0] + 1 >= s->since && words'
try "a copy keeps its old time" '    w[0] = s->now;
    *slot = (const' '    *slot = (const'
try "a longer copy keeps its old time" '    w[0] = s->now;
    *slot = READ' '    *slot = READ'
try "a copied node is not dropped" '    s->drop(s, n);
    return w;
}

// --- by id' '    return w;
}

// --- by id'
try "a node made longer is not dropped" '    s->drop(s, n);
    return w;
}

// --- the ids' '    return w;
}

// --- the ids'
try "a node is made longer than its block" '&& words + (u64)by <= room)' '&& words + (u64)by <= room + 1)'
try "a leaf does not know that it has moved" 'if (*slot != b) w->room = (u16)(block(2 + n) / 8);' ''
try "negative ids come last" 'return (u64)id ^ (u64)1 << 63;' 'return (u64)id;'
try "a scan begins below the tree with the wrong child" 'if (!covers(x, k)) k = 0;' ''
try "a scan forgets the rest of a node" 'c->at[c->d]++; // this child is entered now' 'c->at[c->d] = FAN;'
try "empty nodes stay" 'path[d - gone]->n == (gone ? 1 : 0)' 'gone < 1 && path[d]->n == 0'
try "the tree never gets lower" 'while (x->shift && ((const INode *)x->top)->n == 1)' 'while (false)'
try "the tree gets lower with the wrong prefix" 'x->prefix = x->prefix << BITS | i' 'x->prefix = x->prefix << BITS'
try "a leaf with a gap is copied whole" 'if (!b && n->n == FAN)' 'if (!b && n->n >= FAN - 1)'
try "the number of ids after a split" 'NUMBERS(w)[i++] -= n;' 'i++;'
try "a lower id does not lower the key" 'if (i == 0 && id < w->k[0]) w->k[0] = id;' ''
try "a neighbour is changed that others see" 'append(own_inner(s, &KIDS(w)[i]), r, 0);' 'append((LNode *)l, r, 0);'
try "a joined node is not dropped" '        s->drop(s, r);
' ''
try "the numbers of joined nodes" 'NUMBERS(w)[i] += NUMBERS(w)[i + 1];' ''
try "joining takes a node where none may be taken" 'if (!s->since && 2 + l->n' 'if (false && 2 + l->n'
try "a root with one child stays" '!(b = *x)->leaf && b->n == 1' '!(b = *x)->leaf && b->n == 0'
try "rows end with their leaf" 'if (i >= b->n) c->d--;' 'if (i >= b->n) c->d = -1;'
try "rows with a gap are copied as one piece" '(u64)*k == m - 1)' '(u64)*k <= m)'
try "rows of the next leaf are taken from this one" '++k < end && *k <= last' '++k < end && *k <= last + 1'
try "another hash at the same place is taken for this one" 'if (e[0].u != h) break;' ''
try "the first id of a list" 'while (!b->leaf) b = kid(b, 0);
    return b->k[0];' 'while (!b->leaf) b = kid(b, 0);
    return b->k[b->n - 1];'
try "two ids in the wrong order" 'id < *other ? id : *other, id < *other ? *other : id' '*other, id'
try "a list goes deeper as an id" 'bool many = n->many & p;' 'bool many = false;'
try "a place stays taken when its hash goes deeper" 'w->one &= ~p, w->many &= ~p;' 'w->one &= ~p;'
try "a list with one id stays" 'if (l->leaf && l->n == 1)' 'if (l->leaf && l->n == 0)'
try "the list for one id is not dropped" '            s->drop(s, l);
' ''
try "a node with nothing stays" 'taken(w->one | w->many) < 2; d--)' 'taken(w->one | w->many) == 1; d--)'
try "a node that goes is not dropped" '        s->drop(s, was);
' '        (void)was;
'
try "a list moves up as an id" '*(many ? &up->many : &up->one) |= p' '*(many ? &up->one : &up->one) |= p'
try "moving up takes a node where none may be taken" 'if (!none && !s->since && block' 'if (false && block'
try "a table without rows keeps a node" 'if (!(w->one | w->many | w->deeper)) {' 'if (false) {'
try "lists below are not looked at" 'if (!byval_single(n->w[i].p)) return false;' 'if (false) return false;'
try "lists stay when a tree goes" 'left; left &= left - 1) list_free' 'left && false; left &= left - 1) list_free'
try "an id far away has the row of another one" '    if (!covers(x, k)) return 0;
' '    if (!x->top) return 0;
'
try "an id far away has a place" '    if (!covers(x, k)) return false;
' '    if (!x->top) return false;
'
try "small nodes never join" '} else if (c->n < most / 4) {' '} else if (c->n < 1) {'
try "a lone hash stays below" 'block(words(up) + 1) != block(words(up) - 1)) break;' 'block(words(up) + 1) != block(words(up) - 1)) break;
        if (!none && s->since) break;'
try "a node is read past its end" 'if (!none) e[0] = w->w[0], e[1] = w->w[1];' 'e[0] = w->w[0], e[1] = w->w[1];'
[ $bad = 0 ] && echo "TREES OK, ALL FOUND" || { echo "TREES FAILED"; exit 1; }
