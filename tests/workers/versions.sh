#!/bin/sh
# The versions of the shared data (native/rt/versions.c on shared.c and trees.c): holders, a slow disk, a disk that fails, deaths at every
# step of a commit and real ones, little memory; and mistakes made on purpose. The lock-free steps are models: records.py.
#   tests/workers/versions.sh [SIZE=2] [only]      on a Mac and on Linux; only: no mistakes made on purpose
cd "$(dirname "$0")/../.." || exit 1
size=${1:-2}; t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
ulimit -c 0
here=$(pwd)
build() { cc -std=gnu11 -O2 $3 -Wall -Wextra -Wno-misleading-indentation -Werror -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt -DVERSIONS="\"$1\"" -o "$2" tests/workers/c/versions.c native/rt/trees.c; }
all() { # PROGRAM SIZE [say]
    for s in $(seq "$2"); do
        for a in "model $s 1500 300" "model $((s + 1)) 1500 300" "model $((s + 2)) 1500 60" "model $s 400 20000 16" "steps $s 40 60" "slow $s 10000 5000" "kills $s 2 300"; do
            timeout 120 "$1" $a > "$t/out" 2>&1; e=$?
            [ $e = 0 ] || { echo "$a: $(tail -1 "$t/out" | cut -c1-150) ($e)"; return 1; }
            if [ -n "$3" ]; then grep -v "VERSIONS OK" "$t/out"; fi
        done
    done
}
build "$here/native/rt/versions.c" "$t/san" "-O1 -fsanitize=undefined -fno-sanitize-recover" && all "$t/san" 1 && build "$here/native/rt/versions.c" "$t/good" && all "$t/good" "$size" say || { cat "$t/out"; echo "VERSIONS FAILED"; exit 1; }
[ "$2" = only ] && { echo "VERSIONS OK"; exit 0; }
bad=0
try() { # NAME OLD NEW: a mistake that must be found
    python3 - "$t/bad.c" "$2" "$3" <<'P' || exit 1
import sys
s = open("native/rt/versions.c").read(); a, b = sys.argv[2:]
if s.count(a) != 1: sys.exit(f"{s.count(a)} times: {a}")
open(sys.argv[1], "w").write(s.replace(a, b))
P
    if ! build "$t/bad.c" "$t/bad" 2> "$t/err"; then echo "DOES NOT BUILD: $1"; head -3 "$t/err"; bad=1; return; fi
    if all "$t/bad" 2 > "$t/why"; then echo "NOT FOUND: $1"; bad=1; else echo "found: $1: $(cut -c1-140 "$t/why")"; fi
}
try "a block goes before the disk has the version that dropped it" 'if (g.until > stored) break;' 'if (g.until > stored + 1) break;'
try "only the first version of a run is held" 'g.made <= held[i].last' 'g.made <= held[i].first'
try "only the last version of a run is held" 'held[i].first < g.until' 'held[i].last < g.until'
try "the last version that has a block does not hold it" 'held[i].first < g.until' 'held[i].first + 1 < g.until'
try "a block made in the version that is held" 'g.made <= held[i].last' 'g.made < held[i].last'
try "the last version of a run does not count" 'if (to < number(b)) to = number(b);' ''
try "the number in the record that is coming counts alone" 'if (to < number(b)) to = number(b);' 'to = number(c);'
try "the number in the record that is coming counts as the first one" '            from = number(a);
' ''
try "slow ones are forgotten" 'needed ? !add(&st.slow, g) : !shared_give(g.block)' 'needed ? false : !shared_give(g.block)'
try "slow ones are never looked at again" 'if (!st.left && st.slow.count &&' 'if (!st.left && st.slow.count && !now &&'
try "a large commit is given back too slowly" ' + st.due.count / 256;' ';'
try "slow ones are not looked at when there are many" ' || st.slow.bytes > st.kept + st.kept / 2 + LITTLE)' ')'
try "some slow ones stay when nobody holds anything" '(!n || oldest' '(oldest'
try "a chunk is given back at once" '    q->first = (u64)c->next, q->at = 0;
    return add(&st.due, (Gone){c, now, now});' '    q->first = (u64)c->next, q->at = 0;
    return shared_give(c);'
try "the lists are not noted" 'if (!shared_note(&to[i])) failed = true;' ''
try "the lists change after the version is published" '    shared_step();
    area->before = newest();' '    shared_step();
    to[0] = from[0] + 0 * (area->before = newest(), 1), to[4]++;'
try "after a death the version before does not know the newest one" 'void versions_repair(void) {
    link_last();' 'void versions_repair(void) {'
try "the version before is written down too late" '    area->before = newest();
    atomic_signal_fence(memory_order_seq_cst);
    shared_step();
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);' '    const Version *b = newest();
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);
    shared_step();
    area->before = b;'
try "the old record of a version is lost" 'if (!w || !commit_drop(v, v->no)) {' 'if (!w) {'
try "the old part is lost" '(was && !commit_drop(was, *was))' '(was && !*was)'
try "what was made in this commit waits like the others" 'made == now ? shared_give(block) : add' 'made > now ? shared_give(block) : add'
try "no memory in the middle is not noticed" 'failed |= !good;' ''
try "stepping back: what lives again stays in the queue" 'if (g.made <= stored->no && stored->no < g.until' 'if (0 && g.made <= stored->no && stored->no < g.until'
try "stepping back: the record of the stored version is lost" ' && g.block != stored) continue;' ') continue;'
try "stepping back: what is newer is lost" '        newer(&s, (i64)i, part, since, arg);
' '        (void)newer, (void)arg;
'
try "stepping back: the newer part itself is lost" '        good = commit_drop(part, *part);
' ''
try "stepping back: one version too few" 'u64 since = b->no + 1;' 'u64 since = b->no + 2;'
try "stepping back: versions without a line are lost" '    while ((n = atomic_load_explicit(&b->next, memory_order_relaxed)) && n->end <= b->end) b = n;' '    n = 0; if (n) b = n;'
try "stepping back: it does not count as stored" 'if (v->back && atomic_load' 'if (0 && v->back && atomic_load'
try "stepping back: the next version counts as stored, too" 'w->no = now, w->back = 0;' 'w->no = now;'
try "stepping back: only the last range is known" 'was->r[first].to < waits) first++;' 'was->r[first].to < waits + 1000) first++;'
try "stepping back: the old ranges are never forgotten" 'was->r[first].to < waits) first++;' 'was->r[first].to < waits * 0) first++;'
try "stepping back: the range before is not joined" 'was->r[count - 1].to + 1 == b->no' 'was->r[count - 1].to + 1 == 0'
try "stepping back: a range ends too early" 'lost->r[count - first].to = v->no;' 'lost->r[count - first].to = v->no - 1;'
try "stepping back: the journal does not go back" 'w->end = b->end, w->back' 'w->back'
try "stepping back: the old list of ranges is lost" '(was && !commit_drop(was, was->made))) {
        commit_undo();' '(was && !was->made)) {
        commit_undo();'
[ $bad = 0 ] && echo "VERSIONS OK, ALL FOUND" || { echo "VERSIONS FAILED"; exit 1; }
