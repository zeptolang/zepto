#!/bin/sh
# The versions of the shared data (native/rt/versions.c on shared.c and trees.c): holders, a slow disk, a disk that fails, deaths at every
# step of a commit and real ones, little memory; the lists of what goes, with short chunks (queues.c); and mistakes made on purpose. The
# lock-free steps are models: records.py.
#   tests/workers/versions.sh [SIZE=2] [only]      on a Mac and on Linux; only: no mistakes made on purpose. JOBS=3: so many side by side;
#   ONLY=WORDS: nothing but the mistakes with these words in their name
cd "$(dirname "$0")/../.." || exit 1
size=${1:-2}; here=$(pwd); jobs=${JOBS:-3}
ulimit -c 0
build() { # VERSIONS.c OUT FLAGS
    f="-std=gnu11 -O2 $3 -Wall -Wextra -Wno-misleading-indentation -Werror -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt"
    cc $f -DVERSIONS="\"$1\"" -o "$2" tests/workers/c/versions.c native/rt/trees.c || return 1
    for g in 2 3 4; do cc $f -DGONES=$g -DVERSIONS="\"$1\"" -o "$2-$g" tests/workers/c/queues.c native/rt/trees.c || return 1; done
}
all() { # PROGRAM SIZE [say]
    for s in $(seq "$2"); do
        for a in "-4 all 5 12" "-3 all 5 8" "-2 all 5 6" "-4 random $s 60 12 0 12000" "-4 random $s 200 100 0 3000" "-2 random $s 200 8 40 1500" "-3 random $s 200 20 0 2000" "-4 random $s 200 6 100 1000" "-4 random $s 200 40 60 100" \
            " model $s 1500 300" " model $((s + 1)) 1500 300" " model $((s + 2)) 1500 60" " model $s 400 20000 16" " steps $s 40 60" " full $s 60 5000 16" " slow $s 10000 5000" " kills $s 2 300" " holes $s 0 0 16"; do
            w=${a%% *}; { timeout 120 "$1$w" ${a#* } > "$1.out" 2>&1; } 2> /dev/null; e=$?
            [ $e = 124 ] && { echo "TIME IS UP: $a"; return 2; } # no mistake counts as found by that
            [ $e = 0 ] || { echo "$a: $(tail -1 "$1.out" | cut -c1-150) ($e)"; return 1; }
            if [ -n "$3" ]; then grep -v "VERSIONS OK\|QUEUES OK" "$1.out"; fi
        done
    done
}
if [ "$2" = one ]; then # FOLDER NUMBER: one of the mistakes
    p="$3/$4"
    if ! build "$p.c" "$p" 2> "$p.err"; then echo "DOES NOT BUILD: $(cat "$p.name")"; head -3 "$p.err"
    else
        all "$p" 2 > "$p.why"
        case $? in 0) echo "NOT FOUND: $(cat "$p.name")";; 1) echo "found: $(cat "$p.name"): $(cut -c1-140 "$p.why")";; *) echo "NOT FOUND: $(cat "$p.name"): $(cat "$p.why")";; esac
    fi
    rm -f "$p" "$p"-[234] "$p.out"; exit 0
fi
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
if [ -z "$ONLY" ]; then
(build "$here/native/rt/versions.c" "$t/san" "-O1 -fsanitize=undefined -fno-sanitize-recover" && all "$t/san" 1 > "$t/san.why" || { cat "$t/san.why"; echo "VERSIONS FAILED"; }) > "$t/first" 2>&1 &
build "$here/native/rt/versions.c" "$t/good" && all "$t/good" "$size" say || { cat "$t/good.out"; echo "VERSIONS FAILED"; exit 1; }
wait; if [ -s "$t/first" ]; then cat "$t/first"; exit 1; fi
fi
[ "$2" = only ] && { echo "VERSIONS OK"; exit 0; }
n=0; bad=0
try() { # NAME OLD NEW: a mistake that must be found
    case $1 in *"$ONLY"*) ;; *) return;; esac
    n=$((n + 1)); echo "$1" > "$t/$n.name"
    python3 - "$t/$n.c" "$2" "$3" <<'P' || { echo "for: $1"; bad=1; }
import sys
s = open("native/rt/versions.c").read(); a, b = sys.argv[2:]
if s.count(a) != 1: sys.exit(f"{s.count(a)} times: {a}")
open(sys.argv[1], "w").write(s.replace(a, b))
P
}
try "a block goes before the disk has the version that dropped it" 'if (g.until > stored) break;' 'if (g.until > stored + 1) break;'
try "only the first version of a run is held" 'held[mid].last < g->made' 'held[mid].first < g->made'
try "only the last version of a run is held" 'held[at].first < g->until' 'held[at].last < g->until'
try "the last version that has a block does not hold it" 'held[at].first < g->until' 'held[at].first + 1 < g->until'
try "a block made in the version that is held" 'held[mid].last < g->made' 'held[mid].last <= g->made'
try "what is held is not in order" '        for (; at && held[at - 1].first > from; at--) held[at] = held[at - 1];
' ''
try "of two runs only one counts where they meet" 'else if (held[i].last > held[k - 1].last) held[k - 1].last = held[i].last;' ''
try "of two runs the later one says how far they hold" 'else if (held[i].last > held[k - 1].last) held' 'else held'
try "the last version of a run does not count" 'if (to < number(b)) to = number(b);' ''
try "the number in the record that is coming counts alone" 'if (to < number(b)) to = number(b);' 'to = number(c);'
try "the number in the record that is coming counts as the first one" '            from = number(a);
' ''
try "slow ones are forgotten" 'stays ? !add(&st.slow, g) : g.block' 'stays ? false : g.block'
try "slow ones are never looked at again" 'if (!st.left && st.slow.count &&' 'if (!st.left && st.slow.count && !now &&'
try "slow ones are not looked at when there are many" ' || st.slow.bytes > st.kept + st.kept / 2 + LITTLE)' ')'
try "some slow ones stay when nobody holds anything" '(!n || held->first != st.oldest' '((n && held->first != st.oldest)'
try "a large commit is given back too slowly" ' + s->due.count / 256, seen' ', seen'
try "a chunk that is used up is given back in the same commit" 'q->first = (u64)chunk(q->first)->next, q->at = 0;' '{ const Chunk *c = chunk(q->first); q->first = (u64)c->next, q->at = 0; if (q->used == (u64)c) q->used = q->first, shared_give(c); }'
try "a chunk that is used up is given back without a note" '        shared_note((u64 *)to_write(&c->next)); // the block may be something else before this commit counts
' ''
try "chunks that are used up are lost" 'tidy(&st.due), tidy(&st.slow);' 'tidy(&st.due), st.slow.used = st.slow.first;'
try "the chunk of an empty queue is never filled anew" 'if (st.due.first == st.due.last && st.due.at == st.due.end) st.due.at = st.due.end = 0;' ''
try "it does not stop when the room for notes is used" '        if (shared_busy()) return true;
        Gone g' '        Gone g'
try "it stops for the notes and does not go on" '        if (shared_busy()) return true;
        Gone g' '        if (shared_busy()) return false;
        Gone g'
try "a full memory stays full" '    if (failed) clean(true);
' ''
try "a full memory: it does not see that somebody has left" 'i < n; i++) sum = ' 'i < 0 * n; i++) sum = '
try "a full memory: it does not see that the disk has come further" 'u64 sum = stir(1, stored);' 'u64 sum = 1;'
try "a full memory: two different states have the same number" 'u64 sum = stir(1, stored);' 'u64 sum = stored;'
try "a full memory: how far somebody holds does not count" 'stir(stir(sum, held[i].first), held[i].last)' 'stir(sum, held[i].first)'
try "a full memory: a short run makes everybody look again" 'if (from >= *stored) continue;' ''
try "a full memory: what changes on the way counts as seen" 'seen = begins || sum == seen ? sum : 0;' 'seen = begins ? sum : seen;'
try "a full memory: a death makes the next one believe that all has been looked at" 'if (!more) st.seen' 'st.seen'
try "a full memory: the slow ones are not looked at" 'more = close_up(&st.slow, &in_slow, stored, held, n) ||' 'more = (!now && close_up(&st.slow, &in_slow, stored, held, n)) ||'
try "a full memory: an earlier look at the slow ones goes on behind their end" 'st.left = in_slow.chunk == st.slow.last && in_slow.i == st.slow.end ? 0 : st.slow.count, st.kept' 'st.kept'
try "a full memory: who leaves on the way is not noticed by the next commits" 'if (begins) st.oldest' 'st.oldest'
try "a full memory: after a death half a look at the slow ones counts as a whole one" 'st.left = in_slow.chunk == st.slow.last && in_slow.i == st.slow.end ? 0 : st.slow.count' 'st.left = 0'
try "a full memory: the chunks of its lists stay" ' || st.due.used != st.due.first || st.slow.used != st.slow.first;' ';'
try "a full memory: the lists never get shorter" '        if (g != next) {
' '        if (g != next) {
            Gone *gap = to_write(g);
            shared_note((u64 *)&gap->block), gap->block = 0, q->bytes -= size;
            continue;
'
try "a full memory: a block goes before the disk has the version that dropped it" 'if (g->until > stored) break;' 'if (g->until > stored + 1) break;'
try "a full memory: it does not stop when the room for notes is used" '        if (shared_busy()) return true;
        const Gone *g' '        const Gone *g'
try "a full memory: it stops for the notes and does not go on" '        if (shared_busy()) return true;
        const Gone *g' '        if (shared_busy()) return false;
        const Gone *g'
try "a full memory: who moves into a place changes it without a note" '            shared_note((u64 *)&to->block), shared_note(&to->made), shared_note(&to->until);
' ''
try "a full memory: who moves keeps the first version of the other one" '            to->made = next->made;
' ''
try "a full memory: who moves keeps the last version of the other one" '            to->until = next->until;
' ''
try "a full memory: it goes on in the next chunk where it was in the last one" '(u64)chunk(p->chunk)->next, 0}' '(u64)chunk(p->chunk)->next, 1}'
try "a hole is not noted" 'if (!shared_note((u64 *)to_write(&g->block))) return false;' ''
try "a hole still counts with its block" 'q->bytes -= shared_size(g->block);' 'q->bytes -= 0 * shared_size(g->block);'
try "no memory for a row is not noticed" '    failed |= !p;
    if (p) *p = now;' '    if (p) *p = now;'
try "a new block does not say who has made it" '    if (p) *p = now;
' ''
try "the lists are not noted" 'if (!shared_note(&to[i])) failed = true;' ''
try "the lists change after the version is published" '    settle();
    shared_done();
    clean' '    settle();
    shared_done();
    area->state.due.count++;
    clean'
try "after a death nothing follows" 'void versions_repair(void) {
    settle();' 'void versions_repair(void) {'
try "what follows is done too early" '    settle();
    shared_done();
    clean' '    area->before = newest();
    shared_step();
    settle();
    shared_done();
    clean'
try "the version before is not forgotten when it is given back" '    area->before = v;
}' '}'
try "a version without a line waits for the next one" '    else walk(0);
' ''
try "who syncs moves on whatever he finds" '<= disk) atomic' '<= disk || h) atomic'
try "who syncs stops at a record that is something else by now" 'else if (atomic_load_explicit(&area->stored, memory_order_acquire) == v) return;' 'else return;'
try "the old record of a version is lost" 'if (!w || !commit_drop(v, v->no)) {' 'if (!w) {'
try "the old part is lost" '(was && !commit_drop(was, *was))' '(was && !*was)'
try "what was made in this commit waits like the others" 'made == now ? shared_give(block) : add' 'made > now ? shared_give(block) : add'
try "no memory in the middle is not noticed" 'failed |= !good;' ''
try "stepping back: what lives again stays in the queue" 'if (g->block && g->block != stored' 'if (0 && g->block && g->block != stored'
try "stepping back: the record of the stored version is lost" ' && g->block != stored' ''
try "stepping back: what is newer is lost" '        newer(&s, (i64)i, part, since, arg);
' '        (void)newer, (void)arg;
'
try "stepping back: the newer part itself is lost" '        commit_drop(part, *part);
' ''
try "stepping back: one version too few" 'u64 since = b->no + 1;' 'u64 since = b->no + 2;'
try "stepping back: it does not count as stored" 'if (v->back) atomic' 'if (0 && v->back) atomic'
try "stepping back: the next version counts as stored, too" 'w->no = now, w->back = 0;' 'w->no = now;'
try "stepping back: only the last range is known" 'was->r[first].to < waits) first++;' 'was->r[first].to < waits + 1000) first++;'
try "stepping back: the old ranges are never forgotten" 'was->r[first].to < waits) first++;' 'was->r[first].to < waits * 0) first++;'
try "stepping back: a version that has stepped back is lost itself" 'l->r[count - first].from = since,' 'l->r[count - first].from = b->back ? b->no : since,'
try "stepping back: a range ends too early" 'l->r[count - first].to = v->no;' 'l->r[count - first].to = v->no - 1;'
try "stepping back: the journal does not go back" 'w->end = b->end, w->back' 'w->back'
try "stepping back: the disk counts further than it got" '    atomic_store_explicit(&area->disk, b->end, memory_order_release); // the' '    // the'
try "stepping back: the old list of ranges is lost" '(was && !commit_drop(was, was->made))) {
        commit_undo();' '(was && !was->made)) {
        commit_undo();'
seq "$n" | xargs -P "$jobs" -n 1 sh "$here/tests/workers/versions.sh" "$size" one "$t" > "$t/found"
sort "$t/found"; [ $bad = 0 ] && [ "$(grep -c "^found: " "$t/found")" = "$n" ] && echo "VERSIONS OK, ALL $n FOUND" || { echo "VERSIONS FAILED"; exit 1; }
