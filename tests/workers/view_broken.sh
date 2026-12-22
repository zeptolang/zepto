#!/bin/sh
# view_broken.sh ZC [NAME]    in the container: can the tests of the shared tables (native/rt/view.c) fail at all? Builds the runtime of view.sh with
# one mistake at a time, and runs ../memory/model.py, the same without memory now and then (--hurt), and the failing disk of server.py.
zc=$(realpath "$1"); only=$2; cd "$(dirname "$0")/../.." || exit 1
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; bad=0; export ZEPTO_WORKERS=1; ulimit -c 0
model() { "$zc" build tests/memory/model -o "$t/model" --rt "$1" --tls native/rt/tls_arm64.elf || exit 1; }
runs() { # RUNTIME: true if nothing is found
    model "$1"
    for a in "0 1-2" "25 3-4"; do STRESS=${a% *} timeout 100 python3 tests/memory/model.py "$t/model" --seeds "${a#* }" --steps 400 --wait 30 --port 8750 --dir "$t" > "$t/out" 2>&1 || return 1; done
    HURT=100 timeout 150 python3 tests/memory/model.py "$t/model" --seeds 1-4 --steps 200 --wait 30 --port 8750 --dir "$t" --hurt > "$t/out" 2>&1 || return 1
    HURT=45 timeout 150 python3 tests/memory/model.py "$t/model" --seeds 21-24 --steps 60 --wait 30 --port 8750 --dir "$t" --hurt > "$t/out" 2>&1 || return 1
    for a in failing once twice; do timeout 100 python3 tests/workers/server.py "$zc" "$1" "$1" --only $a --rounds 1 > "$t/out" 2>&1 || return 1; done
}
try() { # NAME FILE OLD NEW
    [ -z "$only" ] || [ "$only" = "$1" ] || return 0
    rm -rf "$t/rt"; mkdir "$t/rt" && cp native/rt/*.c native/rt/*.h native/rt/build.sh native/rt/tls_arm64.elf "$t/rt" || exit 1
    python3 - "$t/rt/$2" "$3" "$4" <<'PY' || exit 1
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, (a, s.count(a)); open(p, "w").write(s.replace(a, b))
PY
    RT="$t/rt" sh tests/workers/view.sh rt "$t/rt/check.elf" > "$t/build" 2>&1 || { echo "DOES NOT BUILD: $1"; tail -5 "$t/build"; bad=1; return; }
    if runs "$t/rt/check.elf"; then echo "NOT CAUGHT: $1"; bad=1; else echo "caught: $1: $(grep -a -m1 "VIEW:\|FOUND\|FAILED:\|broken" "$t/out" | cut -c1-150)"; fi
}
mkdir "$t/good" && sh tests/workers/view.sh rt "$t/good/check.elf" > /dev/null && cp native/rt/tls_arm64.elf "$t/good" && runs "$t/good/check.elf" && echo "without a mistake: ok" || { echo "FAILS WITHOUT A MISTAKE"; tail -5 "$t/out"; exit 1; }
try "an own row does not wait for the collector" view.c 'view_remember(t, r), view_loosen(t, r);' 'view_remember(t, r);'
try "an own row is not remembered" view.c 'view_remember(t, r), view_loosen(t, r);' 'view_loosen(t, r);'
try "own rows that nobody has any more are not forgotten" view.c 'view_forget(t, gone[k]);' '(void)gone;'
try "own rows are forgotten that somebody still has" view.c 'store_dying(r - ROW_HEAD)' '(store_dying(r - ROW_HEAD) || (r[0] & 1))'
try "a row that was dropped is lost" view.c 'return !old || commit_drop(old - ROW_AT, old[-ROW_AT]);' 'return true;'
try "a row does not say which version has made it" view.c 'commit_drop(old - ROW_AT, old[-ROW_AT])' 'commit_drop(old - ROW_AT, w->no - 1)'
try "the old value stays in the index" view.c 'if (old) index_cut_in(s, &x, old[c], new ? new : old);' ''
try "a deleted row stays in the index" view.c 'if (old) index_cut_in(s, &x, old[c], new ? new : old);' 'if (old && new) index_cut_in(s, &x, old[c], new);'
try "the number of rows is not stored" view.c 'p->n = t->n, p->last = t->last;' 'p->last = t->last;'
try "the last id is not stored" view.c 'p->n = t->n, p->last = t->last;' 'p->n = t->n;'
try "after the start the last id is another one" view.c '        p->last = t->last;
' ''
try "the view stays as it was before the commit" view.c 'if (!t->v.touched && t->v.part == p) continue;' 'if (!t->v.touched) continue;'
try "a table that was touched in vain is not looked at" table.c '    t->v.touched = true; // also if it comes to nothing
' ''
try "a change does not touch the table" table.c '    k->t->v.touched = true;
' ''
try "who has an index of a view keeps it when the version has none" view.c 'if (t->index[c] && !p->by[c].there) store_free(t->index[c]), t->index[c] = 0;' ''
try "an index that was built is not in the view" view.c '    at = version_forward(RUNS); // the' '    version_forward(RUNS); // the'
try "an index that was built does not know the changes of the transaction" view.c 'if (k->t != t) continue;' 'if (k->t == t) continue;'
try "an index that was built: a deleted row is still in it" view.c 'if (old) index_cut(x, old[c], k->deleted ? old : k->r);' 'if (old && !k->deleted) index_cut(x, old[c], k->r);'
try "a row that is changed is not in the view" table.c '        ids_set(&k->t->rows, (i64)k->r[0], k->r); // who looks' '        // who looks'
try "a row that is changed goes on waiting" table.c '        if (!REC(k->r)) view_hold(k->t, k->r);
' ''
try "a row that was changed does not wait again" table.c '        if (view_on && !k->deleted) view_loosen(t, r);
' ''
try "a row that was undone does not wait again" table.c '        if (view_on) view_loosen(t, r);
    }
    for' '    }
    for'
try "a row that was deleted is still remembered" table.c '            if (view_on) view_forget(t, k->id);
        }' '        }'
try "a row that was added in vain is still remembered" table.c '            if (view_on) view_forget(t, k->id);
            else if' '            if (view_on) {}
            else if'
try "the program gets shared rows out of all()" table.c 'for (i64 i = 0; view_on && i < l->len; i++) r[i] = own(t, r[i]);' '(void)t, (void)r;'
try "a commit without memory goes on" view.c 'if (ok && commit_sound()) return w;' 'if (commit_sound() || !ok) return w;'
try "a view that is of no use is committed" view.c 'Version *w = view_lame ? 0 : commit_begin(&s);' 'Version *w = commit_begin(&s);'
try "a view that is of no use is looked at when a row is checked" table.c '    if (view_lame) return (Wrong){.what = NO_MEMORY};
' ''
try "a change begins without memory for the view" table.c '!change_room() || !view_ready() ||' '!change_room() ||'
try "a line that was refused counts" table.c '        if (w) commit_undo();
' '        if (w) commit_publish(w);
'
try "a version does not know its line" table.c 'if (w) w->end = (u64)no, commit_publish(w);' 'if (w) commit_publish(w);'
try "nobody hears of the disk" table.c '    if (view_on && no >= 0) view_synced(no);
' ''
try "after a failing disk the own rows stay" view.c '    forget_all();
    view_reset();' '    view_reset();'
try "after a failing disk the view stays" view.c '    forget_all();
    view_reset();' '    forget_all();'
try "after a failing disk lost rows are forgotten" view.c 'if (*b >= *(u64 *)arg) commit_drop(b, *b);' '(void)b, (void)arg;'
[ $bad = 0 ] && echo "ALL CAUGHT" || echo "SOME NOT CAUGHT"; exit $bad
