#!/bin/sh
# view_broken.sh ZC [NAME]    in the container: can the tests of the shared tables (native/rt/view.c) fail at all? Builds the runtime of view.sh with
# one mistake at a time, JOBS=3 side by side, and runs same.py, ../memory/model.py, the failing disk of server.py, and the model with memory that
# fails at every place (--each). When a time limit ends a run, or a port was taken, nothing has been found. NAME: only the mistakes with these words in their name.
zc=$(realpath "$1"); only=$2; cd "$(dirname "$0")/../.." || exit 1
here=$(pwd); export ZEPTO_WORKERS=1; ulimit -c 0
limits() { # FOLDER PORT: the memory limit, with the runtime as it is: the other one collects so often that this shows little
    "$zc" build tests/memory/limit -o "$1/limit" --rt "$1/plain.elf" --tls native/rt/tls_arm64.elf || exit 1
    for a in fill holes; do timeout 400 python3 tests/memory/limit.py "$1/limit" --port "$2" --dir "$1" --only $a > "$1/out" 2>&1 || return $?; done
}
runs() { # RUNTIME FOLDER PORT: 0: nothing is found; 1: something is; 124: the time was up
    timeout 300 python3 tests/workers/same.py "$zc" "$1" --seeds 1-4 --jobs 1 > "$2/out" 2>&1 || return $?
    timeout 300 python3 tests/workers/same.py "$zc" "$2/plain.elf" --only moving --jobs 1 > "$2/out" 2>&1 || return $? # the other runtime collects so often that this shows nothing
    "$zc" build tests/memory/model -o "$2/model" --rt "$1" --tls native/rt/tls_arm64.elf || exit 1
    for a in "0 1-2" "25 3-4"; do STRESS=${a% *} timeout 300 python3 tests/memory/model.py "$2/model" --seeds "${a#* }" --steps 400 --wait 30 --port "$3" --dir "$2" > "$2/out" 2>&1 || return $?; done
    for a in failing once twice; do timeout 150 python3 tests/workers/server.py "$zc" "$1" "$1" --only $a --rounds 1 > "$2/out" 2>&1 || return $?; done
    timeout 900 python3 tests/memory/model.py "$2/model" --seeds 1-3 --steps 14 --wait 30 --port "$3" --dir "$2" --each > "$2/out" 2>&1
}
if [ "$2" = one ]; then # FOLDER NUMBER: one of the mistakes
    d="$3/$4"; name=$(cat "$d/name")
    RT="$d/rt" sh tests/workers/view.sh rt "$d/check.elf" > "$d/build" 2>&1 || { echo "DOES NOT BUILD: $name: $(grep -m1 error "$d/build" | cut -c1-150)"; exit 0; }
    HOOKS="$d/plain.elf" sh "$d/rt/build.sh" > "$d/build" 2>&1 || { echo "DOES NOT BUILD: $name"; exit 0; }
    cp native/rt/tls_arm64.elf "$d"; p=$((8000 + 20 * $4))
    case $name in "the limit: "*) limits "$d" $p; r=$? ;; *) runs "$d/check.elf" "$d" $p; r=$? ;; esac
    grep -a "FAILED:\|DIFFERENT:" "$d/out" | grep -q "\(does not start\|server ended\).*address already in use" && r=port
    case $r in 0) echo "NOT CAUGHT: $name" ;; port) echo "NO RESULT, another program had the port: $name" ;; 124) echo "TIME IS UP: $name" ;; *) echo "caught: $name: $(grep -a -m1 "VIEW:\|FOUND\|FAILED:\|DIFFERENT:" "$d/out" | cut -c1-150)" ;; esac
    rm -rf "$d/rt" "$d/check.elf" "$d/model"; exit 0
fi
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; bad=0; n=0
try() { # NAME FILE OLD NEW
    case $1 in *"$only"*) ;; *) return 0 ;; esac
    n=$((n + 1)); mkdir -p "$t/$n/rt"; echo "$1" > "$t/$n/name"; cp native/rt/*.c native/rt/*.h native/rt/build.sh native/rt/tls_arm64.elf "$t/$n/rt" || exit 1
    python3 - "$t/$n/rt/$2" "$3" "$4" <<'PY' || { echo "for: $1"; bad=1; }
import sys
p, a, b = sys.argv[1:]; s = open(p).read()
if s.count(a) != 1: sys.exit(f"{s.count(a)} times: {a}")
open(p, "w").write(s.replace(a, b))
PY
}
if [ -z "$only" ]; then
    mkdir "$t/good" && sh tests/workers/view.sh rt "$t/good/check.elf" > /dev/null && HOOKS="$t/good/plain.elf" sh native/rt/build.sh > /dev/null && cp native/rt/tls_arm64.elf "$t/good" && runs "$t/good/check.elf" "$t/good" 8000 && echo "without a mistake: ok" || { echo "FAILS WITHOUT A MISTAKE"; tail -5 "$t/good/out"; exit 1; }
fi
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
try "after the start the last id is another one" view.c '        if (p) p->last = t->last;
' ''
try "the view stays as it was before the commit" view.c 'if (!t->v.touched && t->v.part == p) continue;' 'if (!t->v.touched) continue;'
try "a table that was touched in vain is not looked at" table.c '    t->v.touched = true; // also if it comes to nothing
' ''
try "a change does not touch the table" table.c '    k->t->v.touched = true;
' ''
try "who has an index of a view keeps it when the version has none" view.c 'if (t->index[c] && !p->by[c].there) store_free(t->index[c]), t->index[c] = 0;' ''
try "an index that was built is not in the view" view.c '    at = version_forward(RUNS); // the' '    version_forward(RUNS); // the'
try "an index that was built does not know the changes of the transaction" view.c 'if (k->t != t || (come && k->deleted)) continue;' 'if (k->t == t || (come && k->deleted)) continue;'
try "an index that was built: a deleted row is still in it" view.c 'if (!come && old) index_cut(x, old[c], old);' 'if (!come && old && !k->deleted) index_cut(x, old[c], old);'
try "an index that was built: the new values come before the old ones go" view.c 'for (i64 come = 0; come < 2; come++)' 'for (i64 come = 1; come >= 0; come--)'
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
try "a line that was refused counts" table.c '        if (w) commit_undo();
' '        if (w) commit_publish(w);
'
try "a version does not know its line" table.c 'if (w) w->end = (u64)no, commit_publish(w);' 'if (w) commit_publish(w);'
try "nobody hears of the disk" table.c '    if (view_on && no >= 0) view_synced(no);
' ''
try "after a failing disk the own rows stay" view.c '    forget_all();
    view_reset();' '    (void)forget_all;
    view_reset();'
try "after a failing disk the view stays" view.c '    forget_all();
    view_reset();' '    forget_all();'
try "after a failing disk lost rows are forgotten" view.c 'if (*b >= *(u64 *)arg) commit_drop(b, *b);' '(void)b, (void)arg;'
try "after a failing disk the view goes back to where it was heard of last" table.c '    view_synced(stored); // it may' '    (void)stored; // it may'
try "the rows that were read at the start are not own ones" view.c '            view_remember(t, moved[k]), view_loosen' '            view_loosen'
try "nothing is collected while the rows move" view.c 'if (shared_held() - seen >= gap) rt_gc(), store_release(), seen = shared_held();' ''
try "the rows that have moved stay where they were" view.c '            byid_set(space_here(), &t->rows, id, 0), byid_trim(space_here(), &t->rows, id);
' '            if (k < n - 1) byid_set(space_here(), &t->rows, id, 0);
'
try "a round of the start that finds no room is not made again" view.c 'if (less > 64) return false;' 'return false;'
try "a collection does not forget own rows while they move" view.c 'if (!view_on && !moving) return;' 'if (!view_on) return;'
try "a route that only reads writes into the maps of shared rows" table.c 'if (view_direct && !t->v.maps) return r;' 'if (view_direct) return r;'
try "the text of an answer that waits stays in the shared row" web.c 'a->kind = lasting(a->kind), a->body = lasting(a->body);' 'a->kind = lasting(a->kind);'
try "the type of an answer that waits stays in the shared row" web.c 'a->kind = lasting(a->kind), a->body = lasting(a->body);' 'a->body = lasting(a->body);'
try "the headers of an answer that waits stay in the shared row" web.c '(u64)lasting((Str *)map_val(a->headers, j))' '(u64)map_val(a->headers, j)'
try "the limit: tables that grow go on to its end" view.c 'if (part < end) shared_most(part);' ''
try "the limit: tables that get smaller stop where growing ones do" view.c 'if (w || part >= end || grows(changes)) return w;' 'if (w || part >= end || !grows(changes)) return w;'
try "the limit: no few pages more while there are holes" view.c '(store_shared_free > rt_limit / 32 ? rt_limit / 32 : 0)' '0'
try "the limit: what has moved last at the start stays" view.c '        memset(moved, 0, sizeof moved[0] * (u64)n); // the' '        // the'
try "the limit: the copies of a request that is over do not count as garbage" table.c 'view_reset(), rt_gc_owe(store_grown());' 'view_reset();'
try "the limit: the start does not say how full the tables are" journal.c '    if (jproc_wanted()) say_full(path); // what' '    // what'
try "after serve() a change is no version" table.c 'if (!tx.first || (!line && !view_on)) {' 'if (!tx.first || !line) {'
try "after serve() the versions wait for the disk" table.c '    if (!line) view_synced(no); // no' '    // no'
try "after a loss the first line still counts" journal.c 'journal.lost_from + journal.header, journal.header = 0;' 'journal.lost_from;'
try "after a loss the attempt that failed still counts" journal.c '    journal.tried = 0;
    i64 back' '    i64 back'
try "the lines of the new file count before it has its place" journal.c '    r = sys_rename(cpath(o.path), cpath(path));' '    journal.lines = 1 + program->ntables + rows_in_tables(), r = sys_rename(cpath(o.path), cpath(path));'
try "a second folder is read while the view is on" table.c '    view_on = false;
' ''
try "the versions for a second folder do not hear what is stored" view.c 'versions_synced(SYNCS, (u64)(told = stored));' 'view_synced(stored);'
try "what was changed after serve() is written into the next folder" table.c '    tx_commit(); // what the program' '    // what the program'
try "a serve() that failed leaves its folder open" journal.c '    data_close(); // a serve() that' '    // a serve() that'
try "a serve() that is refused closes the folder that is open" journal.c '    tables_opened();
' '    data_close(), tables_opened();
'
try "what main has changed after serve() waits for the next disk" journal.c '    journal.done = journal.given = journal.seq, journal.moved' '    journal.moved'
try "the lines of the folder before count for one without a file" journal.c 'journal.done = journal.given = journal.seq, journal.moved = false;' 'journal.done = journal.given = journal.seq;'
try "the journal process takes lines for a folder without a file" jproc.c '    P.pid = 0, P.file = 0;' '    P.pid = 0;'
try "a folder without a file is as good as none" journal.c '        if (journal.fd < 0) journal.open = true;' '        '
seq "$n" | xargs -P "${JOBS:-3}" -n 1 sh "$here/tests/workers/view_broken.sh" "$zc" one "$t" > "$t/found"
sort "$t/found"; [ $bad = 0 ] && [ "$(grep -c "^caught: " "$t/found")" = "$n" ] && echo "ALL $n CAUGHT" || { echo "SOME NOT CAUGHT"; exit 1; }
