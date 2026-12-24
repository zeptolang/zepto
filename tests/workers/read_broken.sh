#!/bin/sh
# read_broken.sh ZC [NAME]    in the container: can the tests of several processes (native/rt/workers.c, webwork.h) fail at all? Builds the runtime with
# one mistake at a time, JOBS=3 side by side, and runs the test that must see it, with four processes. NAME: only the mistakes with these words. PART=2/3: only the second third of them.
zc=$(realpath "$1"); only=$2; cd "$(dirname "$0")/../.." || exit 1; ulimit -c 0; PART=${PART:-1/1}
if [ "$2" = one ]; then
    d="$3/$4"; name=$(cat "$d/name"); test=$(cat "$d/test")
    sh "$d/rt/build.sh" > "$d/build" 2>&1 && HOOKS="$d/test.elf" sh "$d/rt/build.sh" > "$d/build" 2>&1 || { echo "DOES NOT BUILD: $name: $(grep -m1 error "$d/build" | cut -c1-150)"; exit 0; }
    case $test in
        walks) timeout 400 python3 tests/workers/walks.py "$zc" "$d/test.elf" --workers 4 --jobs 1 --seeds 1-24 > "$d/out" 2>&1; r=$? ;;
        same*) timeout 300 python3 tests/workers/same.py "$zc" "$d/test.elf" --workers 4 --first --jobs 1 --seeds 1-4 --only "${test#same }" > "$d/out" 2>&1; r=$? ;;
        *) timeout 200 python3 tests/workers/server.py "$zc" "$d/rt/rt_arm64.elf" "$d/test.elf" --workers 4 --rounds 3 --only "$test" > "$d/out" 2>&1; r=$? ;;
    esac
    case $r in 0) echo "NOT CAUGHT: $name" ;; 124) grep -aq "FAILED:\|DIFFERENT:" "$d/out" && echo "caught: $name, and then it hung: $(grep -a -m1 "FAILED:\|DIFFERENT:" "$d/out" | cut -c1-150)" || echo "TIME IS UP: $name" ;; *) echo "caught: $name: $(grep -a -m1 "FAILED:\|DIFFERENT:" "$d/out" | cut -c1-170)" ;; esac
    rm -rf "$d/rt" "$d/test.elf"; exit 0
fi
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; n=0; bad=0
try() { # NAME TEST FILE OLD NEW
    case $1 in *"$only"*) ;; *) return 0 ;; esac
    all=$((${all:-0} + 1)); [ $((all % ${PART#*/})) = $((${PART%/*} % ${PART#*/})) ] || return 0
    n=$((n + 1)); mkdir -p "$t/$n/rt"; printf %s "$1" > "$t/$n/name"; printf %s "$2" > "$t/$n/test"; cp native/rt/*.c native/rt/*.h native/rt/build.sh native/rt/tls_arm64.elf "$t/$n/rt" || exit 1
    python3 - "$t/$n/rt/$3" "$4" "$5" <<'PY' || { echo "NO SUCH PLACE: $1"; bad=1; }
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, (a, s.count(a)); open(p, "w").write(s.replace(a, b))
PY
}
try "a reader shows what is not on the disk yet" order view.c 'at = version_hold(reader, false);' 'at = version_hold(reader, true);'
try "a reader goes on with the version of its first request" in_turn view.c '    at = version_hold(reader, false);
' '    if (seen) return;
    at = version_hold(reader, false);
'
try "a reader holds its version between the requests" held web.c 'if (worker_me) view_leave();' ''
try "a reader does not hold what it reads" slow_holds view.c '    at = version_hold(reader, false);
' '    at = version_hold(reader, false), version_leave(reader);
'
try "what a dead reader held is not taken back" held workers.c '    reader_gone(i);
    if (stops) return;' '    if (stops) return;'
try "without the template nobody takes it back" held workers.c 'if (peers[i].fd < 0) reader_gone(i), jproc_ends(i, 0);' 'if (peers[i].fd < 0) jproc_ends(i, 0);'
try "each process has its own hashes" tokens map.c '    if (!seed[1]) make_seed();
    return hash_value(d, v);' '    extern i64 worker_me;
    static bool own;
    if (!seed[1] || (worker_me && !own)) own = worker_me != 0, make_seed();
    return hash_value(d, v);'
try "what has been read of the next request is lost" in_turn webwork.h '.n = c->in.n - c->at' '.n = 0'
try "a connection leaves before its answers are written" in_turn web.c 'if (open && c->pass && !c->out.n)' 'if (open && c->pass)'
try "a request that a reader has left is not read again" clocks web.c '        c->at = before.at, c->served' '        c->served'
try "a reader goes on with a route that only main can do" clocks webwork.h '    coro_cur->left = coro_cur->not_here = true,' '    coro_cur->left = true,'
try "main gives back what a reader could not do" clocks webwork.h '    if (c->must) { // a reader' '    if (0) { // a reader'
try "a request that changes something runs in a reader" in_turn webwork.h 'bool reads = r && (r->d->reads & ROUTE_READS) && !body;' 'bool reads = r != 0;'
try "readers go on without main" main_killed workers.c 'kill_it(slots[i].pid), jproc_ends(i, 0);' 'jproc_ends(i, 0);'
try "readers keep the lock and the journal process" main_killed webwork.h '    if (rt_data_not_mine) rt_data_not_mine();
' ''
try "what comes together with the first message is not looked at" first_ones web.c '    if (worker_me) on_peer(0, false); // what has' '    // what has'
try "no reader takes the place of a dead one" readers_killed workers.c 'if (!slots[i].pid && !stops && now >= slots[i].next' 'if (!slots[i].pid && !stops && !slots[i].born && now >= slots[i].next'
try "main does not hear of the new reader" readers_killed workers.c '    send_some(main_fd, (const u8 *)&m, sizeof m, 0, 0, pair[0]); //' '    if (!s->quick) send_some(main_fd, (const u8 *)&m, sizeof m, 0, 0, pair[0]); //'
try "a stop does not wait for readers" stop_slow web.c '(worker_me ? !peer_has_all(0) : workers_left())' '(worker_me && !peer_has_all(0))'
try "a loop that was left stays on the list when its place in the frame comes again" left_early table.c 'if (l->at == at || (in_stack' 'if ((at && in_stack'
try "a loop that was left stays on the list when its frame is gone" left_early table.c '(in_stack(l->at) && (const void *)l->at < here)' '(!here && in_stack(l->at))'
try "the loop of a route that waits counts as one that was left" left_early table.c '(in_stack(l->at) && (const void *)l->at < here)' '(!in_stack(l->at) || (const void *)l->at < here)'
try "a stop waits for a reader as long as it takes" stop_slow workers.c 'kill_it(slots[i].pid), jproc_ends(i, 0);' 'if (slots[i].pid) sys_call(260, 7, slots[i].pid, 0, 0, 0, 0, 0);'
try "readers do not hear of a stop" stop_slow webwork.h '        else if (m.kind == MSG_STOP) stop_serving();
' ''
# On Linux only: a Mac keeps them open until the other side has them, and closes them elsewhere.
try "descriptors stay open after they were sent" in_turn workers.c '    if (fd >= 0 && rt_os == 0) sys_close(fd);
    else if (fd >= 0) fds_add(&q->sent, fd);' '    if (fd >= 0 && rt_os != 0) fds_add(&q->sent, fd);'
try "the second service has the readers of the first" serve_twice web.c '    if (workers_n) workers_end();
' ''
try "main does not say what it has told" clocks workers.c 'if (!worker_me) return SET_ALL(words[0].told, least);' 'if (!worker_me) return clock_done();'
try "a version does not say when it was published" clocks workers.c '    return now < least ? now : least;' '    return now ? least : 0;'
try "a reader tells every time" clocks workers.c '    if (most > least || first > told || first > view_latest()) only_in_main();' '    (void)told;'
try "a reader looks only at what main tells now" clocks workers.c 'first > told || first > view_latest()' 'first > told'
try "a reader tells times that have no moment in common" clocks workers.c 'most > least || ' ''
try "a reader without memory refuses the request itself" limited gc.c 'if (rt_not_here && !saying) since_gc = rt_limit, rt_not_here(true);' ';'
try "readers do not hear that main needs memory" asked workers.c '{} // recvfrom, MSG_DONTWAIT
    memory_next();' '{}'
try "what the others hold does not count" together workers.c '    rt_held += others;
' '    others = 0;
'
try "an answer that waits keeps the memory of its request" limited web.c '                rt_arena_end(arena), arena = -1;
' ''
try "main never asks the others for room" asked workers.c 'if (!workers_n || giving || main_first()) return false;' 'if (!workers_n || giving || main_first() || !worker_me) return false;'
try "a reader never asks the others for room" main_gives workers.c 'if (!workers_n || giving || main_first()) return false;' 'if (!workers_n || giving || main_first() || worker_me) return false;'
try "main does not hear that a reader needs memory" main_gives workers.c 'if (GET(words[worker_me].gave) >= no) return;' 'if (GET(words[worker_me].gave) >= no || !worker_me) return;'
try "a route that found no room goes to a reader again and again" limited webwork.h 'return r->large && rt_held + rt_limit_one > rt_limit && rt_now() < r->large;' 'return r->large && false;'
try "requests take more than they use when the tables are full" streams_hold gc.c 'return store_shared && rt_held > rt_limit_grow;' 'return false;'
try "what full tables had is never given back" emptied view.c 'shared_shrink(rt_limit / 32), count();' 'count();'
try "the pool keeps the address of a stack that is in use" limited web.c '        stack_pool[pool_n].base = 0; // when' '        // when'
try "main hears signals only after the fork" first_ones web.c '    sigs(); // before the fork: clients can already connect, and who does may also stop the service
    workers_start(beside_main);' '    workers_start(beside_main);
    if (!worker_me) sigs();'
try "a read without memory for its answer loses the connection" large_waits web.c 'if (msg && !view_direct) fail(msg);' 'if (msg) fail(msg);'
try "the stop: a reader ends before main has all that it has read" stop_behind web.c '(worker_me ? !peer_has_all(0) : workers_left())' '(!worker_me && workers_left())'
try "the stop: main closes the connections that readers give it" stop_behind webwork.h 'c->reading = c->body_wait = true;' ';'
try "nobody ends the readers when their template is dead" template_first workers.c 'kill_it(GET(words[i].pid)); // the template' '; // the template'
try "the journal process lets them live on after main" template_first jproc.c 'kill_it(get(&J->ends[i]));' ';'
try "main waits for readers that are dead to take a connection" template_first workers.c 'SET(words[i].conns, 1 << 30); // nobody' 'SET(words[i].conns, 0); // nobody'
# Certain on Linux only: a Mac lets a stopped process finish the poll() that it is in, and that sees the end of main alone.
try "the log tells of readers that end with main" template_first workers.c '        if (f[0].revents) { // first' '        for (i64 i = 1; i < workers_n; i++) if (f[i].revents && slots[i].pid) reader_ended(i, stops);
        if (f[0].revents) { // first'
try "a reader writes to the log at once" logged core.c 'if (!rt_err_keeps || !rt_err_keeps(s->p, s->len)) write_all' 'write_all'
try "what a run has written that is thrown away goes to the log" logged webwork.h '    said.n = 0;' ''
try "the error stands before what the route has written" logged web.c '    run_ended();
    return failed_as(co, q, msg);' '    Answer *err = failed_as(co, q, msg);
    run_ended();
    return err;'
try "the day follows no rule" days misc.c '    clock_told(from * 1000, (from + len) * 1000 - 1);' '    (void)from, (void)len;'
try "the journal process hears of a reader only when the template is dead" template_first workers.c 'SET(words[i].pid, pid), jproc_ends(i, pid); // before' 'SET(words[i].pid, pid); // before'
# Here the template is the last one to be ended, so that it takes the numbers away while the journal process reads them. As it is, it is the first one, and hardly anybody would see this.
try "the number of a process is read twice" template_first jproc.c 'kill_it(get(&J->ends[i]));' '{
                        i64 k = (i + 1) % WORKERS_MOST;
                        if (get(&J->ends[k])) sys_call(101, 0, (i64)(i64[2]){0, 1000000}, 0, 0, 0, 0, 0), sys_call(129, 37, get(&J->ends[k]), 9, 0, 0, 0, 0);
                    }'
try "a migrate may call serve() with several processes" service_inside journal.c 'if (tables_migrating && workers_wanted())' 'if (0)'
try "main waits without end for a stopped template" template_first workers.c 'if (rt_now() > until) kill_it' 'if (until < 0) kill_it'
try "nobody ends a stopped template after kill -9 of main" template_first workers.c 'jproc_ends(0, pid);' '(void)pid;'
# On Linux only: a Mac says how a child has ended also when SIGCHLD is ignored.
try "who starts the program does not want to hear of its children" template_first workers.c 'signal_does(rt_os == 0 ? 17 : 20, 0);' ';'
try "nobody sees what another one is about to take" together workers.c 'SET(words[worker_me].held, rt_held + more);' 'SET(words[worker_me].held, rt_held + 0 * more);'
try "a route without room is never tried again in a reader" short_once webwork.h ' && rt_now() < r->large;' ';'
try "short requests wait behind long ones" main_is_free workers.c 'if (runs && !is_long) continue;' ';'
try "main runs a long route itself when nothing else is there" main_is_free webwork.h 'bool is_long = reads && workers_long(r - routes);' 'bool is_long = false;'
try "main waits for busy readers at each request that is refused" refused_changes workers.c 'if (from >= patient) patient =' 'if (false) patient ='
try "only main rings, so nobody hears a reader while main works" main_hears_nothing workers.c '    for (i64 k = 0; k < n; k++) net_send(' '    for (i64 k = 0; k < n && !worker_me; k++) net_send('
try "who rings waits until somebody listens" refused_changes workers.c ', never_wait(b[1]);' ';'
try "a route is kept from the readers after one that had no room" short_once web.c 'if (r->lacked && now - r->lacked < second) r->large' 'r->large'
try "a number of workers that is none" settings jproc.c ": WORKERS_MOST + 1;" ": n;"
try "a short wait shortens the time that a long one has set" stands_still workers.c 'if (from >= patient) patient =' 'patient ='
try "a reader keeps the lines on their way to the file" reader_writes workers.c 'jproc_let_go(); // the lines' '; // the lines'
try "what was printed is lost when the number of workers is wrong" settings jproc.c 'flushOut();
            rt_err_str' 'rt_err_str'
try "main asks only once" asks_again workers.c '(r = same_runs(runs)) >= 0' '(r = same_runs(runs)) > 1'
try "the next piece of a large request does not get what the others still hold" large_bodies web.c 'if (rt_others && found) not_before = 0;' ';'
try "a recording that has stopped does not count any more" recording_stops jproc.c 'if (rec_on) return wanted = 0;' 'if (rec_on) return 0;'
try "a loop does not get the rows that were deleted on its way" "same loops" table.c 'if (!r && l->gone) r = l->gone[l->next];' ';'
try "a loop does not get what goes with a deleted row" "same loops" table.c 'view_on && ok && k; k = k->also) ok = leave' 'view_on && ok && k; k = 0) ok = leave'
try "the table forgets a loop that goes on" "same loops" view.c 'if (store_dying(l)) *p' 'if (true) *p'
try "the table knows a loop that is dead" "same loops" view.c 'if (store_dying(l)) *p' 'if (false) *p'
try "a loop gets only the first one that was deleted" "same loops" table.c 'if (!l->gone) {' 'if (l->gone) return true;
        if (!l->gone) {'
try "a deleted row still belongs to the transaction that is over" "same loops" table.c 'REC(r) = 0, view_loosen(t, r);' 'view_loosen(t, r);'
try "a slice of a table gives the shared rows themselves" "same loops" table.c 'return all_own(t, listSlice(' 'return (listSlice('
try "a loop copies all rows at once" old_ones_go table.c 'part->len < PART) {' 'true) {'
try "each deleted row keeps its copy until the end" old_ones_go table.c 'if (view_on && k->old == r) {' 'if (0) {'
try "who keeps all rows hears nothing of the copies" old_ones_go view.c 'n >= 1000' 'false'
try "without an index: a row that goes already is not known by its shared one" walks table.c '    return own ? own : r;' '    return own ? r : r;'
try "without an index: what goes along is the shared row" walks table.c 'if (view_on && is_shared(r) && !(r = view_own(t, r))) return false; // own() would leave marks behind' ''
try "without an index: an undo does not forget who refers to what" "same undone_names" table.c '    if (view_on) names_over();' ''
try "a wait: the parts of a copy that nobody has changed wait twice for the collector" "same held_parts" table.c 'bool waits = view_on && !k;' 'bool waits = false;'
try "a wait: the new parts of such a copy never go" "same held_parts" table.c 'waits ? own[c] : r[c]);
        if (b) store_retire(b);' 'r[c]);
        if (b && !waits) store_retire(b);'
seq "$n" | xargs -P "${JOBS:-3}" -n 1 sh tests/workers/read_broken.sh "$zc" one "$t" > "$t/found"
sort "$t/found"; [ $bad = 0 ] && [ "$(grep -c "^caught: " "$t/found")" = "$n" ] && echo "ALL $n CAUGHT" || { echo "SOME NOT CAUGHT"; exit 1; }
