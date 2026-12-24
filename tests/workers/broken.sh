#!/bin/sh
# broken.sh ZC [NAME]: can server.py fail at all? Builds the runtime with one mistake at a time (in a copy) and runs the test that must see it.
zc=$(realpath "$1"); only=$2; cd "$(dirname "$0")/../.." || exit 1
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; bad=0
try() { # NAME TEST FILE OLD NEW
    [ -z "$only" ] || [ "$only" = "$1" ] || return 0
    mkdir -p "$t/$1" && cp native/rt/*.c native/rt/*.h native/rt/build.sh native/rt/tls_arm64.elf "$t/$1" || exit 1
    python3 - "$t/$1/$3" "$4" "$5" <<'PY' || exit 1
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, (a, s.count(a)); open(p, "w").write(s.replace(a, b))
PY
    sh "$t/$1/build.sh" > /dev/null && HOOKS="$t/$1/test.elf" sh "$t/$1/build.sh" > /dev/null || exit 1
    if timeout 150 python3 tests/workers/server.py "$zc" "$t/$1/rt_arm64.elf" "$t/$1/test.elf" --only $2 --rounds 6 > "$t/$1/out" 2>&1
    then echo "NOT CAUGHT: $1"; bad=1; else echo "caught: $1: $(grep -m1 FAILED: "$t/$1/out" | cut -c1-150)"; fi
}
try fetch-does-not-wait order web.c '    if (seq > last_synced) {
        if (co->cancel_now) return rt_wait_why' '    if (seq > last_synced && !seq) {
        if (co->cancel_now) return rt_wait_why'
try answers-at-once order jproc.c '    i64 done = P.dead_error ? P.last_end : on_disk();
    while' '    i64 done = P.dead_error ? P.last_end : P.at;
    while'
try no-take-over journal_killed jproc.c '    i64 e = write_out(P.fd, later(done, J->direct), put);' '    i64 e = 0;'
try a-line-of-call-that-nobody-passes-on port_taken jproc.c 'if (P.loop && n <= RING' 'if (n <= RING'
try no-wait-for-the-lock server_killed journal.c '|| i == 500 ||' '|| i == 0 ||'
try second-server-waits stopped journal.c '|| server_runs(path))' '|| (server_runs(path) && i == 499))'
try errors-ignored failing jproc.c '            if (error) set(&J->error, word(file, -error));
            else set(&J->done' '            error = 0, set(&J->done'
try loop-sleeps-at-the-bell bell jproc.c 'void jproc_news(void) { hear(false); }' 'void jproc_news(void) { hear(true); }'
try nobody-is-deaf gone web.c 'static bool deaf(Conn *c) { return c->qhead &&' 'static bool deaf(Conn *c) { return c->qhead && c->queued < 0 &&'
try gone-for-good-stays gone web.c 'else if (err_hup && c->qhead) conn_close_ptr(c);' 'else if (err_hup && c->qhead) on_read(c);'
try stream-gone-stays gone web.c 'if (co->wait_sync ? !on_way : co->wake_now) {' 'if (co->wake_now || (co->wait_sync && !on_way)) {'
try answers-without-end gone web.c '|| full(c))' ')'
try old-error-stays twice jproc.c '    P.dead_error = 0; // the caller' '    // the caller'
try cannot-open-and-stays twice jproc.c '            if (fd < 0) sys_exit(1);' '            if (fd < 0) set(&J->error, word(file_of(w), 13));'
try lock-is-stdin closed journal.c 'if (workers_wanted()) // descriptors' 'if (0) // descriptors'
try never-listens-again gone web.c 'if (!c->poll_r && !c->poll_w && !c->active && !deaf(c)) poll_conn(c, true, false, false);' ''
try direct-passes-the-ring mixed jproc.c '    if (on_disk() < P.in_ring) {' '    if (0) {'
try not-given-back-to-the-process once journal.c 'if (!journal.broken) journal.moved = false, jproc_open(journal.path, journal.fd, journal.size, journal.seq);' ''
try nothing-is-cut once journal.c '    repair(); // before anybody' '    // before anybody'
[ $bad = 0 ] && echo "ALL CAUGHT" || echo "SOME NOT CAUGHT"; exit $bad
