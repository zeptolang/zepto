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
    RT_OUT="$t/$1/rt_arm64.elf" sh "$t/$1/build.sh" > /dev/null && RT_FLAGS=-DZEPTO_RUNTIME_TESTS RT_OUT="$t/$1/test.elf" sh "$t/$1/build.sh" > /dev/null || exit 1
    if timeout 100 python3 tests/workers/server.py "$zc" "$t/$1/rt_arm64.elf" "$t/$1/test.elf" --only $2 --rounds 6 > "$t/$1/out" 2>&1
    then echo "NOT CAUGHT: $1"; bad=1; else echo "caught: $1: $(grep -m1 FAILED: "$t/$1/out" | cut -c1-150)"; fi
}
try fetch-does-not-wait order web.c 'if (!coro_cur->in_call && !wait_stored(coro_cur))' 'if (coro_cur->in_call && !wait_stored(coro_cur))'
try answers-at-once order jproc.c '    i64 done = P.dead_error ? P.last_end : on_disk();
    while' '    i64 done = P.dead_error ? P.last_end : P.at;
    while'
try no-take-over journal_killed jproc.c '    i64 e = write_out(P.fd, later(done, J->direct), put);' '    i64 e = 0;'
try no-wait-for-the-lock server_killed journal.c 'jproc_wanted() ? 500 : 0' '0'
try errors-ignored failing jproc.c '            if (error) set(&J->error, word(file, -error));
            else set(&J->done' '            if (error) set(&J->done, word(file, done = put));
            else set(&J->done'
[ $bad = 0 ] && echo "ALL CAUGHT" || echo "SOME NOT CAUGHT"; exit $bad
