#!/bin/sh
# zepto replay RECORDING [PATH] and zepto diff OLD NEW RECORDING: the part that starts programs, which zc cannot do.
#   replay.sh replay [--at RUN] [--test FILE] RECORDING [PATH]
#   replay.sh diff OLD NEW RECORDING
# RECORDING is the folder that ZEPTO_RECORD named, or one log in it (rec/000003.zrec): then only what the process of this
# log did from there on. PATH, OLD and NEW are programs: a file or a folder.
# ZEPTO_ZC is the compiler (default: zc next to the folder of this script, or in build/), ZEPTO_RT the runtime.
# Exit codes: replay 0 a run was found or everything went well, 3 the program does something else than the recorded one;
# diff 0 no difference, 1 differences; 2 trouble.
root=$(cd "$(dirname "$0")/.." && pwd)
zc=${ZEPTO_ZC:-$root/build/zc}
rt=${ZEPTO_RT:-$root/native/rt/rt_arm64.elf}

usage() {
    cat >&2 <<'END'
usage:
  zepto replay RECORDING [PATH]               play a recording back and show the request that failed
  zepto replay --at RUN RECORDING [PATH]      show this run instead
  zepto replay --test FILE RECORDING [PATH]   also write a test that fails in the same way
  zepto diff OLD NEW RECORDING                run two versions of a program on one recording and compare them
A service records when it is started with ZEPTO_RECORD=FOLDER. RECORDING is that folder or one log in it.
END
    exit 2
}

say() { printf 'zepto %s: %s\n' "$cmd" "$1" >&2; exit 2; }

compile() { # PATH OUT [options]
    from=$1 to=$2; shift 2
    "$zc" build "$from" -o "$to" --rt "$rt" "$@" || exit 2
}

# logs prints the first log of each process that is recorded in the folder, the newest first.
logs() {
    if [ -f "$recording" ]; then
        printf '%s\n' "$recording"
        return
    fi
    was=
    for f in "$recording"/*.zrec; do
        [ -f "$f" ] || continue
        who=$(od -An -tx1 -j24 -N8 "$f" | tr -d ' \n')
        [ "$who" = "$was" ] || printf '%s\n' "$f"
        was=$who
    done | sort -r
}

# play PROGRAM LOG DATA REPORT MODE RUNS: the program gets nothing else of this environment.
play() {
    rm -rf "$3"
    env -i ZEPTO_REPLAY="$2" ZEPTO_REPLAY_DATA="$3" ZEPTO_REPLAY_OUT="$4" ZEPTO_REPLAY_MODE="$5" ZEPTO_REPLAY_SHOW="$6" \
        "$1" > /dev/null 2> "$tmp/err" < /dev/null
    code=$?
    case $code in 0 | 3) return 0 ;; esac
    if [ $code = 4 ] || ! [ -s "$4" ]; then
        cat "$tmp/err" >&2
        exit 2
    fi
    echo "zepto $cmd: the program ended with $code while it played $2 back:" >&2
    tail -n 5 "$tmp/err" >&2
}

cmd=$1
[ $# = 0 ] || shift
at= test= first= second= third=
while [ $# -gt 0 ]; do
    case $cmd,$1 in
    replay,--at) at=${2-}; [ $# -gt 1 ] || usage; shift; case $at in '' | *[!0-9]*) usage ;; esac ;;
    replay,--test) test=${2-}; [ -n "$test" ] || usage; shift ;;
    *,-?*) usage ;;
    *)
        if [ -z "$first" ]; then first=$1; elif [ -z "$second" ]; then second=$1; elif [ -z "$third" ]; then third=$1; else usage; fi ;;
    esac
    shift
done
case $cmd in
replay) [ -n "$first" ] && [ -z "$third" ] || usage; recording=${first%/} path=${second:-.} ;;
diff) [ -n "$third" ] || usage; recording=${third%/} ;;
*) usage ;;
esac
[ -e "$recording" ] || say "there is no $recording"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/zepto-XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
logs > "$tmp/logs"
[ -s "$tmp/logs" ] || say "$recording holds no recording (*.zrec)"

if [ "$cmd" = diff ]; then
    compile "$first" "$tmp/old-program"
    compile "$second" "$tmp/new-program"
    result=0
    sort "$tmp/logs" > "$tmp/sorted"
    while read -r log <&3; do
        play "$tmp/old-program" "$log" "$tmp/old" "$tmp/old.out" loose ''
        play "$tmp/new-program" "$log" "$tmp/new" "$tmp/new.out" loose ''
        if ! cmp -s "$tmp/old.out" "$tmp/new.out" || ! cmp -s "$tmp/old/tables.jsonl" "$tmp/new/tables.jsonl"; then
            show=$("$zc" diff pick "$first" "$second" "$tmp") || exit 2
            if [ -n "$show" ]; then
                play "$tmp/old-program" "$log" "$tmp/old" "$tmp/old.out" loose "$show"
                play "$tmp/new-program" "$log" "$tmp/new" "$tmp/new.out" loose "$show"
            fi
        fi
        "$zc" diff show "$first" "$second" "$tmp"
        code=$?
        [ $code -le 1 ] || exit 2
        [ $code = 0 ] || result=1
    done 3< "$tmp/sorted"
    exit $result
fi

compile "$path" "$tmp/program" --player
while read -r log <&3; do
    play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict ''
    run=${at:-$("$zc" replay pick "$tmp/out")} || exit 2
    result=$code
    [ "$run" = -1 ] || break
done 3< "$tmp/logs"
[ $(wc -l < "$tmp/logs") -le 1 ] || printf '%s processes are recorded, this is the one of %s\n' $(wc -l < "$tmp/logs") "$log"
"$zc" replay summary "$path" "$tmp/out"
if [ "$run" = -1 ]; then
    echo
    echo 'Every answer is the one of the recording, and no run failed. zepto replay --at RUN shows a run.'
    exit 0
fi
play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict "$run"
"$zc" replay show "$path" "$tmp/out" "$tmp/data" "$run"
if [ $result = 3 ]; then
    echo
    echo 'Here the program does something else than the recorded one. Is this its source, unchanged? `zepto diff` compares two versions.'
    exit 3
fi
[ -n "$test" ] || exit 0

# The test: tried with the rows that the run read, then with all rows. It has to fail as the run did.
echo
try() { # [all]
    rm -rf "$tmp/check"
    mkdir "$tmp/check"
    if [ -d "$path" ]; then
        (cd "$path" && find . \( -name '.?*' -o -name '_*' \) -prune -o -type f -name '*.zepto' -print) > "$tmp/names"
        while read -r f <&3; do
            mkdir -p "$tmp/check/$(dirname "$f")"
            cp "$path/$f" "$tmp/check/$f"
        done 3< "$tmp/names"
    else
        cp "$path" "$tmp/check/main.zepto"
    fi
    "$zc" replay test "$path" "$tmp/out" "$tmp/data" "$run" "$tmp/check/recorded_test.zepto" "$@" || return 2
    "$zc" test "$tmp/check" -o "$tmp/test" --rt "$rt" > "$tmp/log" 2>&1 || return 3
    (cd "$tmp/check" && "$tmp/test" recorded: > "$tmp/log" 2>&1)
}
try; code=$?
if [ $code = 2 ]; then
    echo 'A test cannot do what this run did: tests call routes, not `every`, and see an event stream only as a whole.'
    exit 0
fi
failed=$(sed -n 's/^    assert r.status != 500.*/yes/p' "$tmp/check/recorded_test.zepto")
if [ -n "$failed" ] && [ $code != 1 ] || [ -z "$failed" ] && [ $code != 0 ]; then
    cp "$tmp/check/recorded_test.zepto" "$tmp/first.zepto"
    cp "$tmp/log" "$tmp/first.log"
    try all; code=$?
    if [ -n "$failed" ] && [ $code != 1 ] || [ -z "$failed" ] && [ $code != 0 ]; then
        cp "$tmp/first.zepto" "$test" || exit 2
        echo "$test: a test with this request and the rows that it read, but IT DOES NOT DO WHAT THE RUN DID."
        echo 'The run depended on something else: a global, the time, a password, or an answer of fetch. The test said:'
        sed -n '1,8s/^/  /p' "$tmp/first.log"
        exit 0
    fi
fi
cp "$tmp/check/recorded_test.zepto" "$test" || exit 2
if [ -n "$failed" ]; then
    echo "$test: a test that fails as the run did (tried). Put it next to your program; it passes when the bug is gone."
else
    echo "$test: a test that passes with the answer of the run (tried)."
fi
