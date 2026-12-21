#!/bin/sh
# zepto replay RECORDING [PATH] and zepto diff OLD NEW RECORDING: the part that starts programs, which zc cannot do.
#   replay.sh replay [--at RUN] [--test FILE] RECORDING [PATH]
#   replay.sh diff OLD NEW RECORDING
# RECORDING is the folder that ZEPTO_RECORD named, or one log in it (rec/000003.zrec): then only what the process of this
# log did from there on. PATH, OLD and NEW are programs: a file or a folder.
# ZEPTO_ZC is the compiler (default: zc next to the folder of this script, or in build/), ZEPTO_RT the runtime.
# Exit codes: replay 0 a run was found or everything went well, 3 the program does something else than the recorded one;
# diff 0 no difference, 1 differences, 3 no difference but some runs could not be judged; 2 trouble.
# A program that makes no progress for ZEPTO_REPLAY_WAIT seconds (60) is stopped.
unset ZEPTO_RECORD ZEPTO_REPLAY # the compiler is a Zepto program too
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
    seen=
    for f in "$recording"/*.zrec; do
        [ -f "$f" ] || continue
        who=$(od -An -tx1 -j24 -N8 "$f" | tr -d ' \n')
        case " $seen " in *" $who "*) ;; *) printf '%s\n' "$f" ;; esac
        seen="$seen $who"
    done | sort -r
}

# play PROGRAM LOG DATA REPORT MODE RUNS: the program gets nothing else of this environment.
play() {
    rm -rf "$3"
    env -i ZEPTO_REPLAY="$2" ZEPTO_REPLAY_DATA="$3" ZEPTO_REPLAY_OUT="$4" ZEPTO_REPLAY_MODE="$5" ZEPTO_REPLAY_SHOW="$6" \
        ZEPTO_REPLAY_EVERYS="${7-}" "$1" > /dev/null 2> "$tmp/err" < /dev/null 3<&- &
    player=$!
    rm -f "$tmp/stuck"
    (
        still=0 was=
        while sleep 1; do
            now=$(wc -c < "$4")
            if [ "$now" = "$was" ]; then still=$((still + 1)); else still=0 was=$now; fi
            [ $still -lt "$wait" ] || { : > "$tmp/stuck"; kill -9 $player; exit; }
        done
    ) > /dev/null 2>&1 3<&- &
    guard=$!
    wait $player 2> /dev/null
    code=$?
    kill $guard 2> /dev/null
    wait $guard 2> /dev/null
    if [ -f "$tmp/stuck" ]; then
        echo "zepto $cmd: stopped after $wait s without progress; the last run did not end:" >&2
        return 0
    fi
    case $code in 0 | 3) return 0 ;; esac
    if [ $code = 4 ] || ! [ -s "$4" ]; then
        cat "$tmp/err" >&2
        exit 2
    fi
    echo "zepto $cmd: the program ended with $code while it played $2 back:" >&2
    tail -n 5 "$tmp/err" >&2
}

wait=${ZEPTO_REPLAY_WAIT:-60}
player= guard=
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
trap '[ -z "$player" ] || kill $player $guard 2> /dev/null; rm -rf "$tmp"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
logs > "$tmp/logs"
[ -s "$tmp/logs" ] || say "$recording holds no recording (*.zrec)"

if [ "$cmd" = diff ]; then
    compile "$first" "$tmp/old-program"
    compile "$second" "$tmp/new-program"
    everys=$("$zc" diff everys "$first" "$second") || exit 2
    result=0
    sort "$tmp/logs" > "$tmp/sorted"
    while read -r log <&3; do
        play "$tmp/old-program" "$log" "$tmp/old" "$tmp/old.out" loose ''
        play "$tmp/new-program" "$log" "$tmp/new" "$tmp/new.out" loose '' "$everys"
        if ! cmp -s "$tmp/old.out" "$tmp/new.out" || ! cmp -s "$tmp/old/tables.jsonl" "$tmp/new/tables.jsonl"; then
            show=$("$zc" diff pick "$first" "$second" "$tmp") || exit 2
            if [ -n "$show" ]; then
                play "$tmp/old-program" "$log" "$tmp/old" "$tmp/old.out" loose "$show"
                play "$tmp/new-program" "$log" "$tmp/new" "$tmp/new.out" loose "$show" "$everys"
            fi
        fi
        play "$tmp/old-program" "$log" "$tmp/was" "$tmp/was.out" check '' # is OLD what was recorded?
        "$zc" diff show "$first" "$second" "$tmp"
        code=$?
        case $code in 0) ;; 1) result=1 ;; 3) [ $result = 1 ] || result=3 ;; *) exit 2 ;; esac
    done 3< "$tmp/sorted"
    exit $result
fi

compile "$path" "$tmp/program" --player
while read -r log <&3; do
    play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict ''
    run=${at:-$("$zc" replay pick "$tmp/out")} || exit 2
    [ "$run" = -1 ] || break
done 3< "$tmp/logs"
[ $(wc -l < "$tmp/logs") -le 1 ] || printf '%s processes are recorded, this is the one of %s\n' $(wc -l < "$tmp/logs") "$log"
"$zc" replay summary "$path" "$tmp/out" "$run"
[ "$run" != -1 ] || exit 0
play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict "$run"
"$zc" replay show "$path" "$tmp/out" "$tmp/data" "$run"
code=$?
[ $code = 0 ] || exit $code
[ -n "$test" ] || exit 0

# The test: tried with the rows that the run read, then with all rows. It has to end as the run did, with the same error.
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
    "$zc" replay test "$path" "$tmp/out" "$tmp/data" "$run" "$tmp/check/recorded_test.zepto" "$@" > "$tmp/why" || return 2
    "$zc" test "$tmp/check" -o "$tmp/test" --rt "$rt" > "$tmp/log" 2>&1 || return 3
    (cd "$tmp/check" && "$tmp/test" recorded: > "$tmp/log" 2>&1)
    code=$?
    if [ -s "$tmp/why" ] && [ -n "$(cat "$tmp/why")" ]; then
        [ $code = 1 ] && grep -qF -- ": $(cat "$tmp/why")" "$tmp/log" || return 4
        return 1
    fi
    [ $code = 0 ] || return 4
}
try; code=$?
if [ $code = 2 ]; then
    echo 'A test cannot do what this run did: tests call routes, not `every`, and see an event stream only as a whole.'
    exit 0
fi
if [ $code -gt 2 ]; then
    cp "$tmp/check/recorded_test.zepto" "$tmp/first.zepto"
    cp "$tmp/log" "$tmp/first.log"
    try all; code=$?
    if [ $code -gt 2 ]; then
        cp "$tmp/first.zepto" "$test" || exit 2
        echo "$test: a test with this request and the rows that it read, but IT DOES NOT DO WHAT THE RUN DID."
        [ ! -s "$tmp/why" ] || [ -z "$(cat "$tmp/why")" ] || printf 'The run ended with: %s\n' "$(cat "$tmp/why")"
        echo 'It depended on something else: a global, the time, an argument, the environment, a file, or a password. The test said:'
        sed -n '1,8s/^/  /p' "$tmp/first.log"
        exit 0
    fi
fi
cp "$tmp/check/recorded_test.zepto" "$test" || exit 2
if [ $code = 1 ]; then
    echo "$test: a test that fails as the run did, with the same error (tried). Put it next to your program; it passes when the bug is gone."
else
    echo "$test: a test that passes with the answer of the run (tried)."
fi
