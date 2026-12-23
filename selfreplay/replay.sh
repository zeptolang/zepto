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
# (In a shell under Rosetta uname says x86_64; there the second word is 1, and programs are built for ARM64.)
case ${ZEPTO_TARGET:-$(uname -m)$(sysctl -n hw.optional.arm64 2> /dev/null)} in *amd64 | x86_64 | x86_640) arch=amd64 ;; *) arch=arm64 ;; esac
rt=${ZEPTO_RT:-$root/native/rt/rt_$arch.elf}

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

# The last line first. (Not sort -r: that of macOS can hang for ever when a signal comes just as it begins.)
reversed() { sed '1!G;h;$!d'; }

# logs prints the first log of each process that is recorded in the folder, the newest first.
logs() {
    if [ -f "$recording" ]; then
        printf '%s\n' "$recording"
        return
    fi
    seen=
    for f in "$recording"/*.zrec; do
        [ -f "$f" ] || continue
        [ $(wc -c < "$f") -ge 32 ] || continue # killed when it had just created it
        # (The name of the format, as in native/rt/record.c.)
        [ "$(head -c 8 "$f" | LC_ALL=C tr -d '\000')" = ZREC0006 ] || { : > "$tmp/unread"; echo "zepto $cmd: $shown/${f##*/} is not played: its head is damaged, or another version of Zepto recorded it" >&2; continue; }
        if [ -z "$(first "$f")" ]; then
            [ "$(tail -c +33 "$f" | LC_ALL=C tr -d '\000' | head -c 1 | wc -c)" -gt 0 ] || continue # killed before it wrote anything
            : > "$tmp/unread"; echo "zepto $cmd: $shown/${f##*/} is not played: its beginning is lost" >&2; continue
        fi
        who=$(od -An -tx1 -j24 -N8 "$f" | tr -d ' \n')
        case " $seen " in *" $who "*) ;; *) printf '%s\n' "$f" ;; esac
        seen="$seen $who"
    done | reversed
}

first() { od -An -tx1 -j32 -N8 "$1" 2> /dev/null | tr -d ' 0\n'; } # FILE: where the first record says how long it is, zeros left out

# snapshot copies the logs as they are now: a service that still records writes them, and deletes the oldest.
# The states (*.tables) are linked: only their beginning counts.
snapshot() {
    dir=$recording only=
    [ -d "$dir" ] || { only=$(basename "$recording") dir=$(dirname "$recording"); }
    [ -f "$dir.key" ] || say "there is no $dir.key; without it the recording cannot be read"
    mkdir "$tmp/rec"
    tries=0
    while :; do
        gone= full=
        names=$(ls "$dir" | sed -n 's/^\([0-9]*\)\.zrec$/\1/p' | reversed) # the newest first: what is deleted meanwhile leaves no hole
        for n in $names; do
            # the log before its state: the service makes the state first and names it in the log then
            # dd, not cp, which may clone the file: then a record can have its length already and not yet all of its text.
            dd if="$dir/$n.zrec" of="$tmp/rec/$n.zrec" bs=262144 2> /dev/null || {
                rm -f "$tmp/rec/$n.zrec"
                if [ -f "$dir/$n.zrec" ]; then : > "$tmp/unread"; echo "zepto $cmd: $dir/$n.zrec is not played: it cannot be read" >&2; else gone=1; fi
                continue
            }
            t=$dir/$n.tables
            [ ! -f "$t" ] || ln "$t" "$tmp/rec/" 2> /dev/null || ln -s "$(cd "$dir" && pwd)/$n.tables" "$tmp/rec/"
            [ -f "$dir/$n.zrec" ] || { rm -f "$tmp/rec/$n".*; gone=1; continue; } # deleted while it was copied
            [ -z "$(first "$tmp/rec/$n.zrec")" ] || full=1
        done
        # On a busy machine all that hold something can be gone before they are copied: then the list is taken again.
        [ -n "$gone" ] && [ -z "$full" ] || break
        rm -f "$tmp/rec/"*
        tries=$((tries + 1))
        [ $tries -lt 20 ] || say "the service deletes its logs in $dir faster than they can be copied; give it more room (ZEPTO_RECORD_MB), or stop it first"
    done
    # A log begun meanwhile, or caught by cp in the moment in which its first record was written: its head alone says that the
    # one before it is whole. (The newest first: it stays the longest.)
    for n in $(ls "$dir" | sed -n 's/^\([0-9]*\)\.zrec$/\1/p' | reversed); do
        f=$dir/$n.zrec to=$tmp/rec/$n.zrec
        case " $(echo $names) " in
        *" $n "*) [ -f "$to" ] || continue
            [ -z "$(first "$to")" ] || continue
            [ $(wc -c < "$to") -lt 32 ] || [ -n "$(first "$f")" ] || continue ;;
        esac
        head -c 32 "$f" > "$to" 2> /dev/null || rm -f "$to"
    done
    # Those begun meanwhile can all be gone again. The oldest go first: then the newest one that was copied is gone too, and a
    # head like its own, under the next free number, says that the service went on.
    for n in $names; do
        f=$tmp/rec/$n.zrec
        [ -n "$(first "$f")" ] || continue
        [ ! -f "$dir/$n.zrec" ] || break
        while [ -e "$tmp/rec/$n.zrec" ]; do n=$(printf %06d "$(expr "$n" + 1)"); done
        head -c 32 "$f" > "$tmp/rec/$n.zrec"
        break
    done
    cp "$dir.key" "$tmp/rec.key" || exit 2
    shown=$dir recording=$tmp/rec${only:+/$only}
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
        while sleep 1 && [ -d "$tmp" ]; do
            now=$(wc -c < "$4")
            if [ "$now" = "$was" ]; then still=$((still + 1)); else still=0 was=$now; fi
            [ $still -lt "$wait" ] || { : > "$tmp/stuck"; kill -9 $player; exit; }
        done
    ) > /dev/null 2>&1 3<&- &
    guard=$!
    wait $player 2> /dev/null
    code=$?
    player= # ended: its number may soon belong to another program, so nothing may send it a signal
    { kill -9 $guard; wait $guard; } 2> /dev/null
    guard= over=$!
    if [ -f "$tmp/stuck" ]; then
        echo "zepto $cmd: stopped after $wait s without progress; the last run did not end:" >&2
        return 0
    fi
    case $code in 0 | 3) return 0 ;; esac
    if [ $code = 4 ] || ! [ -s "$4" ]; then
        cat "$tmp/err" >&2
        exit 2
    fi
    echo "zepto $cmd: the program ended with $code while it played ${2##*/} back:" >&2
    tail -n 5 "$tmp/err" >&2
}

wait=${ZEPTO_REPLAY_WAIT:-60}
player= guard= over=
cmd=$1
[ $# = 0 ] || shift
if [ "$cmd" = diff ] && { [ $# = 2 ] || [ "$1" = --json ]; }; then # without a recording: what the two sources tell
    for f in "$(dirname "$0")/changes.sh" "$root/selftools/changes.sh"; do
        [ ! -f "$f" ] || ZEPTO_ZC=$zc ZEPTO_RT=$rt exec sh "$f" "$@"
    done
fi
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
# The folder holds a copy of the key: it goes in every case. A second signal, or the same one for the rm, must not stop that.
# What runs beside the shell is ended first, and waited for: a process that has only just begun still makes its file in the folder.
# With -9, here and in play: the shell of Debian (dash) loses a TERM that comes before a new process has put the traps of its
# parent away. $! is the last one that was begun, even if its number is not noted yet.
clear_up() {
    trap "" HUP INT TERM
    { [ "$!" = "$over" ] || kill -9 $! $player $guard; wait; } 2> /dev/null
    [ -z "$tmp" ] || rm -rf "$tmp"
}
tmp=
trap clear_up EXIT
trap 'trap "" HUP INT TERM; exit 129' HUP
trap 'trap "" HUP INT TERM; exit 130' INT
trap 'trap "" HUP INT TERM; exit 143' TERM
# Ctrl-C reaches mktemp too: it must not end between making the folder and saying its name.
tmp=$(trap "" HUP INT TERM; exec mktemp -d "${TMPDIR:-/tmp}/zepto-XXXXXX") || exit 2
snapshot
logs > "$tmp/logs"
[ -s "$tmp/logs" ] || say "$shown holds no recording (*.zrec)"

if [ "$cmd" = diff ]; then
    compile "$first" "$tmp/old-program"
    compile "$second" "$tmp/new-program"
    everys=$("$zc" diff everys "$first" "$second") || exit 2
    result=0
    reversed < "$tmp/logs" > "$tmp/sorted"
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
    [ $result = 1 ] || [ ! -f "$tmp/unread" ] || result=3
    exit $result
fi

compile "$path" "$tmp/program" --player
processes=$(wc -l < "$tmp/logs")
[ $processes -le 1 ] || printf '%s processes are recorded, the last one first. A log of one of them, given instead of the folder, plays that one.\n' $processes
while read -r next <&3; do # the last process in which something failed
    log=$next
    play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict ''
    run=${at:-$("$zc" replay pick "$tmp/out")} || exit 2
    [ $processes -le 1 ] || printf '\n%s/%s:\n' "$shown" "$(basename "$log")"
    "$zc" replay summary "$path" "$tmp/out" "$run"
    [ "$run" = -1 ] || break
done 3< "$tmp/logs"
[ "${run:--1}" != -1 ] || exit 0
play "$tmp/program" "$log" "$tmp/data" "$tmp/out" strict "$run"
"$zc" replay show "$path" "$tmp/out" "$tmp/data" "$run"
code=$?
[ $code = 0 ] || exit $code
[ -n "$test" ] || exit 0

# The test: tried with the rows that the run read, then with all rows. It has to end as the run did, with the same error.
echo
there() { # WORDS PLACES: behind the words come the same calls, FILE:LINE|FILE:LINE, and then those of the test
    WORDS=$1 awk 'index($0, ": " ENVIRON["WORDS"]) && !on { on = 1; next }
        on && $1 == "at" { sub(/^ *at /, ""); sub(/ in [^ ]*$/, ""); printf "%s|", $0; some = 1; next }
        some { exit }' "$tmp/log" > "$tmp/at"
    case "$(cat "$tmp/at")" in "$2|"*) ;; *) return 1 ;; esac
}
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
    "$zc" replay test "$path" "$tmp/out" "$tmp/data" "$run" "$tmp/check/recorded_test.zepto" "$@" > "$tmp/why"
    case $? in 0) ;; 4) return 2 ;; *) exit 2 ;; esac
    "$zc" test "$tmp/check" -o "$tmp/test" --rt "$rt" > "$tmp/log" 2>&1 || return 3
    (cd "$tmp/check" && "$tmp/test" recorded: > "$tmp/log" 2>&1)
    code=$?
    words=$(sed -n 1p "$tmp/why") place=$(sed -n 2p "$tmp/why")
    if [ -n "$words" ]; then # the same words, and from the same place
        [ $code = 1 ] && grep -qF -- ": $words" "$tmp/log" || return 4
        [ -d "$path" ] || place=$(printf '%s\n' "$place" | sed 's/[^|]*:\([0-9]*\)/main.zepto:\1/g')
        [ -z "$place" ] || there "$words" "$place" || return 4
        return 1
    fi
    [ $code = 0 ] || return 4
}
words=
try; code=$?
if [ $code = 2 ]; then
    echo 'A test cannot do what this run did: tests call routes, not `every`, see an event stream only as a whole, and have the'
    echo 'memory of this machine, not the limit of the service.'
    exit 0
fi
if [ $code -gt 2 ]; then
    cp "$tmp/check/recorded_test.zepto" "$tmp/first.zepto"
    cp "$tmp/log" "$tmp/first.log"
    try all; code=$?
    if [ $code -gt 2 ]; then
        cp "$tmp/first.zepto" "$test" || exit 2
        echo "$test: a test with this request and the rows that it read, but IT DOES NOT DO WHAT THE RUN DID."
        [ -z "$words" ] || printf 'The run ended with: %s  %s\n' "$(sed -n 3p "$tmp/why")" "$(sed -n 2p "$tmp/why" | cut -d'|' -f1)"
        echo 'It depended on something else: a global, the time, an argument, the environment, a file, or a password. The test said:'
        sed -n '1,8s/^/  /p' "$tmp/first.log"
        exit 0
    fi
fi
cp "$tmp/check/recorded_test.zepto" "$test" || exit 2
if [ $code = 1 ]; then
    echo "$test: a test that fails as the run did, with the same error at the same place (tried). Put it next to your program; it passes when the bug is gone."
else
    echo "$test: a test that passes with the answer of the run (tried)."
fi
