#!/bin/sh
# zepto mcp [FOLDER]: a server for agents (Model Context Protocol) on stdin and stdout. Its tools take only
# paths in FOLDER, the current one if none is given; a program that they run may do all that its user may.
# Everything is decided in selftools/mcp.zepto; here is only what a program in
# Zepto cannot do: wait for the next piece of input, start programs, and stop them. Nothing that a client sends is
# ever read by this shell as a command: it gets numbers of calls, and paths and arguments as lines of files.
#   ZEPTO_ZC is the compiler (default build/zc), ZEPTO_RT and ZEPTO_TLS its runtime.
# DIR/N.* belong to call N: path and old (what the client named), names and files (what the compiler reads there), bad
# (why it is refused), prog args stdin seconds (a program to run), 1 2 (its output), stop (the client has cancelled),
# out (the answer).

memory=1280        # MB for the compiler, and for a program: more than the stack of 1 GB, whose overflow has a better message
file_blocks=131072 # of 512 bytes: 64 MB for a file that a program writes
at_once=4          # calls; others wait
grace=2            # seconds for running calls after the end of the input
unread=10          # seconds more for a client that does not read the answers

# guard SECONDS COMMAND...: runs it with the input and outputs named by $in, $out and $err, and stops it when it
# takes too long, uses too much memory or is no longer wanted. Sets $status and $why (time, memory, stop or "").
guard() {
    secs=$1; shift
    [ ! -e "$d/$n.why" ] || rm -f "$d/$n.why"
    "$@" < "$in" > "$out" 2> "$err" &
    pid=$!
    (
        end=$(($(date +%s) + secs)) nap=0.05
        while sleep $nap; kill -0 $pid; do
            nap=0.2 why=
            if [ -e "$d/$n.stop" ] || [ -e "$d/stop" ]; then why=stop
            elif [ "$(date +%s)" -ge $end ]; then why=time
            else
                used=0
                if [ -e /proc/$pid/status ]; then
                    while read -r key kb _; do [ "$key" != VmRSS: ] || used=$kb; done < /proc/$pid/status
                else
                    used=$(ps -o rss= -p $pid)
                fi
                [ "${used:-0}" -le $((memory * 1024)) ] || why=memory
            fi
            [ -z "$why" ] || { echo $why > "$d/$n.why"; kill -9 $pid; break; }
        done
    ) > /dev/null 2>&1 &
    watch=$!
    wait $pid 2> /dev/null; status=$?
    kill $watch 2> /dev/null; wait $watch 2> /dev/null
    why=
    [ ! -e "$d/$n.why" ] || read -r why < "$d/$n.why"
}

# program ARGS...: the program of the call, in the project folder, with little of the environment: keys and tokens
# of the one who started the server are not for it.
program() {
    cd "$root" || exit 2
    ulimit -c 0
    ulimit -f $file_blocks
    exec env -i HOME="$HOME" PATH="$PATH" TMPDIR="${TMPDIR:-/tmp}" ZEPTO_MEMORY=${memory}M "$d/$n.prog" "$@"
}

# follow sets $real to the real place of the path $1, links followed, or to "". A place with a line break in its path is
# none: $(...) would drop those at the end, and what is left can be the name of another file, or of a link.
follow() {
    real=$(readlink -n -f "$1" 2> /dev/null; echo "$?.")
    case $real in *0.) real=${real%0.} ;; *) real= ;; esac
    case $real in *"$nl"*) real= ;; esac
}
nl='
'

# locate finds the real place of the path in the file $1, links followed. It must be in the project folder, and so must
# every file that the compiler reads there: it names them itself, so both follow the same links. What cannot be checked
# is refused.
locate() {
    IFS= read -r p < "$1"
    case $p in /*) full=$p ;; *) full=$root/$p ;; esac
    follow "$full"
    case $real in "$root" | "$root"/*) ;; *) real= ;; esac
    if [ -z "$real" ] || [ ! -e "$real" ]; then # the same words for what is missing and what is outside
        printf '%s\n' "there is no file or folder $p in the project folder ($root)" > "$d/$n.bad"
        return
    fi
    [ -d "$real" ] || [ -f "$real" ] || { printf '%s\n' "$p is not a plain file" > "$d/$n.bad"; return; }
    in=/dev/null out=$d/$n.log err=$d/$n.err wrong=
    guard 20 "$zc" mcp files "$d" "$n" "$real"
    if [ "$status$why" = 0 ] && [ -s "$d/$n.names" ]; then
        in=$d/$n.names out=$d/$n.places
        guard 20 xargs -0 readlink -f
        while [ "$status$why" = 0 ] && IFS= read -r x <&5; do
            place=
            IFS= read -r place <&6
            case $place in
            "$root"/*) [ -f "$place" ] || wrong="$x, which is not a plain file" ;;
            *) wrong="a link that leads out of the project folder: $x" ;;
            esac
            [ -z "$wrong" ] || break
        done 5< "$d/$n.files" 6< "$d/$n.places"
        # one line for each file, or a place with a line break in it has moved the others. The Mac prints one at the very
        # end only once, which moves nothing: such a file is in the same folder as the one that is looked at.
        [ "$status$why" != 0 ] || [ -n "$wrong" ] || [ $(wc -l < "$d/$n.files") -eq $(wc -l < "$d/$n.places") ] || wrong="a link to a place with a line break in its path"
    fi
    if [ "$status$why$wrong" != 0 ]; then
        if [ "$why" = stop ]; then return
        elif [ ! -d "$real" ]; then : > "$d/$n.alone" # the files next to it are only read for hints
        elif [ -n "$wrong" ]; then printf '%s\n' "$p holds $wrong" > "$d/$n.bad"
        elif [ -n "$why" ]; then printf '%s\n' "looking for the files of $p needed too much $why" > "$d/$n.bad"
        else { printf '%s\n' "the files of $p could not be looked at:"; cat "$d/$n.err"; } > "$d/$n.bad"
        fi
    fi
    status=0 why=
}

# compare does `diff` of $old and $real with the steps of changes.sh, but each of them under guard.
compare() {
    x=$d/$n.diff
    mkdir "$x"
    echo 60 > "$d/$n.seconds"
    in=/dev/null out=$d/$n.1 err=$d/$n.2
    guard 60 "$zc" changes plan --alone "$old" "$real" "$x"
    if [ "$status$why" = 0 ] && [ -e "$x/new" ]; then
        guard 20 env -i "$x/old" "$x/data"
        if [ "$status$why" = 0 ]; then
            cat "$x/rows" >> "$x/data/tables.jsonl"
            err=$x/said
            guard 20 env -i "$x/new" "$x/data"
            status=0 err=$d/$n.2
        fi
    fi
    if [ "$status$why" = 0 ]; then
        guard 60 "$zc" changes show --alone "$old" "$real" "$x"
    else
        status=2
    fi
    rm -rf -- "${x:?}"
}

# work does call N and prints N when its answer is there.
work() {
    n=$1 real= status=0 why=
    [ -n "$n" ] || return
    if ! [ -e "$d/$n.stop" ] && ! [ -e "$d/stop" ]; then
        old=
        [ ! -e "$d/$n.old" ] || { locate "$d/$n.old"; old=$real; }
        [ ! -e "$d/$n.path" ] || [ -e "$d/$n.bad" ] || [ -n "$why" ] || locate "$d/$n.path"
        if [ -n "$old" ] && ! [ -e "$d/$n.bad" ] && [ -z "$why" ]; then
            compare
        elif ! [ -e "$d/$n.bad" ] && [ -z "$why" ]; then
            in=/dev/null out=$d/$n.log err=$d/$n.err
            guard 60 "$zc" mcp job "$d" "$n" "$real"
            if [ -z "$why" ] && [ $status = 0 ] && [ -e "$d/$n.seconds" ]; then
                IFS=$(printf '\037') # it ends each argument; `set` in a loop would copy all of them each time
                set -f
                set -- $(cat "$d/$n.args") # at most 1000, 100 KB
                set +f
                unset IFS
                read -r secs < "$d/$n.seconds"
                in=$d/$n.stdin out=$d/$n.1 err=$d/$n.2
                guard "$secs" program "$@"
                # the program has kept to the limit by itself: guard only looks from time to time
                [ "$status$why" != 1 ] || ! grep -q "^runtime error: out of memory: .*ZEPTO_MEMORY=${memory}M" "$err" || why=memory
            else
                rm -f "$d/$n.seconds"
            fi
        fi
        [ -z "$why" ] && [ $status = 0 ] || rm -f "$d/$n.out" # perhaps only a part of it was written
        if [ "$why" != stop ] && [ ! -e "$d/$n.out" ]; then
            in=/dev/null out=$d/$n.log err=$d/$n.end
            guard 30 "$zc" mcp end "$d" "$n" $status $why
            [ "$status$why" = 0 ] || [ "$why" = stop ] || { # the last resort: every call gets an answer
                read -r id < "$d/$n.id"
                printf '{"jsonrpc":"2.0","id":%s,"error":{"code":-32603,"message":"Internal error: the answer could not be written"}}\n' "$id" > "$d/$n.out"
            }
        fi
    fi
    set -- # one rm for all: on a busy Mac each start of a program takes 20 ms
    for x in id req path old names files places alone bad log err end prog args stdin seconds 1 2 why; do set -- "$@" "$d/$n.$x"; done
    rm -f "$@"
    if [ -e "$d/$n.stop" ]; then rm -f "$d/$n.stop" "$d/$n.out"; elif [ -e "$d/$n.out" ]; then echo "$n"; fi
}

if [ "$1" = --work ]; then
    work "$2"
    exit 0 # xargs would stop at 255
fi

# read_input hands every piece of the input to the compiler; the numbers of calls go to stdout, those of finished
# answers to 4. dd takes what is there with one read: read_line of Zepto and `read` of the shell do not.
read_input() {
    while ! [ -e "$d/stop" ]; do
        dd bs=65536 count=1 <&3 > "$d/in" 2> /dev/null 4>&- &
        echo $! > "$d/reader"
        wait $! 2> /dev/null
        : > "$d/reader" # its id may soon belong to another program
        [ -s "$d/in" ] || break
        "$zc" mcp take "$d" | while read -r kind n; do
            if [ "$kind" = answer ]; then echo "$n" >&4; else echo "$n"; fi
        done
    done
    (sleep $grace; : > "$d/stop"; give_up $unread) > /dev/null 2>&1 3<&- 4>&- &
}

# give_up SECONDS: after that time the answers that the client has not read are dropped.
give_up() {
    end=$(($(date +%s) + $1))
    while [ "$(date +%s)" -lt "$end" ]; do
        sleep 0.2
        [ -d "$d" ] || return
    done
    : > "$d/over"
    read -r w < "$d/writer" && kill "$w"
}

unset CDPATH real
case $1 in -*) echo 'usage: zepto mcp [FOLDER]' >&2; exit 2 ;; esac
[ -e /proc/self/status ] && ps= || ps=ps # it tells how much memory a program has
for x in cat date dd dirname env mkdir mktemp readlink rm sleep wc xargs $ps; do
    command -v $x > /dev/null || { echo "zepto mcp: it needs the program $x, which is not on the PATH" >&2; exit 2; }
done
[ -d "${1:-.}" ] || { echo "zepto mcp: there is no folder $1" >&2; exit 2; }
follow "${1:-.}" # on the Mac `proj` may be the folder `Proj`
root=$real
[ -n "$root" ] || { echo 'zepto mcp: the path of the project folder cannot be followed, or has a line break' >&2; exit 2; }
[ "$root" != / ] || { echo 'zepto mcp: name the folder of the project: zepto mcp FOLDER' >&2; exit 2; }
here=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
zc=${ZEPTO_ZC:-$here/build/zc}
case $(uname -m) in x86_64 | amd64) cpu=amd64 ;; *) cpu=arm64 ;; esac
: "${ZEPTO_RT:=$here/native/rt/rt_$cpu.elf}"
exec 3<&0 # fails if there is no input at all, and nothing is left behind
umask 077
early=
trap 'early=yes' HUP INT TERM # nothing may stay behind
d=$(mktemp -d "${TMPDIR:-/tmp}/zepto-mcp-XXXXXX") && d=$(cd "$d" && pwd -P) || exit 2
export root zc d ZEPTO_RT
[ -z "$ZEPTO_TLS" ] || export ZEPTO_TLS

quit() { # the client wants the server to end now
    : > "$d/stop"
    (
        for i in 1 2 3 4 5 6 7 8 9 10; do # `dd` may have started without its id being there yet
            read -r r < "$d/reader" && kill "$r" && break
            sleep 0.1
        done
        give_up 1
    ) > /dev/null 2>&1 3<&- &
}
trap quit HUP INT TERM
[ -z "$early" ] || { rm -rf -- "${d:?}"; exit 0; }
{ { read_input | xargs -n 1 -P $at_once sh "$0" --work >&4; } 4>&1; } | while read -r n; do
    [ ! -e "$d/over" ] || break
    cat "$d/$n.out" 2> /dev/null &
    echo $! > "$d/writer"
    wait $! 2> /dev/null
    : > "$d/writer"
    rm -f "$d/$n.out"
done &
end=$!
while kill -0 $end 2> /dev/null; do wait $end; done # a signal ends the wait, not the server
for i in 1 2 3; do # a helper that is about to end may write a last file while rm is at work
    rm -rf -- "${d:?}" 2> /dev/null
    [ -e "$d" ] || break
    sleep 0.3
done
