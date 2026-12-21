#!/bin/sh
# zepto mcp [FOLDER]: a server for agents (Model Context Protocol) on stdin and stdout. Its tools see only FOLDER,
# the current one if none is given. Everything is decided in selftools/mcp.zepto; here is only what a program in
# Zepto cannot do: wait for the next piece of input, start programs, and stop them. Nothing that a client sends is
# ever read by this shell as a command: it gets numbers of calls, and paths and arguments as lines of files.
#   ZEPTO_ZC is the compiler (default build/zc), ZEPTO_RT and ZEPTO_TLS its runtime.
# DIR/N.* belong to call N: path (what the client named), bad (why it is refused), prog args stdin seconds (a program
# to run), 1 2 (its output), stop (the client has cancelled), out (the answer).

memory=1280        # MB for the compiler, and for a program: more than the stack of 1 GB, whose overflow has a better message
file_blocks=131072 # of 512 bytes: 64 MB for a file that a program writes
at_once=4          # calls; others wait
grace=2            # seconds for running calls after the end of the input

# guard SECONDS COMMAND...: runs it with the input and outputs named by $in, $out and $err, and stops it when it
# takes too long, uses too much memory or is no longer wanted. Sets $status and $why (time, memory, stop or "").
guard() {
    secs=$1; shift
    rm -f "$d/$n.why"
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
    exec env -i HOME="$HOME" PATH="$PATH" TMPDIR="${TMPDIR:-/tmp}" "$d/$n.prog" "$@"
}

# locate finds the real place of the path, links followed. It must be in the project folder, and so must
# everything that links inside of it lead to: the compiler follows them.
locate() {
    IFS= read -r p < "$d/$n.path"
    case $p in /*) full=$p ;; *) full=$root/$p ;; esac
    real=$(readlink -f "$full" 2> /dev/null)
    case $real in
    "$root" | "$root"/*) [ ! -e "$real" ] || away=$(
        [ -d "$real" ] && cd "$real" && find . \( -name '.?*' -o -name '_*' \) -prune -o -type l -exec sh -c '
            for f; do
                to=$(readlink -f "$f") || continue
                case $to in "$root" | "$root"/*) ;; *) printf "%s\n" "$f"; exit ;; esac
            done' sh {} + 2> /dev/null | head -n 1) ;;
    *) real= ;;
    esac
    if [ -z "$real" ] || [ ! -e "$real" ]; then # the same words for what is missing and what is outside
        printf '%s\n' "there is no file or folder $p in the project folder ($root)" > "$d/$n.bad"
    elif [ -n "$away" ]; then
        printf '%s\n' "$p holds a link that leads out of the project folder: $away" > "$d/$n.bad"
    fi
}

# work does call N and prints N when its answer is there.
work() {
    n=$1 real= away= status=0 why=
    [ -n "$n" ] || return
    if ! [ -e "$d/$n.stop" ] && ! [ -e "$d/stop" ]; then
        [ ! -e "$d/$n.path" ] || locate
        if ! [ -e "$d/$n.bad" ]; then
            in=/dev/null out=$d/$n.log err=$d/$n.err
            guard 60 "$zc" mcp job "$d" "$n" "$real"
            if [ -z "$why" ] && [ $status = 0 ] && [ -e "$d/$n.seconds" ]; then
                set --
                while IFS= read -r x; do set -- "$@" "$x"; done < "$d/$n.args"
                read -r secs < "$d/$n.seconds"
                in=$d/$n.stdin out=$d/$n.1 err=$d/$n.2
                guard "$secs" program "$@"
            else
                rm -f "$d/$n.seconds"
            fi
        fi
        [ -z "$why" ] && [ $status = 0 ] || rm -f "$d/$n.out" # perhaps only a part of it was written
        [ "$why" = stop ] || [ -e "$d/$n.out" ] || "$zc" mcp end "$d" "$n" $status $why
    fi
    for x in id req path bad log err prog args stdin seconds 1 2 why; do rm -f "$d/$n.$x"; done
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
        wait $!
        [ -s "$d/in" ] || break
        "$zc" mcp take "$d" | while read -r kind n; do
            if [ "$kind" = answer ]; then echo "$n" >&4; else echo "$n"; fi
        done
    done
    (sleep $grace; : > "$d/stop") > /dev/null 2>&1 3<&- 4>&- &
}

case $1 in -*) echo 'usage: zepto mcp [FOLDER]' >&2; exit 2 ;; esac
root=$(cd "${1:-.}" 2> /dev/null && pwd -P) || { echo "zepto mcp: there is no folder $1" >&2; exit 2; }
[ "$root" != / ] || { echo 'zepto mcp: name the folder of the project: zepto mcp FOLDER' >&2; exit 2; }
here=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
zc=${ZEPTO_ZC:-$here/build/zc}
: "${ZEPTO_RT:=$here/native/rt/rt_arm64.elf}"
umask 077
d=$(mktemp -d "${TMPDIR:-/tmp}/zepto-mcp-XXXXXX") && d=$(cd "$d" && pwd -P) || exit 2
export root zc d ZEPTO_RT
[ -z "$ZEPTO_TLS" ] || export ZEPTO_TLS

quit() { # the client wants the server to end now
    : > "$d/stop"
    read -r r < "$d/reader" && kill "$r" 2> /dev/null
}
trap quit HUP INT TERM
exec 3<&0
{ { read_input | xargs -n 1 -P $at_once sh "$0" --work >&4; } 4>&1; } | while read -r n; do
    cat "$d/$n.out"
    rm -f "$d/$n.out"
done &
end=$!
while kill -0 $end 2> /dev/null; do wait $end; done # a signal ends the wait, not the server
rm -rf -- "${d:?}"
