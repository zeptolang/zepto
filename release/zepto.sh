#!/bin/sh
# The command `zepto`: reads the command line and calls the compiler (lib/zepto/zc), which is written in Zepto and
# therefore cannot start other programs. So what has to start one is here or beside it in lib/zepto: `run`, `test`, the
# release build (llvm.sh), the tools of tools/ (zt: explore and test --hostile, mcp.sh: mcp), and replay and diff (replay/replay.sh).
# release/build.sh installs this file as bin/zepto. For work on the runtime: ZEPTO_RT, another rt_arm64.elf or rt_amd64.elf.

self=$0
while [ -L "$self" ]; do # the command may be a link to the installed file
    to=$(readlink "$self")
    case $to in /*) self=$to ;; *) self=$(dirname "$self")/$to ;; esac
done
case $self in # no other program is started for this: on macOS each costs as much as a small compilation
*/bin/zepto) lib=${self%/bin/zepto}/lib/zepto ;;
*) lib=$(cd "$(dirname "$self")/../lib/zepto" 2> /dev/null && pwd) ;;
esac
[ -x "$lib/zc" ] || {
    echo "zepto: the compiler is not where it belongs, in lib/zepto beside the folder of $self: install Zepto again" >&2
    exit 2
}
read -r version < "$lib/VERSION"
read -r host < "$lib/TARGET" # the system this package is for: darwin/arm64, linux/arm64 or linux/amd64

usage() {
    cat << 'END'
usage:
  zepto build PATH [-o PROGRAM]   compile to a native program
  zepto build --release PATH ...  the same program, optimized by LLVM: slower to compile, faster to run; needs clang
  zepto build --target T PATH ... for another system: linux/arm64, linux/amd64 or darwin/arm64
  zepto run PATH [ARGS]           compile and run
  zepto check PATH                only report errors
  zepto check --json PATH         report them as one JSON list: file (from the folder of the program), line, col,
                                  severity, message, help, and where the repair is certain fix: text goes in place
                                  of what stands from line:col up to end_line:end_col
  zepto test [PATH] [FILTER]      run the tests of the program whose name contains FILTER
  zepto test --hostile [PATH] [FILTER]
                                  the same tests with restarts, doubled requests, other servers down, at other dates
  zepto explore PATH              send a service many requests and print what goes wrong as tests, ready to paste;
                                  --seed N another run, --requests N how many
  zepto fmt PATH ...              rewrite files in the standard style
  zepto fmt --check PATH ...      list files that are not in the standard style
  zepto spec [--json] PATH        what a service offers: routes, input, answers, tables, who may do what
  zepto spec                      the language in one sheet (SPEC.md)
  zepto context PATH              a program in few tokens, for a model; --budget N at most N (300 or more),
                                  --focus NAME the parts around NAME
  zepto mcp [FOLDER]              most of these commands as tools for an agent (Model Context Protocol, on stdin and stdout)
  zepto replay RECORDING [PATH]   play back what a service recorded (ZEPTO_RECORD=FOLDER) and show the request that failed;
                                  --at RUN another one, --test FILE also write a test that fails in the same way
  zepto diff OLD NEW RECORDING    run two versions of a program on one recording and list the answers that differ
  zepto backup DATA DEST          copy the data folder of a service, also while it runs
  zepto repair DATA               copy a damaged data file without the lines that cannot be read
  zepto version
PATH is a file FILE.zepto, or a folder: all .zepto files in it and its subfolders are one program.
END
}

# bad is a command line that cannot be meant: what is wrong, the usage, and exit code 2.
bad() {
    [ $# = 0 ] || printf 'zepto: %s\n\n' "$1" >&2
    usage >&2
    exit 2
}

notemp() {
    printf 'zepto: cannot make a folder for temporary files in %s\n    help: set TMPDIR to a folder that can be written\n' "${TMPDIR:-/tmp}" >&2
    exit 2
}

temp() {
    tmp=
    still='trap "" HUP INT TERM' # a second signal must not stop the rm
    trap "$still"'; [ -z "$tmp" ] || rm -rf "$tmp"; [ -z "$new" ] || rm -f "$new"' EXIT
    trap "$still; exit 129" HUP; trap "$still; exit 130" INT; trap "$still; exit 143" TERM
    tmp=$(trap "" HUP INT TERM; exec mktemp -d "${TMPDIR:-/tmp}/zepto-XXXXXX" 2> /dev/null) || notemp # or nobody knows its name
}

# compile build|test PATH OUT: with the generator of the compiler itself, or through LLVM where that was asked for.
compile() {
    if [ -n "$release" ]; then sh "$lib/llvm.sh" "$1" "$2" "$3" "$target"
    else "$lib/zc" "$1" "$2" -o "$3" --target "$target" --rt "${ZEPTO_RT:-$lib/rt_${target#*/}.elf}" --tls "$lib/tls_${target#*/}.elf"
    fi
}

# direct run|test PATH ARGS, on a Mac: zc makes the program in memory and goes over into it, in one process and without a file,
# because macOS looks at each new file before its first start for 0.15 to 0.25 s (native/rt/start.c). Where the system
# forbids code in memory (a strict sandbox), zc calls this command again with ZEPTO_FILE=1, and then it takes a file.
direct() {
    [ "$host" = darwin/arm64 ] && [ -z "$byfile" ] || return 0
    how=$1 path=$2; shift 2
    exec "$lib/zc" "$how" "$path" --target "$host" --rt "${ZEPTO_RT:-$lib/rt_arm64.elf}" --tls "$lib/tls_arm64.elf" --self "$self" -- "$@"
}

# tool SCRIPT ARGS: a script of tools/ or replay/, which finds the compiler and its runtime by these variables
tool() {
    script=$lib/$1; shift
    [ -d "${TMPDIR:-/tmp}" ] && [ -w "${TMPDIR:-/tmp}" ] || notemp
    ZEPTO_ZC=$lib/zc ZEPTO_TARGET=$host ZEPTO_RT=${ZEPTO_RT:-$lib/rt_${host#*/}.elf} ZEPTO_TLS=$lib/tls_${host#*/}.elf
    export ZEPTO_ZC ZEPTO_TARGET ZEPTO_RT ZEPTO_TLS
    exec sh "$script" "$@"
}

# number OPTION VALUE
number() { case $2 in '' | *[!0-9]*) bad "\`$1\` needs a number" ;; esac; }
positive() { number "$@"; [ "$2" -gt 0 ] 2> /dev/null || bad "\`$1\` needs a number above 0"; }

# program FILE ARGS: runs it, passes on the signals that end it, and ends with its status.
program() {
    { true 3<&0; } 2> /dev/null || exec < /dev/null # a caller may have closed it
    exec 3<&0 # a program started with & reads nothing unless it is told to
    "$@" <&3 3<&- &
    pid=$!
    trap 'kill -HUP $pid 2> /dev/null' HUP
    trap 'kill -TERM $pid 2> /dev/null' INT TERM # a program started with & does not see SIGINT
    wait $pid; status=$?
    while kill -0 $pid 2> /dev/null; do wait $pid; status=$?; done # a signal ended the wait, not the program
    return $status
}

byfile=${ZEPTO_FILE-}; unset ZEPTO_FILE # the program does not see it
cmd=$1
[ $# = 0 ] || shift
release= target=$host file= out= new=
[ $# != 1 ] || case $1 in --help | -h) cmd=help ;; esac
case $cmd in
version | --version) [ $# = 0 ] || bad '`zepto version` takes no arguments'; echo "Zepto $version" ;;
help | --help | -h) usage ;;
backup | repair)
    case $cmd$# in
    backup2 | repair1) ;;
    backup*) bad '`zepto backup` takes two folders: the data and the new copy' ;;
    *) bad '`zepto repair` takes one folder: the data' ;;
    esac
    umask 077 # the copy is as private as the data
    exec "$lib/zc" "$cmd" "$@" ;;
check | build | run)
    json=
    while [ $# -gt 0 ]; do
        case $cmd,$1 in
        build,-o)
            case ${2--} in -*) bad '`-o` needs the name of the program: zepto build PATH -o PROGRAM' ;; esac
            out=$2; shift ;;
        build,--release) release=yes ;;
        build,--target)
            case ${2-} in
            linux/arm64 | linux/amd64 | darwin/arm64) target=$2; shift ;;
            *) bad "\`--target\` needs a system: linux/arm64, linux/amd64 or darwin/arm64" ;;
            esac ;;
        check,--json) json=--json ;;
        *,-?*) bad "\`zepto $cmd\` has no option $1" ;;
        *) [ -z "$file" ] || bad "\`zepto $cmd\` takes one PATH (a file or a folder), not also $1"; file=$1 ;;
        esac
        shift
        [ $cmd != run ] || [ -z "$file" ] || break # the rest are arguments of the program
    done
    [ -n "$file" ] || bad "\`zepto $cmd\` needs a PATH: a file FILE.zepto or a folder"
    case $cmd in
    check) exec "$lib/zc" check $json "$file" ;;
    build)
        if [ -z "$out" ] && [ -d "$file" ]; then # shop/shop
            out=$(cd "$file" && pwd); out=$file/${out##*/}
        elif [ -z "$out" ]; then
            out=${file%.zepto}
        fi
        if [ -d "$out" ]; then
            printf 'zepto: cannot write the program to %s: it is a folder\n    help: choose another name with -o\n' "$out" >&2
            exit 2
        fi
        case $out in *.zepto) same=yes ;; *) same=; [ ! "$out" -ef "$file" ] || same=yes ;; esac
        if [ -n "$same" ]; then
            printf 'zepto: the program would replace a source file: %s\n    help: choose another name: zepto build %s -o PROGRAM\n' "$out" "$file" >&2
            exit 2
        fi
        case $out in */*) dir=${out%/*}/ ;; *) dir=. ;; esac
        if [ -d "$dir" ]; then
            [ -w "$dir" ] || { echo "zepto: cannot write the program to $out: Permission denied" >&2; exit 2; }
        elif [ -e "$file" ] && ! mkdir -p "$dir" 2> /dev/null; then
            printf 'zepto: cannot write the program to %s: there is no folder %s, and it cannot be made\n' "$out" "${out%/*}" >&2
            exit 2
        fi
        # The program is made beside its place and moved there whole: a build that is interrupted leaves no half program, two
        # at once do not disturb each other, and a program that runs is not written over, for which macOS would kill it.
        # Besides zc only mv is started: on macOS each program takes as long as a small compilation. zc gives everybody the
        # right to run the program; where the umask says otherwise, cp obeys it.
        case $(umask) in 0022 | 022 | 0002 | 002 | 0000 | 0) ;; *)
            temp
            compile build "$file" "$tmp/prog" || exit
            new=$out.new-$$
            log=$({ [ ! -e "$new" ] && cp "$tmp/prog" "$new" && mv -f "$new" "$out"; } 2>&1) ||
                { echo "zepto: cannot write the program to $out: ${log##*: }" >&2; exit 2; }
            exit ;;
        esac
        new=$out.new-$$
        [ ! -e "$new" ] || { echo "zepto: cannot write the program to $out: $new is in the way" >&2; exit 2; }
        # a second signal must not stop the rm
        away='trap "" HUP INT TERM; rm -f "$new"; exit'
        trap "$away 129" HUP; trap "$away 130" INT; trap "$away 143" TERM
        compile build "$file" "$new" || { status=$?; [ ! -e "$new" ] || rm -f "$new"; exit $status; }
        log=$(mv -f "$new" "$out" 2>&1) || { rm -f "$new"; echo "zepto: cannot write the program to $out: ${log##*: }" >&2; exit 2; } ;;
    run)
        direct run "$file" "$@"
        temp
        compile build "$file" "$tmp/prog" || exit
        program "$tmp/prog" "$@" ;;
    esac ;;
test) # the path may be left out: one argument that is no file or folder is the filter
    how=
    case ${1-} in --hostile) how=" $1"; shift ;; esac
    case $#${1-} in 1--help | 1-h) usage; exit ;; esac
    [ $# -le 2 ] || bad "\`zepto test$how\` takes a PATH and a FILTER, both may be left out; a FILTER of several words needs quotes"
    for a in "$@"; do
        case $a in
        --hostile) bad "\`$a\` comes first: zepto test $a PATH" ;;
        -?*) bad "\`zepto test$how\` has no option $a" ;;
        esac
    done
    if [ $# = 2 ] || { [ $# = 1 ] && [ -e "$1" ]; }; then
        file=$1; shift
    else
        file=.
        case ${1-} in
        '') ;;
        */* | *\\* | *.zepto) echo "zepto: no such file or folder: $1" >&2; exit 2 ;;
        *) ZEPTO_TEST_NOTE=" (and \"$1\" is no file or folder)"; export ZEPTO_TEST_NOTE ;;
        esac
    fi
    [ -z "$how" ] || tool zt test --hostile "$file" "$@"
    direct test "$file" "$@"
    temp
    compile test "$file" "$tmp/prog" || exit
    program "$tmp/prog" "$@" ;;
fmt)
    check= status=0 paths=
    for a in "$@"; do # all options before any file is touched
        case $a in
        --check) check=yes ;;
        -?*) bad "\`zepto fmt\` has no option $a" ;;
        *) paths=yes ;;
        esac
    done
    [ -n "$paths" ] || bad '`zepto fmt` needs a PATH: files or folders'
    temp
    one() { # one file: rewritten, or named with --check
        "$lib/zc" fmt "$1" > "$tmp/new.zepto" || { status=2; return; }
        if head -n 1 "$tmp/new.zepto" | grep -Eq '^error [0-9]+:[0-9]+ "'; then # it cannot be read: say why
            "$lib/zc" check "$1" 2>&1 | awk -v base="$(basename "$1"):" -v name="$1:" \
                'index($0, base) == 1 { $0 = name substr($0, length(base) + 1) } { print }' >&2
            [ $status -ge 1 ] || status=1
        elif cmp -s "$1" "$tmp/new.zepto"; then
            :
        elif ! "$lib/zc" fmt "$tmp/new.zepto" | cmp -s - "$tmp/new.zepto"; then
            echo "zepto: internal error: formatting $1 is not stable; the file was left alone" >&2
            status=3
        elif [ -n "$check" ]; then
            printf '%s\n' "$1"
            [ $status -ge 1 ] || status=1
        else
            cat "$tmp/new.zepto" > "$1" || status=2
        fi
    }
    for a in "$@"; do
        if [ "$a" = --check ]; then
            continue
        elif [ -d "$a" ]; then # every file of the folder, each by itself
            (cd "$a" && find . \( -name '.?*' -o -name '_*' \) -prune -o -type f -name '*.zepto' -print) | LC_ALL=C sort > "$tmp/names" || status=2
            while read -r f <&3; do one "${a%/}/${f#./}"; done 3< "$tmp/names"
        else
            one "$a"
        fi
    done
    exit $status ;;
explore)
    keep=
    while [ $# -gt 0 ]; do
        case $1 in
        --seed) number "$1" "${2-}"; keep="$keep $1 $2"; shift ;;
        --requests) positive "$1" "${2-}"; keep="$keep $1 $2"; shift ;;
        -?*) bad "\`zepto explore\` has no option $1" ;;
        *) [ -z "$file" ] || bad "\`zepto explore\` takes one PATH (a file or a folder), not also $1"; file=$1 ;;
        esac
        shift
    done
    [ -n "$file" ] || bad '`zepto explore` needs a PATH: a file FILE.zepto or a folder'
    tool zt explore "$file" $keep ;;
spec | context) exec "$lib/zc" "$cmd" "$@" ;;
replay | diff) tool replay.sh "$cmd" "$@" ;;
mcp)
    [ $# -le 1 ] || bad '`zepto mcp` takes one FOLDER'
    tool mcp.sh "$@" ;;
emit) echo 'zepto: `emit` printed the Go code of a program; since 0.2.7 the compiler makes machine code and there is none' >&2; exit 2 ;;
'') bad ;;
*) bad "there is no command \`$cmd\`" ;;
esac
