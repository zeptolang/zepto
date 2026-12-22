#!/bin/sh
# The command `zepto`: reads the command line and calls the compiler (lib/zepto/zc), which is written in Zepto and
# therefore cannot start other programs. So what has to start one is here: `run`, `test`, and the release build (lib/zepto/llvm.sh).
# release/build.sh installs this file as bin/zepto. For work on the runtime: ZEPTO_RT, another rt_arm64.elf.

self=$0
while [ -L "$self" ]; do # the command may be a link to the installed file
    to=$(readlink "$self")
    case $to in /*) self=$to ;; *) self=$(dirname "$self")/$to ;; esac
done
lib=$(cd "$(dirname "$self")/../lib/zepto" 2> /dev/null && pwd) && [ -x "$lib/zc" ] || {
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
  zepto build --target T PATH ... for another system: linux/arm64, linux/amd64 (needs clang and lld) or darwin/arm64
  zepto run PATH [ARGS]           compile and run
  zepto check PATH                only report errors
  zepto check --json PATH         report them as one JSON list: file (from the folder of the program), line, col,
                                  severity, message, help, and where the repair is certain fix: text goes in place
                                  of what stands from line:col up to end_line:end_col
  zepto test [PATH] [FILTER]      run the tests of the program whose name contains FILTER
  zepto fmt PATH ...              rewrite files in the standard style
  zepto fmt --check PATH ...      list files that are not in the standard style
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

temp() {
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/zepto-XXXXXX" 2> /dev/null) || {
        printf 'zepto: cannot make a folder for temporary files in %s\n    help: set TMPDIR to a folder that can be written\n' "${TMPDIR:-/tmp}" >&2
        exit 2
    }
    trap 'rm -rf "$tmp"; [ -z "$new" ] || rm -f "$new"' EXIT
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM
}

# compile build|test PATH OUT: with the generator of the compiler itself, or through LLVM where that was asked for or
# there is no other way (x86-64).
compile() {
    case $release$target in
    yes* | */amd64) sh "$lib/llvm.sh" "$1" "$2" "$3" "$target" ;;
    *) "$lib/zc" "$1" "$2" -o "$3" --target "$target" --rt "${ZEPTO_RT:-$lib/rt_arm64.elf}" --tls "$lib/tls_arm64.elf" ;;
    esac
}

# program FILE ARGS: runs it, passes on the signals that end it, and ends with its status.
program() {
    exec 3<&0 # a program started with & reads nothing unless it is told to
    "$@" <&3 3<&- &
    pid=$!
    trap 'kill -HUP $pid 2> /dev/null' HUP
    trap 'kill -TERM $pid 2> /dev/null' INT TERM # a program started with & does not see SIGINT
    wait $pid; status=$?
    while kill -0 $pid 2> /dev/null; do wait $pid; status=$?; done # a signal ended the wait, not the program
    return $status
}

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
            out=$file/$(basename "$(cd "$file" && pwd)")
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
        case $out in */*) [ ! -e "$file" ] || mkdir -p "${out%/*}" 2> /dev/null || {
            printf 'zepto: cannot write the program to %s: there is no folder %s, and it cannot be made\n' "$out" "${out%/*}" >&2
            exit 2
        } ;; esac
        temp
        compile build "$file" "$tmp/prog" || exit
        # Never written over the old program: that one may be running, and macOS kills a program whose file was changed.
        new=$out.new-$$
        [ ! -e "$new" ] && cp "$tmp/prog" "$new" 2> "$tmp/log" && mv -f "$new" "$out" 2> "$tmp/log" ||
            { echo "zepto: cannot write the program to $out: $(sed 's/.*: //' "$tmp/log")" >&2; exit 2; } ;;
    run)
        temp
        compile build "$file" "$tmp/prog" || exit
        program "$tmp/prog" "$@" ;;
    esac ;;
test) # the path may be left out: one argument that is no file or folder is the filter
    [ $# -le 2 ] || bad '`zepto test` takes a PATH and a FILTER, both may be left out; a FILTER of several words needs quotes'
    for a in "$@"; do
        case $a in -?*) bad "\`zepto test\` has no option $a" ;; esac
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
emit) echo 'zepto: `emit` printed the Go code of a program; since 0.2.7 the compiler makes machine code and there is none' >&2; exit 2 ;;
'') bad ;;
*) bad "there is no command \`$cmd\`" ;;
esac
