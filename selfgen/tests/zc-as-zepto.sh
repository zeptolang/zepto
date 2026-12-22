#!/bin/sh
# zc in place of zepto (zero Go compiler for all native/standalone commands):
#   build --native, run --native, test --native, check --native, backup, repair
# (also when ZEPTO_NATIVE=1). Uses $ZEPTO_ZC (or build/zc-darwin on macOS, build/zc on Linux),
# target $ZEPTO_TARGET (or host), runtime $ZEPTO_RT, TLS blob $ZEPTO_TLS.
# Non-native Go reference commands (e.g. `zepto build` without --native in webfetch.py) fall back to build/zepto.
root=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)  # also through a link (tests/native/diff.py keeps its caches next to it)
os=$(uname -s)
if [ -n "$ZEPTO_ZC" ]; then
    zc=$ZEPTO_ZC
elif [ "$os" = Darwin ] && [ -x "$root/build/zc-darwin" ]; then
    zc=$root/build/zc-darwin
else
    zc=$root/build/zc
fi
if [ -n "$ZEPTO_TARGET" ]; then
    target=$ZEPTO_TARGET
elif [ "$os" = Darwin ]; then
    target=darwin/arm64
else
    target=linux/arm64
fi
rt=${ZEPTO_RT:-$root/native/rt/rt_arm64.elf}
tls=${ZEPTO_TLS:-$root/native/rt/tls_arm64.elf}

print_usage() {
    cat >&2 <<'EOF'
usage:
  zepto build PATH [-o PROGRAM]   compile to a native program
  zepto run PATH [ARGS]           compile and run
  zepto check PATH                only report errors
  zepto check --json PATH         report them as one JSON list: file (from the folder of the program), line, col,
                                  severity, message, help, and where the repair is certain fix: text goes in place
                                  of what stands from line:col up to end_line:end_col
  zepto test [PATH] [FILTER]      run the tests of the program whose name contains FILTER
  zepto fmt PATH ...              rewrite files in the standard style
  zepto fmt --check PATH ...      list files that are not in the standard style
  zepto emit PATH                 print the generated Go code
  zepto backup DATA DEST          copy the data folder of a service, also while it runs
  zepto repair DATA               copy a damaged data file without the lines that cannot be read
  zepto version
PATH is a file FILE.zepto, or a folder: all .zepto files in it and its subfolders are one program.
EOF
}

cmd=$1
case "$cmd" in
    backup|repair)
        exec "$zc" "$@"
        ;;
    build|run|check|test)
        native=0
        if [ -n "$ZEPTO_NATIVE" ] && [ "$ZEPTO_NATIVE" != "0" ]; then
            native=1
        fi
        if [ "$native" = 0 ]; then
            seen_file=0
            i=0
            for arg in "$@"; do
                i=$((i + 1))
                [ "$i" = 1 ] && continue
                if [ "$arg" = "--native" ] && ! { [ "$cmd" = run ] && [ "$seen_file" = 1 ]; }; then
                    native=1
                    break
                fi
                case "$arg" in
                    -*) ;;
                    *) seen_file=1 ;;
                esac
            done
        fi
        if [ "$native" = 0 ]; then
            exec "$root/build/zepto" "$@"
        fi
        ;;
    *)
        exec "$root/build/zepto" "$@"
        ;;
esac

shift  # drop $cmd

if [ "$cmd" = build ]; then
    src="" out=""
    while [ $# -gt 0 ]; do
        case "$1" in
            --native) shift ;;
            -o) out=$2; shift 2 ;;
            *) [ -z "$src" ] && src=$1; shift ;;
        esac
    done
    if [ -z "$src" ]; then
        print_usage
        exit 2
    fi
    if [ -n "$out" ]; then
        exec "$zc" build "$src" -o "$out" --target "$target" --rt "$rt" --tls "$tls"
    else
        exec "$zc" build "$src" --target "$target" --rt "$rt" --tls "$tls"
    fi
fi

if [ "$cmd" = check ]; then
    src=""
    while [ $# -gt 0 ]; do
        case "$1" in
            --native) shift ;;
            *) [ -z "$src" ] && src=$1; shift ;;
        esac
    done
    if [ -z "$src" ]; then
        print_usage
        exit 2
    fi
    exec "$zc" emit-ir "$src" -o /dev/null --target "$target" --rt "$rt"
fi

if [ "$cmd" = run ]; then
    src=""
    while [ $# -gt 0 ]; do
        if [ -z "$src" ]; then
            case "$1" in
                --native) shift ;;
                -o) shift 2 ;;
                *) src=$1; shift; break ;;
            esac
        fi
    done
    if [ -z "$src" ]; then
        print_usage
        exit 2
    fi
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/zepto-zc-run.XXXXXX") || exit 2
    "$zc" build "$src" -o "$tmp/prog" --target "$target" --rt "$rt" --tls "$tls"
    rc=$?
    if [ "$rc" != 0 ]; then
        rm -rf "$tmp"
        exit "$rc"
    fi
    "$tmp/prog" "$@"
    rc=$?
    rm -rf "$tmp"
    exit "$rc"
fi

if [ "$cmd" = test ]; then
    n=0 a1="" a2=""
    while [ $# -gt 0 ]; do
        if [ "$1" = "--native" ]; then
            shift
            continue
        fi
        n=$((n + 1))
        if [ "$n" = 1 ]; then
            a1=$1
        elif [ "$n" = 2 ]; then
            a2=$1
        fi
        shift
    done
    if [ "$n" -gt 2 ]; then
        print_usage
        exit 2
    fi
    file="."
    has_filter=0
    filter=""
    if [ "$n" = 2 ]; then
        file=$a1
        has_filter=1
        filter=$a2
    elif [ "$n" = 1 ]; then
        if [ -e "$a1" ]; then
            file=$a1
        else
            case "$a1" in
                */*|*\\*|*.zepto)
                    printf 'zepto: no such file or folder: %s\n' "$a1" >&2
                    exit 2
                    ;;
                *)
                    has_filter=1
                    filter=$a1
                    esc=$(printf '%s' "$a1" | sed 's/\\/\\\\/g; s/"/\\"/g')
                    ZEPTO_TEST_NOTE=" (and \"$esc\" is no file or folder)"
                    export ZEPTO_TEST_NOTE
                    ;;
            esac
        fi
    fi
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/zepto-zc-test.XXXXXX") || exit 2
    "$zc" test "$file" -o "$tmp/prog" --target "$target" --rt "$rt" --tls "$tls"
    rc=$?
    if [ "$rc" != 0 ]; then
        rm -rf "$tmp"
        exit "$rc"
    fi
    if [ "$has_filter" = 1 ]; then
        "$tmp/prog" "$filter"
        rc=$?
    else
        "$tmp/prog"
        rc=$?
    fi
    rm -rf "$tmp"
    exit "$rc"
fi
