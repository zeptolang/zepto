#!/bin/sh
# core_test.c for macOS (both processors, here) and Linux (both, in the container):   native/x86/core.sh   ends with CORE OK
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd); t=$root/build/x86-core
dx=${DX:-$root/../bin/dx}; [ -x "$dx" ] || dx=$root/../../bin/dx
rm -rf "$t"; mkdir -p "$t"; bad=0
over="fatal error: stack overflow (the calls are nested deeper than the stack of 1 GB allows)"
lld=${LLD:-$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld | head -1)}
cd "$t" || exit 1 # where an emulator may leave a core
for g in arm64-apple-darwin x86_64-apple-darwin aarch64-linux-gnu x86_64-linux-gnu; do
    sh "$here/rtlib.sh" $g "$t/$g.a" || exit 1
    F="-target $g -O2 -std=gnu11 -fno-strict-aliasing -fno-omit-frame-pointer -fno-stack-protector -ffreestanding -Wno-infinite-recursion -Wno-unknown-attributes"
    case $g in
    *apple*) run=; clang $F -mmacos-version-min=11 "$here/core_test.c" "$t/$g.a" -o "$t/$g" || exit 1 ;;
    *) run="$dx"; for f in core_test start; do clang $F -c "$here/$f.c" -o "$t/$f.o" || exit 1; done
        "$lld" -flavor gnu -static -z noexecstack -o "$t/$g" "$t/start.o" "$t/core_test.o" "$t/$g.a" || exit 1 ;;
    esac
    ask() { # case, stdout, stderr, status
        (${run:+"$run"} sh -c 'ulimit -c 0; ZEPTO_STACK_MB=64 "$0" "$1" > "$0.out" 2> "$0.err"; echo $? > "$0.status"' "$t/$g" "$1") 2> /dev/null
        [ "$(cat "$t/$g.out")" = "$2" ] && [ "$(grep -v 'Segmentation fault' "$t/$g.err" | head -5)" = "$3" ] && [ "$(cat "$t/$g.status")" = "$4" ] && return
        bad=1; echo "FAIL $g $1: status $(cat "$t/$g.status"), stdout $(head -c 300 "$t/$g.out"), stderr $(head -c 500 "$t/$g.err")"
    }
    ask t "" "runtime error: from leaf
    at x.zepto:10 in some_fn
    at x.zepto:11 in some_fn
    at x.zepto:12 in some_fn" 1
    ask r "registers after an error: ok
registers in a collection: ok" "" 0
    ask s "" "" 139 # an ordinary fault: the handler returns and the system ends the program (what was printed is lost)
    ask o before "$over" 2
    ask g before "$over" 2
    echo "$g: done"
done
[ $bad = 0 ] && echo "CORE OK" || echo "CORE FAILED"
exit $bad
