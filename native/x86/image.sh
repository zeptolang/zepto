#!/bin/sh
# The rule of native/rt/build.sh for x86-64: linked into one position-independent image the runtime needs nothing from
# outside and no relocations (no static tables of pointers), on Linux and macOS.   native/x86/image.sh [RT_DIR]   ends with IMAGE OK
here=$(cd "$(dirname "$0")" && pwd); rt=${1:-$here/../rt}
lld=${LLD:-$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld | head -1)}
readelf=$(ls "$HOME"/Library/Android/sdk/ndk/*/toolchains/llvm/prebuilt/*/bin/llvm-readelf | tail -1)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
bad=0
for g in x86_64-linux-gnu aarch64-linux-gnu; do
    sh "$here/rtlib.sh" $g "$t/$g.a" "$rt" || exit 1
    "$lld" -flavor gnu -pie --no-dynamic-linker --no-undefined -z noexecstack -z norelro -e rt_start --whole-archive "$t/$g.a" -o "$t/$g" || bad=1
    "$readelf" -rW "$t/$g" | tee "$t/rel" | grep -q 'There are no relocations' && echo "$g: no undefined symbols, no relocations, $("$readelf" -lW "$t/$g" | awk '$1 == "LOAD" {print $7 $8}' | tr '\n' ' ')" || { bad=1; head -8 "$t/rel"; }
done
for g in x86_64-apple-darwin arm64-apple-darwin; do
    sh "$here/rtlib.sh" $g "$t/$g.a" "$rt" || exit 1
    clang -target $g -mmacos-version-min=11 -dynamiclib -nostdlib -Wl,-all_load,-undefined,error "$t/$g.a" -lSystem -o "$t/$g" 2> "$t/err" || { bad=1; cat "$t/err"; }
    n=$(nm -u "$t/$g" | grep -v dyld_stub_binder | grep -c .); r=$(dyld_info -fixups "$t/$g" | grep -c rebase)
    echo "$g: $n symbols from outside, $r rebases"; [ "$n$r" = 00 ] || { bad=1; nm -u "$t/$g"; dyld_info -fixups "$t/$g" | head; }
done
[ $bad = 0 ] && echo "IMAGE OK" || echo "IMAGE FAILED"
exit $bad
