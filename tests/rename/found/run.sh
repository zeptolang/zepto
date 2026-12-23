#!/bin/sh
# run.sh PACKAGE [--release] [--target linux/amd64]   every program here and in ../compat must give its .out: what it prints, or the
# message with which it is refused. The programs in open.txt are known to be wrong and do not count. PACKAGE is an unpacked Zepto (bin/, lib/zepto/).
# RUN is a command that runs the finished programs, for another system: TMPDIR=$PWD/build RUN='../bin/dx timeout 20' sh run.sh PACKAGE --target linux/amd64
here=$(cd "$(dirname "$0")" && pwd)/; lib="$1/lib/zepto"; shift; rel= target=$(cat "$lib/TARGET"); bad=0
while [ $# -gt 0 ]; do case $1 in --release) rel=1;; --target) target=$2; shift;; esac; shift; done
t=$(mktemp -d "${TMPDIR:-/tmp}/found.XXXXXX"); trap 'rm -r -- "${t:?}"' EXIT
make() { # build|test FILE OUT
    if [ -n "$rel" ]; then sh "$lib/llvm.sh" "$1" "$2" "$3" "$target"
    else "$lib/zc" "$1" "$2" -o "$3" --target "$target" --rt "$lib/rt_${target#*/}.elf" --tls "$lib/tls_${target#*/}.elf"; fi; }
run() { ( ulimit -t 20; ulimit -f 65536; $RUN "$1" ) }  # a wrong program may never end
echo 'fn main() { print("up") }' > "$t/up.zepto"; make build "$t/up.zepto" "$t/up" >"$t/log" 2>&1 && [ "$(run "$t/up")" = up ] || { cat "$t/log"; echo "NO RESULT: this Zepto does not build a trivial program for $target"; exit 2; }
for f in "$here"*.zepto "$here"../compat/*.zepto; do
    n=$(basename "$f" .zepto); verb=build; grep -q '^test ' "$f" && verb=test
    if make $verb "$f" "$t/$n" >"$t/log" 2>&1; then run "$t/$n" >"$t/out" 2>&1; code=$?; else code=build; cp "$t/log" "$t/out"; fi
    open=; grep -qx "$n" "${here}open.txt" && open=1
    if cmp -s "$t/out" "${f%.zepto}.out"; then echo "ok    $n${open:+ (repaired: take it out of open.txt)}"
    elif [ -n "$open" ]; then echo "open  $n ($code)"
    else bad=1; echo "WRONG $n ($code)"; head -c 300 "$t/out" | head -4 | sed 's/^/      /'; fi
done
[ $bad = 0 ] && echo "FOUND OK" || echo "FOUND WRONG"; exit $bad
