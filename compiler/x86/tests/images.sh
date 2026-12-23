#!/bin/sh
# zc refuses a runtime or a TLS blob that was made for the other processor.   usage: images.sh ZC     (from the root of the repository)
t=$(mktemp -d); trap 'rm -r "$t"' EXIT; bad=0
for target in darwin/arm64 linux/arm64 darwin/amd64 linux/amd64; do for r in arm64 amd64; do for l in arm64 amd64; do
    msg=$("$1" build tests/fake_fetch.zepto -o "$t/out" --target $target --rt native/rt/rt_$r.elf --tls native/rt/tls_$l.elf 2>&1); s=$?
    if [ $r != "${target#*/}" ]; then want="native: the runtime is not one for $target"; elif [ $l != "${target#*/}" ]; then want="native: the TLS blob is not one for $target"; else want=; fi
    [ "$msg" = "$want" ] && [ $s = "$([ -z "$want" ]; echo $?)" ] || { echo "FAIL $target, runtime $r, blob $l: status $s, $msg"; bad=1; }
done; done; done
[ $bad = 0 ] && echo "IMAGES OK" || { echo "IMAGES FAILED"; exit 1; }
