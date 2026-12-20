#!/bin/sh
# The generator in Zepto (selfgen/, inside the whole compiler zc) against the generator in Go, program by
# program: the text of the module of `zepto build --native --emit-ir` byte for byte, or the same refusal
# (message and exit status). Sets: tests/ (with tests/native and its web services), examples/, self/,
# selfnative/ and the compiler zc itself, the programs written by models (zepto-bench/results next to the
# repository, or BENCH=DIR) and RANDOM_N random programs of tests/native/rand.py (default 3,000, seed
# SEED, default 7), one program per file.
#   bin/heavy selfgen/tests/diff.sh              everything (in the dev container)
#   SAMPLE=10 selfgen/tests/diff.sh              about 10 programs of each set
#   ONLY=tests selfgen/tests/diff.sh             one set
#   PART=K/N ...                                 the programs numbered K, K+N, K+2N, ... of each set, counted from 0 (0 <= K < N);
#                                                selfgen/tests/parts.sh N runs all N parts and counts them
#   BIN=1 ...                                    also cmp the executables of zc build and zepto build --native, both targets
# Exit status 1 on any difference (KEEP=DIR keeps the sources and both texts), 3 if all matched but the run
# was not complete (the last line says НЕПОЛНЫЙ ПРОГОН and why), 0 if complete and all the same.
cd "$(dirname "$0")/../.." || exit 2
mkdir -p build
CGO_ENABLED=0 go build -trimpath -o build/zepto . || exit 2
ZEPTO=build/zepto OUT=build/zc VIA=$VIA sh selfgen/build.sh build/zc-src || exit 2
if [ -z "$BENCH" ]; then
    for b in ../zepto-bench/results ../../zepto-bench/results; do [ -d "$b" ] && BENCH=$b && break; done
fi
set -- build/zepto build/zc --random "${RANDOM_N:-3000}" --seed "${SEED:-7}" --jobs "${JOBS:-3}"
[ -n "$BENCH" ] && set -- "$@" --bench "$BENCH"
[ -n "$SAMPLE" ] && set -- "$@" --sample "$SAMPLE"
[ -n "$KEEP" ] && set -- "$@" --keep "$KEEP"
[ -n "$ONLY" ] && set -- "$@" --only "$ONLY"
[ -n "$BIN" ] && set -- "$@" --bin "$BIN"
[ -n "$PART" ] && set -- "$@" --part "$PART"
exec python3 selfgen/tests/diff.py "$@"
