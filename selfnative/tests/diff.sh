#!/bin/sh
# The back half of the native compiler in Zepto (selfnative/) against the one in Go (native.Build),
# byte for byte, on every program that the Go generator builds into machine code, for Linux ARM64 and
# macOS ARM64: tests/ (with tests/native), examples/, self/ and selfnative/ themselves, the programs
# written by models (zepto-bench/results next to the repository, or BENCH=DIR) and the random
# programs of tests/native/rand.py (RANDOM_N=N of seed SEED, default 3,000 of seed 1, 50 to a file).
#   bin/heavy selfnative/tests/diff.sh             everything (in the dev container)
#   SAMPLE=10 selfnative/tests/diff.sh             about 10 programs of each set, for a quick look
# Prints "SET TARGET: совпало N из M" per set and target and the total. Exit status 1 on any difference
# (they are listed as DIFFERENT, KEEP=DIR keeps their texts and both files), 3 if all matched but the
# run was not complete (the last line says НЕПОЛНЫЙ ПРОГОН and why), 0 if complete and all the same.
cd "$(dirname "$0")/../.." || exit 2
mkdir -p build
CGO_ENABLED=0 go build -trimpath -o build/zepto . || exit 2
build/zepto build selfnative -o build/selfnative || exit 2
if [ -z "$BENCH" ]; then
    for b in ../zepto-bench/results ../../zepto-bench/results; do [ -d "$b" ] && BENCH=$b && break; done
fi
set -- build/zepto build/selfnative native/rt/rt_arm64.elf --random "${RANDOM_N:-3000}" --seed "${SEED:-1}" --jobs "${JOBS:-3}"
[ -n "$BENCH" ] && set -- "$@" --bench "$BENCH"
[ -n "$SAMPLE" ] && set -- "$@" --sample "$SAMPLE"
[ -n "$KEEP" ] && set -- "$@" --keep "$KEEP"
exec python3 selfnative/tests/diff.py "$@"
