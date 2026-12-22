#!/bin/sh
# table.c against the tables of the last compiler written in Go: random scripts of operations, every answer must be the same.
#   run.sh path/to/zepto-026 [seeds=5] [lines=400]        (0.2.6, in the container: since 0.2.7 a program has table.c itself)
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") seeds=${2:-5} lines=${3:-400}
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir "$t/ref" && cp ref.zepto "$t/ref/main.zepto"
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -Wall -Wextra -Werror -DSTORE_POISON"
for f in ../*.c harness.c; do gcc $CFLAGS -c "$f" -o "$t/$(basename "$f" .c).o" & done
wait
gcc -o "$t/harness" "$t"/*.o || exit 1
bad=0
for s in $(seq "$seeds"); do
    python3 gen.py "$s" "$lines" > "$t/ref/script.txt"
    (cd "$t/ref" && "$zepto" test . 2>&1 | grep '^    > ') > "$t/want"
    "$t/harness" "$t/ref/script.txt" > "$t/got" || { echo "seed $s: the harness stopped"; bad=1; }
    "$t/harness" "$t/ref/script.txt" arena > "$t/arena" || { echo "seed $s: the harness stopped with arenas"; bad=1; }
    cmp -s "$t/got" "$t/arena" || { echo "seed $s DIFFERS with arenas"; diff "$t/got" "$t/arena" | head -4 | cut -c1-300; bad=1; }
    if cmp -s "$t/want" "$t/got"; then echo "seed $s: $(wc -l < "$t/got") routes agree, $(grep -c ' 409 ' "$t/got") refused"; else
        echo "seed $s DIFFERS"; diff "$t/want" "$t/got" | head -6 | cut -c1-400; bad=1; fi
done
[ $bad = 0 ] && echo "TABLE OK" || { echo "TABLE FAILED"; exit 1; }
