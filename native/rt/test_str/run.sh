#!/bin/sh
# Tests native/rt/strings.c and native/rt/fmt.c against Go (strings, unicode, strconv, and the runtime of Zepto 0.2.6), on
# Linux ARM64 with GCC:   sh native/rt/test_str/run.sh
# cases.gz has the answers of Go 1.27 to the cases of the generator in this folder of version 0.2.7 (-seed 1 -n 1500)
# and every character that has a case. In 256 of them, at the end, Zepto has rules of its own, those of Python: `1_000`,
# str.splitlines, how text with invisible characters is shown, zeros before a number with commas. They hold what this
# runtime answers; the 120 that a program can ask are the same in Zepto 0.2.6, and tests/diff_python.py compares formats.
# STR_SRC is the folder with strings.c and fmt.c: by default native/rt, or this folder while they
# wait there for list.c (list_new, list_push, rt_box), without which the runtime blob cannot link.
# The last line is STR OK or STR FAILED.
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
src=..
[ -f ../strings.c ] || src=.
src=${STR_SRC:-$src}
status=0
start=$(date +%s)
elapsed() { echo "($(($(date +%s) - start)) s)"; }
failed() {
    echo "FAILED: $*"
    status=1
}

# The flags of the real runtime build.
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector"
WARN="-Wall -Wextra -Werror"
INC="-I$src -I.."
for f in strings fmt; do
    gcc $CFLAGS $WARN $INC -c "$src/$f.c" -o "$t/$f.o" || failed "cannot compile $f.c"
done
for f in big float math; do
    gcc $CFLAGS $WARN -c ../$f.c -o "$t/$f.o" || failed "cannot compile $f.c"
done

# 1. Undefined symbols: only what rt.h and strings.h declare.
allowed="rt_alloc str_new str_buf str_c fail failc failf rt_sprintf memcpy memmove memset memcmp list_new list_push rt_box
    bigOf bigToInt bigSign bigText formatFloat showFloat rt_parse_float rt_short_float rt_same_bytes strEq
    rt_pad rt_runecount rt_cat chr str_upper strRuneLen strSub rt_arena_on
    text_own rt_free_block rt_stack_hi"
for f in strings fmt; do
    for s in $(nm -u "$t/$f.o" | awk '{print $2}'); do
        case " $(echo $allowed) " in
        *" $s "*) ;;
        *) failed "$f.o needs $s, which the runtime does not have" ;;
        esac
    done
    echo "$f.o needs: $(nm -u "$t/$f.o" | awk '{print $2}' | tr '\n' ' ')"
done

# 2. No relocations: link both objects with stand-ins for what they need into a shared object.
# (rt.h makes every symbol hidden, so nothing may stay undefined; as in the runtime blob, calls
# between hidden functions need no relocation, and any R_AARCH64 entry means pointers in data.)
ld -r -o "$t/both.o" "$t/strings.o" "$t/fmt.o" || failed "cannot link strings.o and fmt.o"
for s in $(nm -u "$t/both.o" | awk '{print $2}'); do
    case $s in
    rt_stack_hi) echo "unsigned char *$s;" ;; # a variable: code expects it at an address that 8 divides
    *) echo "void $s(void) {}" ;;
    esac
done >"$t/stubs.c"
if gcc $CFLAGS -c "$t/stubs.c" -o "$t/stubs.o" && gcc -shared -nostdlib -o "$t/str.so" "$t/strings.o" "$t/fmt.o" "$t/stubs.o"; then
    echo "relocations in a shared link: $(readelf -rW "$t/str.so" | awk '$3 ~ /^R_/' | wc -l)"
    if readelf -rW "$t/str.so" | awk '$3 ~ /^R_/' | grep .; then
        failed "the objects need relocations"
    fi
    size -A "$t/strings.o" "$t/fmt.o" | awk '$1 ~ /^\.data/ && $2 > 0 {print "FAILED: initialized writable data in " $1; bad = 1} END {exit bad}' ||
        status=1
    echo "writable data: $(size -A "$t/strings.o" | awk '$1 ~ /^\.(data|bss)/ {printf "%s %s ", $1, $2}')"
else
    failed "cannot link a shared object"
fi

# 3. The hosted harness.
gcc -std=c11 -O2 -fno-tree-loop-distribute-patterns -fno-builtin -Wall -Wextra -Werror $INC -c harness.c -o "$t/harness.o" &&
    gcc -o "$t/harness" "$t/harness.o" "$t/strings.o" "$t/fmt.o" "$t/big.o" "$t/float.o" "$t/math.o" -lm ||
    failed "cannot build the harness"

# The harness must notice wrong answers: three wrong cases.
if [ $status -eq 0 ]; then
    printf 'x\tquote\t-61\ts2761\nx\tstr_find\t-61\t-62\ti0\nx\tchr\t-1\ts\nEND\n' | "$t/harness" >"$t/wrong"
    grep -q '^total 3 cases, 3 mismatches$' "$t/wrong" || {
        cat "$t/wrong"
        failed "the harness does not notice wrong answers"
    }
fi

# 4. Every case, byte for byte.
if [ $status -eq 0 ]; then
    echo "== cases $(elapsed)"
    gzip -dc cases.gz | "$t/harness" || failed "mismatches"
fi

# 5. The same, with the address and undefined-behaviour sanitizers.
if [ $status -eq 0 ]; then
    echo "== sanitizers $(elapsed)"
    SAN="-fsanitize=address,undefined -fno-sanitize-recover=all -g"
    for f in strings fmt; do
        gcc $CFLAGS $WARN $INC $SAN -c "$src/$f.c" -o "$t/san-$f.o" || failed "cannot compile $f.c with sanitizers"
    done
    gcc -std=c11 -O1 -fno-tree-loop-distribute-patterns -fno-builtin $SAN $INC -Wall -Wextra -c harness.c -o "$t/san-harness.o" &&
        gcc $SAN -o "$t/san-harness" "$t/san-harness.o" "$t/san-strings.o" "$t/san-fmt.o" "$t/big.o" "$t/float.o" "$t/math.o" -lm ||
        failed "cannot build the sanitizer harness"
    if [ $status -eq 0 ]; then
        gzip -dc cases.gz | ASAN_OPTIONS=detect_leaks=0 "$t/san-harness" ||
            failed "sanitizer run"
    fi
fi

if [ $status -eq 0 ]; then
    echo "all done $(elapsed)"
    echo "STR OK"
else
    echo "STR FAILED"
fi
exit $status
