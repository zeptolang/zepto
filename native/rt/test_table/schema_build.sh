#!/bin/sh
# Builds harness_schema from the runtime:  schema_build.sh OUT [plain|gc|asan|cov]      CC=clang (macOS) or gcc (Linux)
#   gc:    collects every few KB, to find what the collector cannot see
#   cov:   counts the lines of schema.c and schema_types.c that ran (clang; LLVM_PROFILE_FILE)
#   asan:  AddressSanitizer and UndefinedBehaviorSanitizer; every block is a malloc of its own and the stack is the one of the system
# On macOS the few lines of assembly are rewritten for Mach-O; nothing else of the runtime changes.
set -e
out=$1 kind=${2:-plain}
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/rt/test_table" "$(dirname "$out")"
cp "${RT:-$here/..}"/*.c "$here"/../*.h "$t/rt" && cp "$here/harness_schema.c" "$t/rt/test_table"
python3 - "$t/rt" "$(uname -s)" "$kind" <<'PY'
import re, sys
d, system, kind = sys.argv[1:]
def edit(name, *pairs):
    s = open(f"{d}/{name}").read()
    for a, b in pairs:
        s, n = re.subn(a, b, s)
        assert n, (name, a)
    open(f"{d}/{name}", "w").write(s)
if system == "Darwin":
    edit("core.c", (r"\.globl (\w+)\\n\.hidden \w+\\n\.type \w+,%function\\n", r".globl _\1\\n.private_extern _\1\\n"), (r'"(rt_\w+):\\n"', r'"_\1:\\n"'),
         (r"adrp x9, rt_try_top\\n  add x9, x9, :lo12:rt_try_top", r"adrp x9, _rt_try_top@PAGE\\n  add x9, x9, _rt_try_top@PAGEOFF"),
         (r"adr %0, overflow_signal", r"adrp %0, _overflow_signal@PAGE\\n add %0, %0, _overflow_signal@PAGEOFF"),
         (r"adr %0, (linux_restorer|darwin_tramp)", r"adrp %0, \1@PAGE\\n add %0, %0, \1@PAGEOFF"))
    edit("gc.c", (r"\.globl rt_gc\\n\.hidden rt_gc\\n\.type rt_gc,%function\\n", r".globl _rt_gc\\n.private_extern _rt_gc\\n"), (r'"rt_gc:\\n"', r'"_rt_gc:\\n"'), (r"bl rt_gc_from", r"bl _rt_gc_from"))
if kind == "gc": edit("gc.c", (r"#define MIN_HEAP \(16ull << 20\)", "#define MIN_HEAP (1ull << 15)"), (r"threshold = live_bytes > MIN_HEAP \? live_bytes : MIN_HEAP", "threshold = live_bytes / 4 > MIN_HEAP ? live_bytes / 4 : MIN_HEAP"))
if kind == "asan":
    edit("gc.c", (r"void \*rt_alloc\(u64 size, int kind\) \{", "void *calloc(size_t, size_t);\nvoid *rt_alloc(u64 size, int kind) { return calloc(1, size); }\nvoid *unused_alloc(u64 size, int kind) {"))
    edit("core.c", (r"stack_lo = stack, stack_hi = stack \+ size;", "stack_hi = (u8 *)__builtin_frame_address(0) + 4096, stack_lo = stack_hi - (7 << 20);"), (r"    catch_overflow\(\);\n", "    (void)catch_overflow;\n"),
         (r"rt_call_on\(stack \+ size, run\);", "run();"), (r"\(\(i64\)1 << 63\)", "INT64_MIN"), (r"(?s)void \*memcpy\(void \*d, const void \*s, size_t n\) \{.*?\n(?=// --- output)", ""))
if kind == "cov": edit("sys.h", (r"static inline _Noreturn void sys_exit\(i64 code\) \{", "int __llvm_profile_write_file(void);\nstatic inline _Noreturn void sys_exit(i64 code) {\n    __llvm_profile_write_file();"))
PY
flags="-std=c11 -O2 -g -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -DZEPTO_RUNTIME_TESTS -Wall -Wextra -Werror"
[ "$kind" = asan ] && flags="$flags -O1 -fsanitize=address,undefined -fno-sanitize-recover=address -Wno-unused-parameter"
flags="$flags $MORE"
[ "$kind" = cov ] && cov="-fprofile-instr-generate -fcoverage-mapping -O0"
[ "$(uname -s)" = Darwin ] && flags="$flags -Wno-unused-command-line-argument"
for f in "$t"/rt/*.c "$t"/rt/test_table/harness_schema.c; do
    case $f in */schema*.c) more=$cov ;; *) more= ;; esac
    ${CC:-cc} $flags $more -c "$f" -o "$f.o" & pids="$pids $!"
done
for p in $pids; do wait $p; done
[ "$kind" = asan ] && link="-fsanitize=address,undefined"
[ "$kind" = cov ] && link="-fprofile-instr-generate"
${CC:-cc} $link -o "$out" "$t"/rt/*.o "$t"/rt/test_table/*.o
