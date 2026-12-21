#!/bin/sh
# Builds an acceptance test binary against native/rt/*.c without modifying the repo.
# Usage: build.sh SRC.c OUT [plain|gc|asan|fault]
# Set CC=clang (macOS default) or CC=gcc (Linux).
set -e
src=$1 out=$2 kind=${3:-plain}
here=$(cd "$(dirname "$0")" && pwd)
rt=$(cd "$here/.." && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT

mkdir -p "$t/rt" "$(dirname "$out")"
cp "$rt"/*.c "$rt"/*.h "$t/rt/"
cp "$here"/*.h "$t/rt/" 2>/dev/null || true
cp "$src" "$t/rt/test_main.c"

python3 - "$t/rt" "$(uname -s)" "$kind" <<'PY'
import re, sys
d, system, kind = sys.argv[1:]

def edit(name, *pairs):
    path = f"{d}/{name}"
    s = open(path).read()
    for a, b in pairs:
        s, n = re.subn(a, b, s)
        assert n, f"pattern not matched in {name}: {a}"
    open(path, "w").write(s)

if system == "Darwin":
    edit("core.c",
        (r"\.globl (\w+)\\n\.hidden \w+\\n\.type \w+,%function\\n", r".globl _\1\\n.private_extern _\1\\n"),
        (r'"(rt_\w+):\\n"', r'"_\1:\\n"'),
        (r"adrp x9, rt_try_top\\n  add x9, x9, :lo12:rt_try_top",
         r"adrp x9, _rt_try_top@PAGE\\n  add x9, x9, _rt_try_top@PAGEOFF"),
        (r"adr %0, overflow_signal",
         r"adrp %0, _overflow_signal@PAGE\\n add %0, %0, _overflow_signal@PAGEOFF"),
        (r"adr %0, (linux_restorer|darwin_tramp)",
         r"adrp %0, \1@PAGE\\n add %0, %0, \1@PAGEOFF"))
    edit("gc.c",
        (r"\.globl rt_gc\\n\.hidden rt_gc\\n\.type rt_gc,%function\\n",
         r".globl _rt_gc\\n.private_extern _rt_gc\\n"),
        (r'"rt_gc:\\n"', r'"_rt_gc:\\n"'),
        (r"bl rt_gc_from", r"bl _rt_gc_from"))

if kind == "gc":
    edit("gc.c",
        (r"#define MIN_HEAP \(16ull << 20\)", "#define MIN_HEAP (1ull << 15)"),
        (r"threshold = live_bytes > MIN_HEAP \? live_bytes : MIN_HEAP",
         "threshold = live_bytes / 4 > MIN_HEAP ? live_bytes / 4 : MIN_HEAP"))

if kind == "asan":
    edit("gc.c",
        (r"void \*rt_alloc\(u64 size, int kind\) \{",
         "void *calloc(size_t, size_t);\nvoid *rt_alloc(u64 size, int kind) { return calloc(1, size ? size : 1); }\nvoid *unused_alloc(u64 size, int kind) {"))
    edit("core.c",
        (r"stack_lo = stack, stack_hi = stack \+ size;",
         "stack_hi = (u8 *)__builtin_frame_address(0) + 4096, stack_lo = stack_hi - (7 << 20);"),
        (r"    catch_overflow\(\);\n", "    (void)catch_overflow;\n"),
        (r"rt_call_on\(stack \+ size, run\);", "run();"),
        (r"\(\(i64\)1 << 63\)", "INT64_MIN"),
        (r"(?s)void \*memcpy\(void \*d, const void \*s, size_t n\) \{.*?\n(?=// --- output)", ""))

if kind == "fault":
    # Intercept file I/O syscalls in journal.c and schema.c (never modifying schema logic)
    edit("journal.c",
        (r"i64 write_fully\(i64 fd, const u8 \*p, i64 n\) \{",
         "i64 fi_write(i64 fd, const u8 *p, i64 n);\ni64 write_fully(i64 fd, const u8 *p, i64 n) {"),
        (r"i64 w = sys_write\(fd, p, n < MAX_RW \? n : MAX_RW\);",
         "i64 w = fi_write(fd, p, n < MAX_RW ? n : MAX_RW);"),
        (r"i64 sys_fsync\(i64 fd\) \{",
         "i64 fi_fsync_hook(i64 fd);\ni64 sys_fsync(i64 fd) {\n    i64 _fi = fi_fsync_hook(fd);\n    if (_fi != 1) return _fi;"),
        (r"i64 sys_rename\(const char \*from, const char \*to\) \{",
         "i64 fi_rename_hook(const char *from, const char *to);\ni64 sys_rename(const char *from, const char *to) {\n    i64 _fi = fi_rename_hook(from, to);\n    if (_fi != 1) return _fi;"))
    edit("schema.c",
        (r"static Str \*read_at\(i64 fd, Str \*path, Place at\) \{",
         "i64 fi_pread(i64 fd, u8 *b, i64 n, i64 off);\nstatic Str *read_at(i64 fd, Str *path, Place at) {"),
        (r"i64 r = sys_call\(67, 153, fd, \(i64\)\(b \+ n\), at\.len - n, at\.off \+ n, 0, 0\); // pread",
         "i64 r = fi_pread(fd, b + n, at.len - n, at.off + n);"),
        (r"static i64 read_some\(i64 fd, u8 \*b, i64 n\) \{",
         "i64 fi_read(i64 fd, u8 *b, i64 n);\nstatic i64 read_some(i64 fd, u8 *b, i64 n) {"),
        (r"i64 r = sys_read\(fd, b \+ got, n - got\);",
         "i64 r = fi_read(fd, b + got, n - got);"))
PY

flags="-std=c11 -O2 -g -fno-builtin-printf -fPIC -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -DZEPTO_RUNTIME_TESTS -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror"
if [ "$kind" = asan ]; then
    flags="$flags -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -Wno-unused-parameter"
fi
[ "$(uname -s)" = Darwin ] && flags="$flags -Wno-unused-command-line-argument"

rt_flags="$flags -ffreestanding -fvisibility=hidden"
# Note: test_main.c uses libc headers (stdio/stdlib/unistd/etc.) so compile it without -ffreestanding
objs=""
pids=""
for f in "$t"/rt/*.c; do
    base=$(basename "$f")
    if [ "$base" = "test_main.c" ]; then
        ${CC:-cc} $flags -D_GNU_SOURCE -Wno-unused-function -c "$f" -o "$f.o" &
    else
        ${CC:-cc} $rt_flags -c "$f" -o "$f.o" &
    fi
    pids="$pids $!"
    objs="$objs $f.o"
done
fail=0
for p in $pids; do wait "$p" || fail=1; done
[ "$fail" = 0 ] || exit 1

link=""
[ "$kind" = asan ] && link="-fsanitize=address,undefined"
${CC:-cc} $link -o "$out" $objs
