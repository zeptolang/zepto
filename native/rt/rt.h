// The C runtime of natively compiled Zepto programs.
//
// It is freestanding: no libc, no dynamic linking, and it must link with zero relocations (no
// static tables of pointers), so the same position-independent code serves Linux and macOS.
// Every Zepto value is one 64-bit word: an int, the bits of a float, 0/1 for a bool, or a pointer.
// The functions that a program calls give the results and the error messages of version 0.2.7 and before.
#ifndef ZEPTO_RT_H
#define ZEPTO_RT_H
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Nothing is exported: with hidden visibility the code refers to its data directly, without a GOT.
// (ZEPTO_RT_VISIBLE is for test harnesses that link parts of the runtime with libc.)
#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility push(hidden)
#endif

typedef int64_t i64;
typedef uint64_t u64;
typedef int32_t i32;
typedef uint32_t u32;
typedef uint8_t u8;
typedef uint16_t u16;
typedef double f64;
typedef __int128 i128;
typedef unsigned __int128 u128;

// A str is immutable. Several strings may share bytes (slices, s += x), so p may point into another block.
typedef struct Str {
    i64 len;
    const u8 *p;
} Str;

// A list. data may point into the middle of its block after pop(0).
typedef struct List {
    i64 len, cap;
    void *data;
    int esz;  // bytes per element: 8, or 1 for bool
    int kind; // of the data: SCAN or ATOMIC
} List;

// Reads a word with a load of its own. Compilers join the loads of two neighbours into one of 16 bytes (ldp). If one of the two
// was written a moment ago, the pair gets it from that store later than a load of this word alone would: after 7 cycles instead of
// 3 on an Apple M5, so an append took 1.6 ns, now 0.5. For a word beside one that the same loop writes at every turn.
#define LONE(x) (*(volatile __typeof__(x) *)&(x))

// A big integer: sign and magnitude, least significant limb first, no leading zero limbs; zero has n == 0.
typedef struct Big {
    i64 n;    // number of limbs
    i64 neg;  // 1 if negative
    u64 d[];
} Big;

// Inlined wherever the runtime calls it, in other files too: the images are built from all files as one module
// (native/x86/build.sh). GCC builds only the runtime of tests, file by file, and there it cannot be.
#ifdef __clang__
#define EVERYWHERE __attribute__((always_inline))
#else
#define EVERYWHERE
#endif

// --- memory (gc.c) ---
// Blocks are zero-filled and freed by the collector once nothing refers to them. The collector
// reads the stack, the registers and every SCAN block conservatively; a pointer to any byte of a
// block keeps it. ATOMIC blocks hold no pointers and are not read.
enum { SCAN = 0, ATOMIC = 1 };
EVERYWHERE void *rt_alloc(u64 size, int kind);
u64 rt_gives(u64 size); // the bytes that rt_alloc takes for a block of this size: whoever can use them all asks for so many
void rt_free_block(void *p, u64 size);
// rt_free gives back a block of rt_alloc(size) that nothing else can still use: at once, without a collection. Finding its page
// costs more than a small block is worth.
static inline void rt_free(void *p, u64 size) {
    if (size >= 128) rt_free_block(p, size);
}
void *rt_begins(void *p); // gc.c, and the next two
bool rt_extend(void *p, u64 size, u64 want);
void rt_carry(void *to, void *p, u64 n, u64 size);
// SCRATCH(name, bytes) is a block without pointers for the time until the function that takes it returns: name.p.
typedef struct Scratch {
    void *p;
    u64 size;
} Scratch;
static inline void scratch_end(Scratch *s) { rt_free(s->p, s->size); }
#define SCRATCH(name, bytes) \
    __attribute__((cleanup(scratch_end))) Scratch name; \
    name.size = (bytes), name.p = rt_alloc(name.size, ATOMIC)
// The memory of requests (gc.c). rt_arena_begin gives a request an arena of its own (or -1: then it
// allocates from the heap) and makes it the current one (rt_arena_cur); while rt_arena_on is set,
// rt_alloc takes blocks of up to 1 MB from the current arena. rt_arena_end(h), when nothing of the
// request is used any more (its answer has been turned into bytes; also after fail, a 400 or a 500),
// zeroes the arena and gives it back: nothing in it may be used afterwards. Several arenas may be held
// at once; whoever resumes a suspended request restores rt_arena_cur with its stack. rt_in_arena(p)
// says whether p lies in any arena (two comparisons over the whole reserved range). Code of the runtime
// that keeps something beyond the request (a cache, a buffer, a row of a table) allocates it with
// rt_arena_on switched off, or copies it out.
extern bool rt_arena_on;
extern bool rt_seen; // the route that runs has done something that no undo takes back: printed, written a file, changed a global variable, waited
extern i64 rt_arena_cur;
bool rt_in_arena(const void *p);
i64 rt_arena_begin(void);
void rt_arena_end(i64 h);

// --- coroutines and stacks (core.c, gc.c) ---
// Each live stack (main loop or coroutine) is registered with the collector; saved_sp is non-null
// while that stack is suspended inside rt_coro_switch, and 0 while it is executing.
typedef struct RtStack {
    u8 *hi;
    void *saved_sp;
    struct RtStack *prev, *next;
} RtStack;
void rt_gc_set_stack(u8 *top);
void rt_gc_stack_add(RtStack *s);
void rt_gc_stack_del(RtStack *s);
void rt_coro_switch(void **save_sp, void *to_sp);
void *rt_coro_prep(u8 *hi, void (*entry)(void *), void *arg);
void rt_catch_overflow(void);
extern u8 *rt_stack_lo, *rt_stack_hi;
extern u64 rt_stack_limit;
extern i64 rt_stack_overflows;

// --- strings (str.c) ---
Str *str_new(const u8 *p, i64 len);        // a copy of the bytes
EVERYWHERE Str *str_buf(i64 len, u8 **p);             // a new string whose bytes the caller fills in right away
Str *str_c(const char *s);                 // from a NUL-terminated C string
#define S(lit) str_new((const u8 *)(lit), sizeof(lit) - 1)

// --- lists, tuples, optionals (list.c) ---
// A list of strings, lists and other pointers has SCAN data; a list of ints, floats or bools ATOMIC data.
List *list_new(i64 len, i64 esz, int kind); // len zeroed elements
void list_push(List *l, u64 word);          // append to a list with esz 8; the data keeps the kind it was made with
// A tuple is a block of words, one per element, in order (a float as its bits): rt_alloc(8 * n, SCAN or ATOMIC).
// An optional is 0 for none. Otherwise, if its type is always a non-zero pointer (str, list, map, set,
// tuple, struct, enum, big, function), it is that pointer; an int?, float?, bool? or T?? is a box:
void *rt_box(u64 word); // a pointer to one word

// --- errors (core.c) ---
// fail raises a Zepto runtime error: caught by the nearest try, or printed as "runtime error: ..." with exit code 1.
_Noreturn void fail(Str *msg);
_Noreturn void failc(const char *msg);
// failf understands %d (i64), %s (Str *), %c (const char *) and %%.
_Noreturn void failf(const char *fmt, ...);
_Noreturn void overflow(void); // "integer overflow (use big for larger values)"
Str *rt_sprintf(const char *fmt, ...);     // the same directives

// --- libc stand-ins (core.c); the compiler may also call them by itself ---
void *memcpy(void *d, const void *s, size_t n);
void *memmove(void *d, const void *s, size_t n);
void *memset(void *d, int c, size_t n);
int memcmp(const void *a, const void *b, size_t n);

// Before a long job on much data. What earlier calls have left on the stack below would lie in the places of its frames that it
// has not written yet, and the collector would keep alive what it points to. The job itself must be a call of its own.
static __attribute__((noinline, unused)) void rt_stack_clear(void) {
    u8 old[8 << 10];
    memset(old, 0, sizeof old);
    __asm__ volatile("" : : "r"(old) : "memory");
}
static inline void rt_long_job(i64 bytes) {
    if (bytes >= 1 << 18) rt_stack_clear();
}
#define LONG_JOB __attribute__((noinline))

// --- big integers (big.c) ---
Big *bigOf(i64 a);
Big *bigLit(Str *s); // decimal, always valid
Big *bigAdd(Big *a, Big *b);
Big *bigSub(Big *a, Big *b);
Big *bigMul(Big *a, Big *b);
Big *bigDiv(Big *a, Big *b);  // floor, fails with "division by zero"
Big *bigMod(Big *a, Big *b);
Big *bigQuo(Big *a, Big *b);  // toward zero
Big *bigRem(Big *a, Big *b);
Big *bigPow(Big *a, Big *b);
Big *bigPowMod(Big *a, Big *b, Big *m);
Big *bigAnd(Big *a, Big *b);
Big *bigOr(Big *a, Big *b);
Big *bigXor(Big *a, Big *b);
Big *bigNot(Big *a);
Big *bigNeg(Big *a);
Big *bigAbs(Big *a);
Big *bigShl(Big *a, i64 n);
Big *bigShr(Big *a, i64 n);
Big *bigGCD(Big *a, Big *b);
Big *bigLCM(Big *a, Big *b);
Big *bigSqrt(Big *a);
i64 bigToInt(Big *a);
i64 wrap64(Big *a);
f64 bigToFloat(Big *a);
Big *floatToBig(f64 f);
Big *bigBase(Str *s, i64 base);
Big *strToBig(Str *s);
i64 cmpBig(Big *a, Big *b);   // -1, 0, 1
i64 bigSign(Big *a);
Big *bigRoundTo(Big *a, i64 n);
i64 roundIntTo(i64 a, i64 n);
Str *showBig(Big *a);
Str *bigText(Big *a, i64 base); // digits of |a| in lower case, like new(Big).Abs(a).Text(base)

// --- floats and text (float.c) ---
// formatFloat is strconv.FormatFloat(f, fmt, prec, 64) for fmt 'e', 'E', 'f'; prec -1 means the shortest text that reads back as f.
Str *formatFloat(f64 f, i64 fmt, i64 prec);
// rt_parse_float is strconv.ParseFloat(s, 64): it returns 0 for a correct number, 1 for one out of range (*out is then +-inf), 2 for bad syntax.
i64 rt_parse_float(const u8 *s, i64 n, f64 *out);
bool rt_short_float(const u8 *p, i64 n, f64 *out); // the same for most numbers; false: ask rt_parse_float
Str *showFloat(f64 f);
f64 roundTo(f64 f, i64 n);
u64 bigHash(Big *a);

// --- math (math.c): bit for bit what Go's math package returns on arm64 ---
f64 math_Sin(f64), math_Cos(f64), math_Tan(f64), math_Asin(f64), math_Acos(f64), math_Atan(f64), math_Atan2(f64, f64);
f64 math_Exp(f64), math_Log(f64), math_Log2(f64), math_Log10(f64), math_Pow(f64, f64), math_Mod(f64, f64);
f64 math_Floor(f64), math_Ceil(f64), math_Round(f64), math_RoundToEven(f64), math_Sqrt(f64), math_Abs(f64), math_Trunc(f64);

// --- testing (test_rt.c, core.c, web.c) ---
struct TryFrame;
extern bool rt_in_test;
extern void (*rt_tables_reset)(void);
extern void (*rt_fetch_reset)(void);
extern void (*rt_out_hook)(const u8 *p, i64 n);
extern void (*rt_err_log_hook)(const u8 *p, i64 n);
extern Str *rt_last_call;
extern i64 rt_fail_assert, rt_caught_assert;
extern struct TryFrame *rt_test_frame;
extern volatile i64 rt_test_timed_out;
void rt_globals_zero(void);
void rt_catch_alrm(void);
void web_call_reset(void);

#endif
