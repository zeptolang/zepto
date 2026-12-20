// Start-up, system calls, errors, output, and the int and float helpers of runtime/rt.go.
#include "desc.h"
#include "rt.h"
#include "sys.h"

i64 rt_os; // 0 Linux, 1 macOS

// --- libc stand-ins ---

void *memcpy(void *d, const void *s, size_t n) {
    u8 *a = d;
    const u8 *b = s;
    while (n >= 8) {
        u64 w;
        __builtin_memcpy(&w, b, 8);
        __builtin_memcpy(a, &w, 8);
        a += 8, b += 8, n -= 8;
    }
    while (n--) *a++ = *b++;
    return d;
}

void *memmove(void *d, const void *s, size_t n) {
    u8 *a = d;
    const u8 *b = s;
    if (a <= b || a >= b + n) return memcpy(d, s, n);
    a += n, b += n;
    while (n >= 8) {
        u64 w;
        a -= 8, b -= 8, n -= 8;
        __builtin_memcpy(&w, b, 8);
        __builtin_memcpy(a, &w, 8);
    }
    while (n--) *--a = *--b;
    return d;
}

void *memset(void *d, int c, size_t n) {
    u8 *a = d;
    u64 w = (u8)c * 0x0101010101010101ull;
    while (n >= 8) {
        __builtin_memcpy(a, &w, 8);
        a += 8, n -= 8;
    }
    while (n--) *a++ = (u8)c;
    return d;
}

int memcmp(const void *x, const void *y, size_t n) {
    const u8 *a = x, *b = y;
    for (size_t i = 0; i < n; i++)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

// --- output: stdout is buffered like bufio in rt.go ---

static u8 out_buf[1 << 16];
static i64 out_n;

static void write_all(i64 fd, const u8 *p, i64 n) {
    while (n > 0) {
        i64 w = sys_write(fd, p, n);
        if (w <= 0) {
            if (w == -4) continue; // EINTR
            return;
        }
        p += w, n -= w;
    }
}

void flushOut(void) {
    if (out_n > 0) write_all(1, out_buf, out_n);
    out_n = 0;
}

void rt_out(const u8 *p, i64 n) {
    if (n >= (i64)sizeof out_buf) {
        flushOut();
        write_all(1, p, n);
        return;
    }
    if (out_n + n > (i64)sizeof out_buf) flushOut();
    memcpy(out_buf + out_n, p, n);
    out_n += n;
}

void rt_out_str(Str *s) { rt_out(s->p, s->len); }

static i64 fmt_int(u8 *end, i64 v) { // writes backwards from end, returns the length
    u8 *p = end;
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    do {
        *--p = '0' + u % 10;
        u /= 10;
    } while (u);
    if (v < 0) *--p = '-';
    return end - p;
}

void rt_out_int(i64 v) {
    u8 b[24];
    i64 n = fmt_int(b + 24, v);
    rt_out(b + 24 - n, n);
}

void rt_out_bool(i64 v) {
    if (v) rt_out((const u8 *)"true", 4);
    else rt_out((const u8 *)"false", 5);
}

Str *showFloat(f64 f);

void rt_out_float(f64 f) { rt_out_str(showFloat(f)); }

void rt_err_str(Str *s) { write_all(2, s->p, s->len); }

Str *showInt(i64 v) {
    u8 b[24];
    i64 n = fmt_int(b + 24, v);
    return str_new(b + 24 - n, n);
}

Str *showBool(i64 v) { return v ? S("true") : S("false"); }

// --- errors and try ---

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12]; // x19..x30
    f64 d[8];  // d8..d15
} TryFrame;

TryFrame *rt_try_top;

// i64 rt_try_enter(TryFrame *f) returns 0 now, and the message (a Str *) when an error arrives.
// void rt_unwind(TryFrame *f, Str *msg) goes back to where f was entered.
__asm__(".text\n"
        ".globl rt_try_enter\n.hidden rt_try_enter\n.type rt_try_enter,%function\n"
        "rt_try_enter:\n"
        "  adrp x9, rt_try_top\n  add x9, x9, :lo12:rt_try_top\n"
        "  ldr x10, [x9]\n  str x10, [x0]\n  mov x10, sp\n  str x10, [x0, #8]\n"
        "  stp x19, x20, [x0, #16]\n  stp x21, x22, [x0, #32]\n  stp x23, x24, [x0, #48]\n"
        "  stp x25, x26, [x0, #64]\n  stp x27, x28, [x0, #80]\n  stp x29, x30, [x0, #96]\n"
        "  stp d8, d9, [x0, #112]\n  stp d10, d11, [x0, #128]\n  stp d12, d13, [x0, #144]\n  stp d14, d15, [x0, #160]\n"
        "  str x0, [x9]\n  mov x0, #0\n  ret\n"
        ".globl rt_unwind\n.hidden rt_unwind\n.type rt_unwind,%function\n"
        "rt_unwind:\n"
        "  ldp x19, x20, [x0, #16]\n  ldp x21, x22, [x0, #32]\n  ldp x23, x24, [x0, #48]\n"
        "  ldp x25, x26, [x0, #64]\n  ldp x27, x28, [x0, #80]\n  ldp x29, x30, [x0, #96]\n"
        "  ldp d8, d9, [x0, #112]\n  ldp d10, d11, [x0, #128]\n  ldp d12, d13, [x0, #144]\n  ldp d14, d15, [x0, #160]\n"
        "  ldr x10, [x0, #8]\n  mov sp, x10\n  mov x0, x1\n  ret\n"
        ".globl rt_call_on\n.hidden rt_call_on\n.type rt_call_on,%function\n"
        "rt_call_on:\n" // void rt_call_on(void *stack_top, void (*f)(void)): runs f on another stack, f does not return
        "  mov sp, x0\n  mov x29, #0\n  mov x30, #0\n  br x1\n");
_Noreturn void rt_unwind(TryFrame *f, Str *msg);
void rt_call_on(void *stack_top, void (*f)(void));

void rt_try_leave(TryFrame *f) { rt_try_top = f->prev; }

static bool gc_stats;
void rt_gc_stats(void);

_Noreturn void exit_(i64 code) {
    flushOut();
    if (gc_stats) rt_gc_stats();
    sys_exit(code);
}

static Str *trace(bool names, u64 *stop);

void rt_write_all(i64 fd, const u8 *p, i64 n) { write_all(fd, p, n); }

// A route runs in a try of the server (web.c): an error that ends it is answered with a status
// (failStatus), and one that is no error of a parameter is logged with the lines that led to it.
TryFrame *rt_route_frame;
Str *rt_route_trace;
u64 *rt_trace_stop;
i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;

_Noreturn void fail(Str *msg) {
    TryFrame *f = rt_try_top;
    rt_caught_status = rt_fail_status, rt_caught_has = rt_fail_has, rt_fail_status = rt_fail_has = 0;
    if (f) {
        if (f == rt_route_frame) rt_route_trace = trace(false, rt_trace_stop);
        rt_try_top = f->prev;
        rt_unwind(f, msg);
    }
    flushOut();
    write_all(2, (const u8 *)"runtime error: ", 15);
    write_all(2, msg->p, msg->len);
    write_all(2, (const u8 *)"\n", 1);
    Str *t = trace(true, 0);
    write_all(2, t->p, t->len);
    if (gc_stats) rt_gc_stats();
    sys_exit(1);
}

_Noreturn void failc(const char *msg) { fail(str_c(msg)); }

// A small formatter: %d (i64), %s (Str *), %c (const char *), %%.
static Str *vformat(const char *fmt, va_list ap) {
    i64 cap = 64, n = 0;
    u8 *b = rt_alloc(cap, ATOMIC);
    for (const char *f = fmt; *f; f++) {
        const u8 *piece = (const u8 *)f;
        i64 len = 1;
        u8 num[24];
        if (*f == '%') {
            f++;
            if (*f == 'd') {
                len = fmt_int(num + 24, va_arg(ap, i64));
                piece = num + 24 - len;
            } else if (*f == 's') {
                Str *s = va_arg(ap, Str *);
                piece = s->p, len = s->len;
            } else if (*f == 'c') {
                const char *s = va_arg(ap, const char *);
                piece = (const u8 *)s, len = 0;
                while (s[len]) len++;
            } else {
                piece = (const u8 *)f;
            }
        }
        if (n + len > cap) {
            while (n + len > cap) cap *= 2;
            u8 *nb = rt_alloc(cap, ATOMIC);
            memcpy(nb, b, n);
            b = nb;
        }
        memcpy(b + n, piece, len);
        n += len;
    }
    return str_new(b, n);
}

Str *rt_sprintf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    Str *s = vformat(fmt, ap);
    va_end(ap);
    return s;
}

_Noreturn void failf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    Str *s = vformat(fmt, ap);
    va_end(ap);
    fail(s);
}

_Noreturn void overflow(void) { failc("integer overflow (use big for larger values)"); }
// The text of Go's own index failure: a negative index is reported without the length.
_Noreturn void badIndex(i64 i, i64 n) {
    if (i < 0) failf("index out of range [%d]", i);
    failf("index out of range [%d] with length %d", i, n);
}
_Noreturn void rt_none(void) { failc("the value is none"); }
_Noreturn void rt_unreachable(void) { failc("unreachable"); }

// --- int ---

#define MIN64 ((i64)1 << 63)

i64 iadd(i64 a, i64 b) {
    i64 c;
    if (__builtin_add_overflow(a, b, &c)) overflow();
    return c;
}

i64 isub(i64 a, i64 b) {
    i64 c;
    if (__builtin_sub_overflow(a, b, &c)) overflow();
    return c;
}

i64 imul(i64 a, i64 b) {
    i64 c;
    if (__builtin_mul_overflow(a, b, &c)) overflow();
    return c;
}

i64 ineg(i64 a) {
    if (a == MIN64) overflow();
    return -a;
}

i64 iabs(i64 a) { return a < 0 ? ineg(a) : a; }

i64 iQuo(i64 a, i64 b) {
    if (a == MIN64 && b == -1) overflow();
    if (b == 0) failc("division by zero");
    return a / b;
}

i64 iRem(i64 a, i64 b) {
    if (b == 0) failc("division by zero");
    if (b == -1) return 0;
    return a % b;
}

i64 idiv(i64 a, i64 b) {
    i64 q = iQuo(a, b);
    if (b != -1 && a % b != 0 && (a < 0) != (b < 0)) q--;
    return q;
}

i64 imod(i64 a, i64 b) {
    i64 m = iRem(a, b);
    if (m != 0 && (m < 0) != (b < 0)) m += b;
    return m;
}

i64 ipow(i64 a, i64 b) {
    if (b < 0) failc("negative exponent for an integer power");
    i64 r = 1;
    for (;;) {
        if (b & 1) r = imul(r, a);
        if ((b >>= 1) == 0) return r;
        a = imul(a, a);
    }
}

// a * b % m for m < 2^63, without the 128-bit division of libgcc.
static u64 mulmod(u64 a, u64 b, u64 m) {
    u128 p = (u128)a * b;
    u64 lo = (u64)p, r = (u64)(p >> 64) % m;
    for (int i = 63; i >= 0; i--) {
        r = (r << 1) | ((lo >> i) & 1);
        if (r >= m) r -= m;
    }
    return r;
}

i64 ipowMod(i64 a, i64 b, i64 m) {
    if (b < 0 || m == 0) failc("pow(a, b, m) needs b >= 0 and m != 0");
    if (m < 0) { // the result has the sign of m, as in Python
        i64 r = ipowMod(a, b, ineg(m));
        return r != 0 ? r + m : 0;
    }
    u64 um = (u64)m, r = 1 % um, x = (u64)imod(a, m);
    for (; b > 0; b >>= 1) {
        if (b & 1) r = mulmod(r, x, um);
        x = mulmod(x, x, um);
    }
    return (i64)r;
}

i64 ishl(i64 a, i64 n) {
    if (n < 0) failc("negative shift count");
    if (a == 0) return 0;
    if (n > 63 || (i64)((u64)a << n) >> n != a) overflow();
    return (i64)((u64)a << n);
}

i64 ishr(i64 a, i64 n) {
    if (n < 0) failc("negative shift count");
    if (n > 63) return a < 0 ? -1 : 0;
    return a >> n;
}

i64 iGCD(i64 a, i64 b) {
    while (b != 0) {
        i64 t = b == -1 ? 0 : a % b;
        a = b, b = t;
    }
    return iabs(a);
}

i64 iLCM(i64 a, i64 b) {
    if (a == 0 || b == 0) return 0;
    i64 g = iGCD(a, b);
    return iabs(imul(g == -1 ? -a : a / g, b));
}

i64 isqrt(i64 a) {
    if (a < 0) failc("isqrt of a negative number");
    i64 r = (i64)__builtin_sqrt((f64)a);
    while (r > 3037000499 || r * r > a) r--;
    while (r < 3037000499 && (r + 1) * (r + 1) <= a) r++;
    return r;
}

i64 boolInt(i64 b) { return b != 0; }

// --- float ---

static bool isnan_(f64 f) { return f != f; }

f64 fdiv(f64 a, f64 b) {
    if (b == 0) failc("division by zero");
    return a / b;
}

static f64 copysign_(f64 x, f64 s) { return __builtin_copysign(x, s); }
static bool isinf_(f64 f) { return f - f != f - f && !isnan_(f); }

// fdivmod is a // b and a % b as Python computes them (rt.go).
static f64 fdivmod(f64 a, f64 b, f64 *mod) {
    if (b == 0) failc("division by zero");
    f64 m = math_Mod(a, b);
    f64 div = (a - m) / b;
    if (m != 0) {
        if ((b < 0) != (m < 0)) {
            m += b;
            div--;
        }
    } else {
        m = copysign_(0, b);
    }
    *mod = m;
    if (div != 0) {
        f64 whole = math_Floor(div);
        if (div - whole > 0.5) whole++;
        return whole;
    }
    return copysign_(0, a / b);
}

f64 fmod(f64 a, f64 b) {
    f64 m;
    fdivmod(a, b, &m);
    return m;
}

f64 ffloorDiv(f64 a, f64 b) {
    f64 m;
    return fdivmod(a, b, &m);
}

f64 fpow(f64 a, f64 b) {
    if (a == 0 && b < 0) failc("zero to a negative power");
    f64 r = math_Pow(a, b);
    if (isnan_(r) && !isnan_(a) && !isnan_(b)) failc("a negative number to a fractional power");
    if (isinf_(r) && !isinf_(a) && !isinf_(b)) failf("%s ** %s is too large for a float", showFloat(a), showFloat(b));
    return r;
}

// mathResult is rt.go's: a result that is not a number, or infinite, is an error unless an argument
// already was. n is the number of arguments (1 or 2).
f64 mathResult(f64 r, Str *name, i64 n, f64 x, f64 y) {
    if (!isnan_(r) && !isinf_(r)) return r;
    f64 xs[2] = {x, y};
    for (i64 i = 0; i < n; i++)
        if (isnan_(xs[i]) || (isinf_(xs[i]) && !isnan_(r))) return r;
    Str *shown = n == 1 ? showFloat(x) : rt_sprintf("%s, %s", showFloat(x), showFloat(y));
    if (isnan_(r) || !(name->len == 3 && memcmp(name->p, "exp", 3) == 0)) failf("%s(%s) is not defined", name, shown);
    failf("%s(%s) is too large for a float", name, shown);
}

// listAtCheck is the check of rt.go's listAt: an index that Go could compute when it compiles.
i64 listAtCheck(i64 i, i64 n) {
    if (i < 0 || i >= n) failf("index out of range [%d] with length %d", i, n);
    return i;
}

f64 fsqrt(f64 a) {
    if (a < 0) failc("sqrt of a negative number");
    return __builtin_sqrt(a);
}

i64 floatToInt(f64 f) {
    if (!(f >= -9223372036854775808.0 && f < 9223372036854775808.0)) failf("cannot convert %s to int", showFloat(f));
    return (i64)f;
}

i64 roundInt(f64 f) { return floatToInt(math_RoundToEven(f)); }

// --- start ---

typedef struct ProgInfo {
    void (*main)(void);
    void (*init)(void);
    u8 *globals, *globals_end;
    u8 *rtdata, *rtdata_end;
    i64 os;
    u8 *text;  // the code of the program
    u8 *lines; // the table of places of calls (native/link.go, lineTable)
} ProgInfo;

static ProgInfo prog;
static u8 *stack_lo, *stack_hi;

// trace gives "    at file:line in fn" for the calls that lead to the error, innermost first, as
// rt.go does: the return addresses on the chain of frame records that the table knows, at most 8.
// Without names it is runtime/web.go's zeptoTrace ("    at file:line"), up to the frame stop.
static Str *trace(bool names, u64 *stop) {
    Buf b = {0};
    if (!prog.lines) return buf_done(&b);
    u64 n = *(u64 *)prog.lines;
    const u32 *es = (const u32 *)(prog.lines + 8);
    const char *strs = (const char *)(es + 4 * n);
    u64 *fp = __builtin_frame_address(0);
    for (int shown = 0, steps = 0; shown < 8 && steps < 100000; steps++) {
        if ((u8 *)fp < stack_lo || (u8 *)fp >= stack_hi || ((u64)fp & 15) || (stop && fp >= stop)) break;
        u64 lr = fp[1];
        if (lr >= (u64)prog.text && (lr - (u64)prog.text) % 4 == 0) {
            u64 at = (lr - (u64)prog.text) / 4;
            u64 lo = 0, hi = n;
            while (lo < hi) {
                u64 m = (lo + hi) / 2;
                if (es[4 * m] < at) lo = m + 1;
                else hi = m;
            }
            if (lo < n && es[4 * lo] == at) {
                const char *file = strs + es[4 * lo + 2], *fn = strs + es[4 * lo + 3];
                Str *s = names ? rt_sprintf("    at %c:%d in %c\n", file, (i64)es[4 * lo + 1], fn) : rt_sprintf("    at %c:%d\n", file, (i64)es[4 * lo + 1]);
                buf_str(&b, s);
                shown++;
            }
        }
        u64 *next = (u64 *)fp[0];
        if (next <= fp) break;
        fp = next;
    }
    return buf_done(&b);
}
i64 rt_argc;
char **rt_argv, **rt_envp;
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *stack_top);

static void run(void) {
    prog.init();
    prog.main();
    exit_(0);
}

#define STACK_SIZE ((u64)1 << 30)

_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info) {
    prog = *info;
    rt_os = info->os;
    rt_argc = argc, rt_argv = argv, rt_envp = envp;
    for (char **e = envp; e && *e; e++)
        if (memcmp(*e, "ZEPTO_GC_STATS=1", 17) == 0) gc_stats = true;
    // Deep recursion is common in Zepto programs, so they run on a stack of their own; untouched pages cost nothing.
    u8 *stack = sys_mmap(STACK_SIZE);
    if (!stack) {
        write_all(2, (const u8 *)"zepto: cannot allocate the stack\n", 33);
        sys_exit(2);
    }
    // a guard below the stack: an endless recursion stops at it (SIGSEGV) instead of writing into other memory
    sys_call(226, 74, (i64)stack, 1 << 16, 0, 0, 0, 0); // mprotect(PROT_NONE)
    stack_lo = stack, stack_hi = stack + STACK_SIZE;
    rt_gc_init(prog.globals, prog.globals_end, prog.rtdata, prog.rtdata_end, stack + STACK_SIZE);
    rt_call_on(stack + STACK_SIZE, run);
    __builtin_unreachable();
}
