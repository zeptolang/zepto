// Start-up, system calls, errors, output, and the int and float helpers of runtime/rt.go.
#include "desc.h"
#include "fetch.h"
#include "copy.h"
#include "limit.h"
#include "record.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"
#include "table.h"

i64 rt_os; // 0 Linux, 1 macOS

// --- libc stand-ins ---
#ifndef ZEPTO_RT_VISIBLE

static inline void memset_impl(void *d, int c, size_t n) {
    u8 *a = d;
    u64 w = (u8)c * 0x0101010101010101ull;
    if (n <= 16) {
        if (n >= 8) {
            __builtin_memcpy(a, &w, 8);
            __builtin_memcpy(a + n - 8, &w, 8);
            return;
        }
        if (n >= 4) {
            u32 w32 = (u32)w;
            __builtin_memcpy(a, &w32, 4);
            __builtin_memcpy(a + n - 4, &w32, 4);
            return;
        }
        if (n >= 2) {
            u16 w16 = (u16)w;
            __builtin_memcpy(a, &w16, 2);
            __builtin_memcpy(a + n - 2, &w16, 2);
            return;
        }
        if (n) *a = (u8)c;
        return;
    }
    if (n <= 32) {
        __builtin_memcpy(a, &w, 8);
        __builtin_memcpy(a + 8, &w, 8);
        __builtin_memcpy(a + n - 16, &w, 8);
        __builtin_memcpy(a + n - 8, &w, 8);
        return;
    }
    u8 *end = a + n;
    for (u8 *e = end - 32; a < e; a += 32) {
        __builtin_memcpy(a, &w, 8);
        __builtin_memcpy(a + 8, &w, 8);
        __builtin_memcpy(a + 16, &w, 8);
        __builtin_memcpy(a + 24, &w, 8);
    }
    __builtin_memcpy(end - 32, &w, 8);
    __builtin_memcpy(end - 24, &w, 8);
    __builtin_memcpy(end - 16, &w, 8);
    __builtin_memcpy(end - 8, &w, 8);
}

void *memcpy(void *d, const void *s, size_t n) {
    u8 *a = d;
    const u8 *b = s;
    if (n <= 16) {
        if (n >= 8) {
            u64 w0, w1;
            __builtin_memcpy(&w0, b, 8);
            __builtin_memcpy(&w1, b + n - 8, 8);
            __builtin_memcpy(a, &w0, 8);
            __builtin_memcpy(a + n - 8, &w1, 8);
            return d;
        }
        if (n >= 4) {
            u32 w0, w1;
            __builtin_memcpy(&w0, b, 4);
            __builtin_memcpy(&w1, b + n - 4, 4);
            __builtin_memcpy(a, &w0, 4);
            __builtin_memcpy(a + n - 4, &w1, 4);
            return d;
        }
        if (n >= 2) {
            u16 w0, w1;
            __builtin_memcpy(&w0, b, 2);
            __builtin_memcpy(&w1, b + n - 2, 2);
            __builtin_memcpy(a, &w0, 2);
            __builtin_memcpy(a + n - 2, &w1, 2);
            return d;
        }
        if (n) *a = *b;
        return d;
    }
    if (n <= 32) {
        u64 w0, w1, w2, w3;
        __builtin_memcpy(&w0, b, 8);
        __builtin_memcpy(&w1, b + 8, 8);
        __builtin_memcpy(&w2, b + n - 16, 8);
        __builtin_memcpy(&w3, b + n - 8, 8);
        __builtin_memcpy(a, &w0, 8);
        __builtin_memcpy(a + 8, &w1, 8);
        __builtin_memcpy(a + n - 16, &w2, 8);
        __builtin_memcpy(a + n - 8, &w3, 8);
        return d;
    }
    u8 *end = a + n;
    const u8 *send = b + n;
    for (u8 *e = end - 32; a < e; a += 32, b += 32) {
        u64 w0, w1, w2, w3;
        __builtin_memcpy(&w0, b, 8);
        __builtin_memcpy(&w1, b + 8, 8);
        __builtin_memcpy(&w2, b + 16, 8);
        __builtin_memcpy(&w3, b + 24, 8);
        __builtin_memcpy(a, &w0, 8);
        __builtin_memcpy(a + 8, &w1, 8);
        __builtin_memcpy(a + 16, &w2, 8);
        __builtin_memcpy(a + 24, &w3, 8);
    }
    u64 w0, w1, w2, w3;
    __builtin_memcpy(&w0, send - 32, 8);
    __builtin_memcpy(&w1, send - 24, 8);
    __builtin_memcpy(&w2, send - 16, 8);
    __builtin_memcpy(&w3, send - 8, 8);
    __builtin_memcpy(end - 32, &w0, 8);
    __builtin_memcpy(end - 24, &w1, 8);
    __builtin_memcpy(end - 16, &w2, 8);
    __builtin_memcpy(end - 8, &w3, 8);
    return d;
}

void *memmove(void *d, const void *s, size_t n) {
    u8 *a = d;
    const u8 *b = s;
    uintptr_t ua = (uintptr_t)a, ub = (uintptr_t)b;
    if (n == 0 || ua == ub) return d;
    if ((ua > ub && ua - ub >= n) || (ub > ua && ub - ua >= n)) return memcpy(d, s, n);
    if (ua < ub) {
        if (ub - ua >= 8) {
            while (n >= 8) {
                u64 w;
                __builtin_memcpy(&w, b, 8);
                __builtin_memcpy(a, &w, 8);
                a += 8, b += 8, n -= 8;
            }
        }
        while (n--) *a++ = *b++;
        return d;
    }
    a += n, b += n;
    if (ua - ub >= 8) {
        while (n >= 8) {
            u64 w;
            a -= 8, b -= 8, n -= 8;
            __builtin_memcpy(&w, b, 8);
            __builtin_memcpy(a, &w, 8);
        }
    }
    while (n--) *--a = *--b;
    return d;
}

void *memset(void *d, int c, size_t n) {
    memset_impl(d, c, n);
    return d;
}

int memcmp(const void *x, const void *y, size_t n) {
    const u8 *a = x, *b = y;
    if (n == 0) return 0;
    if (a[0] != b[0]) return a[0] < b[0] ? -1 : 1;
    if (n == 1) return 0;
    if (n >= 8) {
        for (; n >= 8; a += 8, b += 8, n -= 8) {
            u64 p, q;
            __builtin_memcpy(&p, a, 8);
            __builtin_memcpy(&q, b, 8);
            if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
                p = __builtin_bswap64(p);
                q = __builtin_bswap64(q);
#endif
                return p < q ? -1 : 1;
            }
        }
        if (n == 0) return 0;
        u64 p, q;
        __builtin_memcpy(&p, a + n - 8, 8);
        __builtin_memcpy(&q, b + n - 8, 8);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap64(p);
            q = __builtin_bswap64(q);
#endif
            return p < q ? -1 : 1;
        }
        return 0;
    }
    if (n >= 4) {
        u32 p, q;
        __builtin_memcpy(&p, a, 4);
        __builtin_memcpy(&q, b, 4);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap32(p);
            q = __builtin_bswap32(q);
#endif
            return p < q ? -1 : 1;
        }
        __builtin_memcpy(&p, a + n - 4, 4);
        __builtin_memcpy(&q, b + n - 4, 4);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap32(p);
            q = __builtin_bswap32(q);
#endif
            return p < q ? -1 : 1;
        }
        return 0;
    }
    for (size_t i = 0; i < n; i++)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

#ifdef __APPLE__
void bzero(void *d, size_t n) { memset_impl(d, 0, n); }
void __bzero(void *d, size_t n) { memset_impl(d, 0, n); }
#endif

#endif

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

void (*rt_out_hook)(const u8 *p, i64 n);
bool rt_seen;
void rt_mark(void) { rt_seen = true; } // the program calls it where it may change a global variable (selfgen/web.zepto)

static __attribute__((noinline)) void out_full(const u8 *p, i64 n) { // rt_out when the buffer has no room for p
    flushOut();
    if (n >= (i64)sizeof out_buf) {
        write_all(1, p, n);
        return;
    }
    memcpy(out_buf, p, n);
    out_n = n;
}

void rt_out(const u8 *p, i64 n) {
    rt_seen = true;
    if (rt_out_hook) {
        rt_out_hook(p, n);
        return;
    }
    i64 at = out_n;
    if (n >= (i64)sizeof out_buf || at + n > (i64)sizeof out_buf) {
        out_full(p, n);
        return;
    }
    out_n = at + n;
    memcpy(out_buf + at, p, n); // the last thing it does: so no compiler has to save a register for it
}

void rt_out_str(Str *s) { rt_out(s->p, s->len); }

static const char digits200[201] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static i64 fmt_int(u8 *end, i64 v) { // writes backwards from end, returns the length
    u8 *p = end;
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    while (u >= 100) {
        u64 q = u / 100;
        u64 r = (u - q * 100) * 2;
        u = q;
        p -= 2;
        p[0] = (u8)digits200[r];
        p[1] = (u8)digits200[r + 1];
    }
    if (u >= 10) {
        u64 r = u * 2;
        p -= 2;
        p[0] = (u8)digits200[r];
        p[1] = (u8)digits200[r + 1];
    } else {
        *--p = (u8)('0' + u);
    }
    if (v < 0) *--p = '-';
    return end - p;
}

static const u64 powers10[20] = {
    1ull, 10ull, 100ull, 1000ull, 10000ull, 100000ull, 1000000ull, 10000000ull, 100000000ull, 1000000000ull, 10000000000ull,
    100000000000ull, 1000000000000ull, 10000000000000ull, 100000000000000ull, 1000000000000000ull, 10000000000000000ull,
    100000000000000000ull, 1000000000000000000ull, 10000000000000000000ull};
static i64 int_len(i64 v) { // of its text
    u64 u = (v < 0 ? 0 - (u64)v : (u64)v) | 1; // 0 has one digit too; no power of ten above 1 is odd
    i64 t = (64 - __builtin_clzll(u)) * 1233 >> 12;
    return t + (u >= powers10[t]) + (v < 0);
}

// The digits of v < 10^8 as one word, the first one in the lowest byte: 4 + 4 digits, then 2 + 2, then 1 + 1, side by side.
static u64 digits8(u64 v) {
    u64 high = v / 10000, x = high | (v - high * 10000) << 32;
    u64 q = (x * 10486 >> 20) & 0x0000007F0000007Full;
    x = q | (x - q * 100) << 16;
    q = (x * 103 >> 10) & 0x000F000F000F000Full;
    return q | (x - q * 10) << 8;
}

// The length of the text of v >= 100 or v < 0, and in *w this text if it has at most eight digits and no sign, else 0.
static i64 long_int_text(i64 v, u64 *w) {
    if ((u64)v >= 100000000) return *w = 0, int_len(v);
    u64 d = digits8((u64)v);
    i64 zeros = __builtin_ctzll(d | 1ull << 63) & ~7;
    *w = (d | 0x3030303030303030ull) >> zeros;
    return 8 - (zeros >> 3);
}
static i64 put_int(u8 *q, i64 v) { // returns the length
    i64 k = int_len(v);
    fmt_int(q + k, v);
    return k;
}

void rt_out_int(i64 v) {
    u8 b[24];
    i64 n = fmt_int(b + 24, v);
    rt_out(b + 24 - n, n);
}

// The length of the text of v, and in *w this text, its first byte lowest, if it is short, else 0.
static i64 int_text(i64 v, u64 *w) {
    if ((u64)v < 10) return *w = '0' + (u64)v, 1;
    if ((u64)v >= 100) return long_int_text(v, w);
    u64 t = (u64)v * 103 >> 10;
    *w = (t | ((u64)v - 10 * t) << 8) + 0x3030;
    return 2;
}
static i64 word_len(u64 w) { return 8 - (__builtin_clzll(w) >> 3); }
// Writes the k bytes of w; up to `end` more may be written, what follows comes later.
static void put_word(u8 *q, const u8 *end, u64 w, i64 k) {
    if (end - q >= 8) {
        __builtin_memcpy(q, &w, 8);
        return;
    }
    if (k >= 4) {
        u32 a = (u32)w, b = (u32)(w >> (8 * k - 32));
        __builtin_memcpy(q, &a, 4);
        __builtin_memcpy(q + k - 4, &b, 4);
        return;
    }
    if (k & 2) {
        u16 a = (u16)w;
        __builtin_memcpy(q, &a, 2);
        w >>= 16, q += 2;
    }
    if (k & 1) *q = (u8)w;
}

// The parts of a text: a[i] is a whole number if bit i of ints is set, else a Str *. parts_len gives the length of all and
// keeps the digits of the first WORDS parts for put_parts.
#define WORDS 12
static i64 parts_len(const i64 *a, i64 n, u64 ints, u64 *w) {
    i64 len = 0;
    for (i64 i = 0; i < n; i++, ints >>= 1) {
        u64 more;
        if (ints & 1) len += int_text(a[i], i < WORDS ? &w[i] : &more);
        else len += ((Str *)a[i])->len;
    }
    return len;
}
static void put_parts(u8 *q, const u8 *end, const i64 *a, i64 n, u64 ints, const u64 *w) {
    for (i64 i = 0; i < n; i++, ints >>= 1) {
        i64 k;
        if (!(ints & 1)) {
            Str *s = (Str *)a[i];
            k = s->len;
            copy_bytes(q, s->p, k);
        } else if (i < WORDS && w[i]) {
            k = word_len(w[i]);
            put_word(q, end, w[i], k);
        } else {
            k = put_int(q, a[i]);
        }
        q += k;
    }
}

// print: all its parts at once, with what stands between and behind them, straight into the buffer.
void rt_out_parts(const i64 *a, i64 n, i64 ints) {
    u64 w[WORDS];
    i64 len = parts_len(a, n, (u64)ints, w);
    if (rt_out_hook || len >= (i64)sizeof out_buf) {
        for (i64 i = 0; i < n; i++) {
            if ((u64)ints >> i & 1) rt_out_int(a[i]);
            else rt_out_str((Str *)a[i]);
        }
        return;
    }
    rt_seen = true;
    if (out_n + len > (i64)sizeof out_buf) flushOut();
    put_parts(out_buf + out_n, out_buf + sizeof out_buf, a, n, (u64)ints, w);
    out_n += len;
}

void rt_out_bool(i64 v) {
    if (v) rt_out((const u8 *)"true", 4);
    else rt_out((const u8 *)"false", 5);
}

Str *showFloat(f64 f);

void rt_out_float(f64 f) { rt_out_str(showFloat(f)); }

void rt_err_str(Str *s) { rt_seen = true, write_all(2, s->p, s->len); }

Str *showInt(i64 v) {
    if ((u64)v < 100) {
        static Str small_ints[100]; // populated lazily: zero static relocations
        Str *s = &small_ints[v];
        if (!s->p) {
            s->len = v < 10 ? 1 : 2;
            s->p = (const u8 *)(digits200 + 2 * v + (v < 10));
        }
        return s;
    }
    u8 b[24];
    i64 n = fmt_int(b + 24, v);
    const u8 *src = b + 24 - n;
    u8 *dst;
    Str *s = str_buf(n, &dst);
    // 2 <= n <= 20 for all i64 outside [0, 99]
    if (n <= 8) {
        if (n >= 4) {
            u32 w0, w1;
            __builtin_memcpy(&w0, src, 4);
            __builtin_memcpy(&w1, src + n - 4, 4);
            __builtin_memcpy(dst, &w0, 4);
            __builtin_memcpy(dst + n - 4, &w1, 4);
        } else {
            u16 w0;
            __builtin_memcpy(&w0, src, 2);
            __builtin_memcpy(dst, &w0, 2);
            dst[n - 1] = src[n - 1];
        }
    } else if (n <= 16) {
        u64 w0, w1;
        __builtin_memcpy(&w0, src, 8);
        __builtin_memcpy(&w1, src + n - 8, 8);
        __builtin_memcpy(dst, &w0, 8);
        __builtin_memcpy(dst + n - 8, &w1, 8);
    } else {
        u64 w0, w1;
        u32 w2;
        __builtin_memcpy(&w0, src, 8);
        __builtin_memcpy(&w1, src + 8, 8);
        __builtin_memcpy(&w2, src + n - 4, 4);
        __builtin_memcpy(dst, &w0, 8);
        __builtin_memcpy(dst + 8, &w1, 8);
        __builtin_memcpy(dst + n - 4, &w2, 4);
    }
    return s;
}

void grow_int(Growing *g, i64 v) {
    u64 w;
    i64 n = int_text(v, &w);
    if (w) return grow_word(g, w, n);
    grow_add(g, showInt(v));
}

Str *showBool(i64 v) {
    static Str bool_strs[2]; // populated lazily: zero static relocations
    if (v) {
        if (!bool_strs[1].p) bool_strs[1].len = 4, bool_strs[1].p = (const u8 *)"true";
        return &bool_strs[1];
    }
    if (!bool_strs[0].p) bool_strs[0].len = 5, bool_strs[0].p = (const u8 *)"false";
    return &bool_strs[0];
}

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
__asm__(CPU_TRY_ASM);  // sys_arm64.h, sys_x86.h
__asm__(CPU_CORO_ASM); // sys_arm64.h, sys_x86.h
_Noreturn void rt_unwind(TryFrame *f, Str *msg);
void rt_call_on(void *stack_top, void (*f)(void));
void rt_coro_entry(void);
#if defined(__SANITIZE_ADDRESS__)
#define CORE_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CORE_ASAN 1
#endif
#endif
#ifdef CORE_ASAN
void __asan_handle_no_return(void);
#endif

void *rt_coro_prep(u8 *hi, void (*entry)(void *), void *arg) {
    u64 tramp;
    CPU_ADDR(tramp, rt_coro_entry);
    return cpu_coro_prep(hi, entry, arg, tramp);
}

void rt_try_leave(TryFrame *f) { rt_try_top = f->prev; }

static bool gc_stats;
void rt_gc_stats(void);

_Noreturn void exit_(i64 code) {
    if (rt_in_test) failf("exit(%d) was called in a test", code);
    flushOut();
    if (rec_on) rec_finish();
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
i64 rt_fail_assert, rt_caught_assert;

// While data_open reads stored rows, a failure that would leave it is first shown to this function (journal.c).
void (*rt_fail_hook)(Str *msg);
TryFrame *rt_fail_hook_frame; // the innermost frame when data_open was called

_Noreturn void fail(Str *msg) {
    TryFrame *f = rt_try_top;
    if (rt_fail_hook && f == rt_fail_hook_frame && !rt_fail_has) rt_fail_hook(msg);
    rt_caught_status = rt_fail_status, rt_caught_has = rt_fail_has, rt_fail_status = rt_fail_has = 0;
    rt_caught_assert = rt_fail_assert, rt_fail_assert = 0;
    if (f) {
        if (f == rt_route_frame) rt_reserve(true), rt_route_trace = trace(false, rt_trace_stop);
        if (rec_run && rt_is_no_memory(msg)) msg = rec_memory(msg, f == rt_route_frame ? &rt_route_trace : 0);
        rt_reserve(false); // it is for what has failed, not for what goes on
        rt_try_top = f->prev;
#ifdef CORE_ASAN
        __asan_handle_no_return();
#endif
        rt_unwind(f, msg);
    }
    if (rec_run && rt_is_no_memory(msg)) msg = rec_memory(msg, 0);
    flushOut();
    write_all(2, (const u8 *)"runtime error: ", 15);
    write_all(2, msg->p, msg->len);
    write_all(2, (const u8 *)"\n", 1);
    static bool ending;
    if (!ending) { // or the trace itself has failed
        ending = true;
        rt_reserve(true); // there may be no memory left for it
        Str *t = trace(true, 0);
        write_all(2, t->p, t->len);
        if (gc_stats) rt_gc_stats();
    }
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
    if (__builtin_expect(a >= 0 && b > 0, 1)) return a / b;
    i64 q = iQuo(a, b);
    if (b != -1 && a % b != 0 && (a < 0) != (b < 0)) q--;
    return q;
}

i64 imod(i64 a, i64 b) {
    if (__builtin_expect(a >= 0 && b > 0, 1)) return a % b;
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
u8 *rt_stack_lo, *rt_stack_hi;

void rt_globals_zero(void) {
    if (prog.globals_end > prog.globals) memset(prog.globals, 0, (size_t)(prog.globals_end - prog.globals));
}

// The table of lines (prog.lines): the number of entries, the entries {address, line, file, function} in the order of
// the addresses, and the names. The compiler's own code has an entry for the return address of every call, counted in
// CODE_UNITs. The table of a release build (selfll/lltable.zepto) is marked with LINES_RANGES: an entry holds for all
// addresses, in bytes, up to the next one, and code that was inlined has several entries for one address, the innermost
// function first; line 0 is code without a line.
#define LINES_RANGES ((u64)1 << 63)
static u64 line_count(void) { return *(u64 *)prog.lines & ~LINES_RANGES; }

// line_of gives the entries for the return address lr, and how many they are.
static const u32 *line_of(u64 lr, i64 *count) {
    *count = 0;
    if (!prog.lines || lr <= (u64)prog.text || lr - (u64)prog.text > 0xffffffffu) return 0;
    const u32 *es = (const u32 *)(prog.lines + 8);
    u64 n = line_count(), at = lr - (u64)prog.text, lo = 0, hi = n;
    bool ranges = *(u64 *)prog.lines & LINES_RANGES;
    if (ranges) at--; // the call is the instruction before it
    else if (at % CODE_UNIT) return 0;
    else at /= CODE_UNIT;
    while (lo < hi) { // the first entry after at
        u64 m = (lo + hi) / 2;
        if (es[4 * m] <= at) lo = m + 1;
        else hi = m;
    }
    if (lo == 0) return 0;
    u64 first = lo - 1;
    if (!ranges) return *count = es[4 * first] == at, es + 4 * first;
    while (first > 0 && es[4 * (first - 1)] == es[4 * first]) first--;
    if (es[4 * first + 1] == 0) return 0;
    *count = (i64)(lo - first);
    return es + 4 * first;
}

// trace gives "    at file:line in fn" for the calls that lead to the error, innermost first, as
// rt.go does: the return addresses on the chain of frame records that the table knows, at most 8.
// Without names it is runtime/web.go's zeptoTrace ("    at file:line"), up to the frame stop.
static Str *trace(bool names, u64 *stop) {
    Buf b = {0};
    if (!prog.lines) return buf_done(&b);
    const char *strs = (const char *)(prog.lines + 8) + 16 * line_count();
    u64 *fp = __builtin_frame_address(0);
    for (int shown = 0, steps = 0; shown < 8 && steps < 100000; steps++) {
        if ((u8 *)fp < rt_stack_lo + (1u << 16) || (u8 *)fp >= rt_stack_hi || ((u64)fp & 7) || (stop && fp >= stop)) break;
        i64 k;
        const u32 *e = line_of(fp[1], &k);
        for (; k > 0 && shown < 8; k--, e += 4, shown++)
            buf_str(&b, names ? rt_sprintf("    at %c:%d in %c\n", strs + e[2], (i64)e[1], strs + e[3]) : rt_sprintf("    at %c:%d\n", strs + e[2], (i64)e[1]));
        u64 *next = (u64 *)fp[0];
        if (next <= fp) break;
        fp = next;
    }
    return buf_done(&b);
}
i64 rt_argc;
char **rt_argv, **rt_envp;
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *stack_top);

// --- stack overflow ---
//
// The program runs on a stack of its own (rt_start): a guard of GUARD bytes at the bottom that no one
// may touch, then a reserve of RESERVE bytes, then the stack proper. Every function of the program
// that calls something compares sp with rt_stack_limit (the top of the reserve) in its prologue and
// calls rt_stack_overflow below it (native/arm64.go). That happens at a call, where nothing of the
// runtime is half done, so it can unwind: the runtime code it calls from then on has the reserve.
// Only runtime code that recurses by itself (printing a chain of a million enum values) can still
// reach the guard; the signal handler (overflow_signal, on a stack of its own) unwinds only that
// coroutine via rt_route_frame when inside a route, and ends the program with status 2 outside routes.
//
// What a program prints: "fatal error: stack overflow ..." and the lines "at file:line in fn" of the
// innermost TOP and the outermost BOTTOM calls with the number of those between, exit status 2.
// (The Go build prints Go's own message and goroutine dump, also with status 2; stdout that the Go
// build has not flushed yet is lost there, here it is written.)
//
// In a route (rt_route_frame is set, web.c's attempt) rt_stack_overflow does not end the program. It
// unwinds to rt_route_frame as fail() does, past every try of the program in between (Go cannot catch
// a stack overflow either):
//   - rt_try_enter(rt_route_frame) returns the message "stack overflow";
//   - rt_try_top is rt_route_frame->prev, rt_caught_has and rt_caught_status are 0 (no fail(status));
//   - rt_route_trace holds the lines "    at file:line" of the route (innermost TOP and outermost
//     BOTTOM, up to rt_trace_stop) in a static buffer that the next overflow overwrites;
//   - rt_stack_overflows counts the overflows so far.
// The whole stack below rt_route_frame is free again and the guard was never touched, so the server
// can answer 500 and go on. ZEPTO_ROUTE_TEST=1 runs main three times as such a route (route_test).

#define STACK_SIZE ((u64)1 << 30)
#define GUARD ((u64)1 << 16)
#define RESERVE ((u64)1 << 20)
enum { TOP = 8, BOTTOM = 4 };

u64 rt_stack_limit; // read by the prologues of the program
i64 rt_stack_overflows;
static const char overflow_msg[] = "fatal error: stack overflow (the calls are nested deeper than the stack of 1 GB allows)\n";
static u8 ovf_buf[(TOP + BOTTOM + 1) * 640];
static Str ovf_str;

static i64 put(u8 *b, i64 n, i64 cap, const char *s, i64 len) {
    if (len < 0)
        for (len = 0; s[len]; len++) {}
    if (n + len > cap) len = cap - n;
    if (len > 0) memcpy(b + n, s, len);
    return n + (len > 0 ? len : 0);
}

static i64 put_line(u8 *b, i64 n, i64 cap, const u32 *e, const char *strs, bool names) {
    u8 num[24];
    i64 k = fmt_int(num + 24, (i64)e[1]);
    n = put(b, n, cap, "    at ", 7);
    n = put(b, n, cap, strs + e[2], -1);
    n = put(b, n, cap, ":", 1);
    n = put(b, n, cap, (const char *)num + 24 - k, k);
    if (names) {
        n = put(b, n, cap, " in ", 4);
        n = put(b, n, cap, strs + e[3], -1);
    }
    return put(b, n, cap, "\n", 1);
}

// overflow_trace writes into ovf_buf the lines of the calls on the chain of frame records from fp
// (and first, the return address lr when it is not 0), innermost TOP and outermost BOTTOM, and
// returns their length. It allocates nothing: it may run in a signal handler.
static i64 overflow_trace(u64 *fp, u64 lr, u64 *stop, bool names) {
    if (!prog.lines) return 0;
    const char *strs = (const char *)(prog.lines + 8) + 16 * line_count();
    const u32 *last[BOTTOM];
    i64 n = 0, cap = sizeof ovf_buf, count = 0;
    for (;;) {
        i64 k = 0;
        const u32 *e = lr ? line_of(lr, &k) : 0;
        for (; k > 0; k--, e += 4) {
            if (count < TOP) n = put_line(ovf_buf, n, cap, e, strs, names);
            last[count % BOTTOM] = e;
            count++;
        }
        if ((u8 *)fp < rt_stack_lo + GUARD || (u8 *)fp >= rt_stack_hi || ((u64)fp & 7) || (stop && fp >= stop)) break;
        lr = fp[1];
        u64 *next = (u64 *)fp[0];
        fp = next > fp ? next : 0;
    }
    i64 from = count - BOTTOM > TOP ? count - BOTTOM : TOP;
    if (from > TOP) {
        u8 num[24];
        i64 k = fmt_int(num + 24, from - TOP);
        n = put(ovf_buf, n, cap, "    ... ", 8);
        n = put(ovf_buf, n, cap, (const char *)num + 24 - k, k);
        n = put(ovf_buf, n, cap, " more calls\n", 12);
    }
    for (i64 i = from; i < count; i++) n = put_line(ovf_buf, n, cap, last[i % BOTTOM], strs, names);
    return n;
}

_Noreturn static void overflow_exit(u64 *fp, u64 lr) {
    flushOut();
    write_all(2, (const u8 *)overflow_msg, sizeof overflow_msg - 1);
    write_all(2, ovf_buf, overflow_trace(fp, lr, 0, true));
    if (gc_stats) rt_gc_stats();
    sys_exit(2);
}

// Called by a prologue of the program when sp is below rt_stack_limit: on the reserve.
_Noreturn void rt_stack_overflow(void) {
    u64 *fp = __builtin_frame_address(0);
    if (rt_route_frame) {
        TryFrame *f = rt_route_frame;
        rt_stack_overflows++;
        ovf_str.p = ovf_buf, ovf_str.len = overflow_trace(fp, 0, rt_trace_stop, false);
        rt_route_trace = &ovf_str;
        rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
        rt_fail_assert = rt_caught_assert = 0;
        rt_try_top = f->prev;
        static Str msg; // not initialized here: the image has no relocations (build.sh)
        msg.len = 14, msg.p = (const u8 *)"stack overflow";
#ifdef CORE_ASAN
        __asan_handle_no_return();
#endif
        rt_unwind(f, &msg);
    }
    overflow_exit(fp, 0);
}

// The signal handler for SIGSEGV and SIGBUS, on the stack of its own. A fault at the guard (or with
// sp in it) is a stack overflow; inside a route/coroutine it unwinds only that coroutine via its
// rt_route_frame (returning cleanly through sigreturn to rt_unwind); outside a route it exits with 2.
// Any other fault gets the default action back and happens again.
__attribute__((used)) static void overflow_signal(i64 sig, u8 *info, u8 *uc) {
    u64 addr = *(u64 *)(info + (rt_os == 0 ? 16 : 24));
    u64 lo = (u64)rt_stack_lo, sp = cpu_sp(uc);
    if (rec_on && rec_fault(addr)) return;
    bool hit = rt_route_frame
        ? ((addr >= lo && addr < lo + GUARD) || (sp >= lo - (1 << 20) && sp < lo + GUARD && addr >= lo - (1 << 20) && addr < lo + GUARD))
        : ((addr >= lo - (16 << 20) && addr < lo + GUARD) || (sp >= lo - (16 << 20) && sp < lo + GUARD));
    if (hit) {
        u64 lr = cpu_lr(uc);
        if (rt_route_frame) {
            TryFrame *f = rt_route_frame;
            rt_stack_overflows++;
            ovf_str.p = ovf_buf, ovf_str.len = overflow_trace((u64 *)cpu_fp(uc), lr, rt_trace_stop, false);
            rt_route_trace = &ovf_str;
            rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
            rt_fail_assert = rt_caught_assert = 0;
            rt_try_top = f->prev;
            static Str msg; // not initialized here: the image has no relocations (build.sh)
            msg.len = 14, msg.p = (const u8 *)"stack overflow";
            u64 unwind;
            CPU_ADDR(unwind, rt_unwind);
            cpu_set_call2(uc, unwind, f->sp, (u64)f, (u64)&msg);
            return;
        }
        overflow_exit((u64 *)cpu_fp(uc), lr);
    }
    if (rt_os == 0) {
        u64 act[4] = {0, 0, 0, 0}; // SIG_DFL
        sys_linux(134, sig, (i64)act, 0, 8, 0, 0);
    } else {
        u64 act[3] = {0, 0, 0};
        sys_darwin(46, sig, (i64)act, 0, 0, 0, 0);
    }
}

__asm__(CPU_SIGNAL_ASM); // linux_restorer and darwin_tramp: sys_arm64.h, sys_x86.h

static bool overflow_installed;

void rt_catch_overflow(void) {
    if (overflow_installed) return;
    overflow_installed = true;
    u8 *alt = sys_mmap(1 << 16);
    if (!alt) return;
    u64 handler, ret; // taken with CPU_ADDR: initialized arrays of addresses would need relocations
    CPU_ADDR(handler, overflow_signal);
    if (rt_os == 0) {
        u64 ss[3] = {(u64)alt, 0, 1 << 16}; // ss_sp, ss_flags, ss_size
        sys_linux(132, (i64)ss, 0, 0, 0, 0, 0);
        // handler, SA_SIGINFO | SA_ONSTACK | SA_RESTORER, restorer, mask: a fault in the handler ends the process
        CPU_ADDR(ret, linux_restorer);
        u64 act[4] = {handler, 4 | 0x08000000 | 0x04000000, ret, 0};
        sys_linux(134, 11, (i64)act, 0, 8, 0, 0);
        sys_linux(134, 7, (i64)act, 0, 8, 0, 0);
    } else {
        u64 ss[3] = {(u64)alt, 1 << 16, 0}; // ss_sp, ss_size, ss_flags
        sys_darwin(53, (i64)ss, 0, 0, 0, 0, 0);
        // handler, trampoline, {mask, SA_SIGINFO | SA_ONSTACK}
        CPU_ADDR(ret, darwin_tramp);
        u64 act[3] = {handler, ret, (u64)(0x40 | 0x1) << 32};
        sys_darwin(46, 11, (i64)act, 0, 0, 0, 0);
        sys_darwin(46, 10, (i64)act, 0, 0, 0, 0);
    }
}

TryFrame *rt_test_frame;
volatile i64 rt_test_timed_out;

__attribute__((used)) static void alrm_signal(i64 sig, u8 *info, u8 *uc) {
    (void)sig;
    (void)info;
    TryFrame *f = rt_test_frame;
    if (!f) return;
    rt_test_frame = 0;
    rt_test_timed_out = 1;
    rt_route_frame = 0;
    rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
    rt_fail_assert = rt_caught_assert = 0;
    rt_try_top = f->prev;
    static Str msg;
    msg.len = 7, msg.p = (const u8 *)"timeout";
    u64 unwind;
    CPU_ADDR(unwind, rt_unwind);
    cpu_set_call2(uc, unwind, f->sp, (u64)f, (u64)&msg);
}

static bool alrm_installed;

void rt_catch_alrm(void) {
    if (alrm_installed) return;
    alrm_installed = true;
    rt_catch_overflow();
    u64 handler, ret;
    CPU_ADDR(handler, alrm_signal);
    if (rt_os == 0) {
        CPU_ADDR(ret, linux_restorer);
        u64 act[4] = {handler, 4 | 0x08000000 | 0x04000000, ret, 0};
        sys_linux(134, 14, (i64)act, 0, 8, 0, 0);
    } else {
        CPU_ADDR(ret, darwin_tramp);
        u64 act[3] = {handler, ret, (u64)(0x40 | 0x1) << 32};
        sys_darwin(46, 14, (i64)act, 0, 0, 0, 0);
    }
}

__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
static bool route_test;

// ZEPTO_ROUTE_TEST=1: main runs three times as a route of web.c runs, in a frame of rt_route_frame,
// and what comes back to the frame is written as the server would log it (tests/native/overflow.sh).
static volatile int route_round;

static void route_test_run(void) {
    for (route_round = 0; route_round < 3; route_round++) {
        TryFrame f;
        rt_route_frame = &f;
        rt_trace_stop = __builtin_frame_address(0);
        rt_route_trace = 0;
        Str *msg = rt_try_enter(&f);
        if (!msg) {
            prog.main();
            rt_try_leave(&f);
            rt_route_frame = 0;
            flushOut();
            write_all(2, (const u8 *)"route: returned\n", 16);
            continue;
        }
        rt_route_frame = 0;
        flushOut();
        Str *line = rt_sprintf("route: 500 after %s (overflows %d, try %c)\n", msg, rt_stack_overflows, rt_try_top ? "left" : "none");
        write_all(2, line->p, line->len);
        if (rt_route_trace) write_all(2, rt_route_trace->p, rt_route_trace->len);
    }
}

extern void (*rt_data_open)(Str *dir);
extern void (*rt_data_close)(void);
extern i64 (*rt_tx_commit)(void);
extern void (*rt_tx_undo)(void);
extern bool (*rt_tx_changed)(void);
extern i64 (*rt_data_sync)(void);
extern bool (*rt_data_lost)(i64 no);
extern bool (*rt_data_in_doubt)(void);
extern i64 (*rt_data_losses)(void);
extern i64 (*rt_tables_changing)(void);

static ProgramDecl empty_program;

static void run(void) {
    rt_data_open = data_open;
    rt_data_close = data_close;
    rt_tx_commit = tx_commit;
    rt_tx_undo = tx_undo;
    rt_tx_changed = tx_changed;
    rt_data_sync = data_sync;
    rt_data_lost = data_lost;
    rt_data_in_doubt = data_in_doubt;
    rt_data_losses = data_losses;
    rt_tables_changing = tables_changing;
    rt_tables_reset = tables_reset;
    rt_fetch_reset = rt_fetch_test;
    tables_init(&empty_program);
    rec_start();
    prog.init();
    if (route_test) route_test_run();
    else prog.main();
    exit_(0);
}

_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info) {
    prog = *info;
    rt_os = info->os;
    rt_argc = argc, rt_argv = argv, rt_envp = envp;
    u64 size = STACK_SIZE;
    for (char **e = envp; e && *e; e++) {
        if (memcmp(*e, "ZEPTO_GC_STATS=1", 17) == 0) gc_stats = true;
        if (memcmp(*e, "ZEPTO_ROUTE_TEST=1", 19) == 0) route_test = true;
        if (memcmp(*e, "ZEPTO_STACK_MB=", 15) == 0) { // for tests: a smaller stack (at least 4 MB)
            u64 mb = 0;
            for (const char *c = *e + 15; *c >= '0' && *c <= '9'; c++) mb = mb * 10 + (*c - '0');
            if (mb >= 4 && mb < 1024) size = mb << 20;
        }
    }
    // Deep recursion is common in Zepto programs, so they run on a stack of their own; untouched pages cost nothing.
    u8 *stack = sys_mmap(size);
    if (!stack) {
        write_all(2, (const u8 *)"zepto: cannot allocate the stack\n", 33);
        sys_exit(2);
    }
    sys_call(226, 74, (i64)stack, GUARD, 0, 0, 0, 0); // the guard: mprotect(PROT_NONE)
    rt_stack_lo = stack, rt_stack_hi = stack + size;
    rt_stack_limit = (u64)stack + GUARD + RESERVE;
    rt_catch_overflow();
    rt_gc_init(prog.globals, prog.globals_end, prog.rtdata, prog.rtdata_end, stack + size);
    rt_call_on(stack + size, run);
    __builtin_unreachable();
}
