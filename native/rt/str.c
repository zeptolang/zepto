// Strings.
#include "rt.h"
#include "strings.h"

static inline Str *str_empty_(void) {
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) return rt_str_init_empty();
    return &rt_str_tab.empty;
}

static inline Str *str_one_(u8 c) {
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) return rt_str_init_one(c);
    return &rt_str_tab.one[c];
}

static inline void str_copy_(u8 *d, const u8 *s, i64 n) {
    if (n <= 8) {
        if (n >= 4) {
            u32 a, b;
            __builtin_memcpy(&a, s, 4);
            __builtin_memcpy(&b, s + n - 4, 4);
            __builtin_memcpy(d, &a, 4);
            __builtin_memcpy(d + n - 4, &b, 4);
        } else if (n > 0) {
            d[0] = s[0];
            d[n >> 1] = s[n >> 1];
            d[n - 1] = s[n - 1];
        }
        return;
    }
    if (n <= 32) {
        u64 a, b;
        __builtin_memcpy(&a, s, 8);
        __builtin_memcpy(&b, s + n - 8, 8);
        __builtin_memcpy(d, &a, 8);
        __builtin_memcpy(d + n - 8, &b, 8);
        if (n > 16) {
            __builtin_memcpy(&a, s + 8, 8);
            __builtin_memcpy(&b, s + n - 16, 8);
            __builtin_memcpy(d + 8, &a, 8);
            __builtin_memcpy(d + n - 16, &b, 8);
        }
        return;
    }
    memcpy(d, s, (size_t)n);
}

Str *str_buf(i64 len, u8 **p) {
    Str *s = rt_alloc(sizeof(Str) + len, ATOMIC);
    s->len = len;
    s->p = (u8 *)(s + 1);
    *p = (u8 *)(s + 1);
    return s;
}

Str *str_new(const u8 *p, i64 len) {
    if (len == 0) return str_empty_();
    if (len == 1) return str_one_(p[0]);
    u8 *b;
    Str *s = str_buf(len, &b);
    str_copy_(b, p, len);
    return s;
}

Str *str_c(const char *c) {
    if (!c[0]) return str_empty_();
    if (!c[1]) return str_one_((u8)c[0]);
    i64 n = 2;
    while (c[n]) n++;
    return str_new((const u8 *)c, n);
}

// Two texts of the same length, more than one byte.
// not static: strEq is inlined into programs too (release/rt_inline.sh)
__attribute__((noinline)) i64 eq_same_len(Str *a, Str *b, i64 n) {
    const u8 *p = a->p, *q = b->p;
    if (p == q) return 1;
    if (n >= 8) {
        u64 x, y;
        __builtin_memcpy(&x, p, 8);
        __builtin_memcpy(&y, q, 8);
        if (x != y) return 0;
        if (n > 8) {
            i64 i = 8;
            for (; i + 8 <= n; i += 8) {
                __builtin_memcpy(&x, p + i, 8);
                __builtin_memcpy(&y, q + i, 8);
                if (x != y) return 0;
            }
            if (i < n) {
                __builtin_memcpy(&x, p + n - 8, 8);
                __builtin_memcpy(&y, q + n - 8, 8);
                if (x != y) return 0;
            }
        }
        return 1;
    }
    if (n >= 4) {
        u32 x, y, x2, y2;
        __builtin_memcpy(&x, p, 4);
        __builtin_memcpy(&y, q, 4);
        __builtin_memcpy(&x2, p + n - 4, 4);
        __builtin_memcpy(&y2, q + n - 4, 4);
        return ((x ^ y) | (x2 ^ y2)) == 0;
    }
    u16 x, y;
    __builtin_memcpy(&x, p, 2);
    __builtin_memcpy(&y, q, 2);
    return x == y && p[n - 1] == q[n - 1];
}

// Small enough to be compiled into its callers (LTO): most comparisons end at the length or at the only byte.
i64 strEq(Str *a, Str *b) {
    if (a == b) return 1;
    i64 n = a->len;
    if (n != b->len) return 0;
    if (n == 1) return a->p[0] == b->p[0];
    return n == 0 || eq_same_len(a, b, n);
}

static inline i64 cmp_u64_be(u64 x, u64 y) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    x = __builtin_bswap64(x);
    y = __builtin_bswap64(y);
#endif
    return x < y ? -1 : 1;
}

static inline i64 cmp_u32_be(u32 x, u32 y) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    x = __builtin_bswap32(x);
    y = __builtin_bswap32(y);
#endif
    return x < y ? -1 : 1;
}

i64 strCmp(Str *a, Str *b) {
    if (a == b) return 0;
    i64 an = a->len, bn = b->len;
    const u8 *p = a->p, *q = b->p;
    i64 n = an < bn ? an : bn;
    if (n >= 8) {
        u64 x, y;
        __builtin_memcpy(&x, p, 8);
        __builtin_memcpy(&y, q, 8);
        if (x != y) return cmp_u64_be(x, y);
        if (n > 8 && p != q) {
            i64 i = 8;
            for (; i + 8 <= n; i += 8) {
                __builtin_memcpy(&x, p + i, 8);
                __builtin_memcpy(&y, q + i, 8);
                if (x != y) return cmp_u64_be(x, y);
            }
            if (i < n) {
                __builtin_memcpy(&x, p + n - 8, 8);
                __builtin_memcpy(&y, q + n - 8, 8);
                if (x != y) return cmp_u64_be(x, y);
            }
        }
        return (an > bn) - (an < bn);
    }
    if (p != q) {
        if (n >= 4) {
            u32 x, y;
            __builtin_memcpy(&x, p, 4);
            __builtin_memcpy(&y, q, 4);
            if (x != y) return cmp_u32_be(x, y);
            if (n > 4) {
                __builtin_memcpy(&x, p + n - 4, 4);
                __builtin_memcpy(&y, q + n - 4, 4);
                if (x != y) return cmp_u32_be(x, y);
            }
        } else if (n > 0) {
            if (p[0] != q[0]) return p[0] < q[0] ? -1 : 1;
            if (n > 1) {
                if (p[1] != q[1]) return p[1] < q[1] ? -1 : 1;
                if (n > 2 && p[2] != q[2]) return p[2] < q[2] ? -1 : 1;
            }
        }
    }
    return (an > bn) - (an < bn);
}
