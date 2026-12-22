// Base64 (RFC 4648): the standard alphabet with padding (section 4) and that of URLs without it (section 5).
// The decoder is strict: exactly one text stands for each value (but for the padding with url=true, which may be missing).
#include "rt.h"
#include "strings.h"
#if defined(__aarch64__) && !defined(ZEPTO_PLAIN_BASE64) // (ZEPTO_PLAIN_BASE64 is for the tests)
#include <arm_neon.h>
#define NEON 1
#endif

static const u8 letters[2][65] = {"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",
                                  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"};

// The value of each byte, -1 for one that is not in the alphabet with the last two characters x and y.
#define V1(c, x, y)                                                                                                                          \
    ((c) >= 'A' && (c) <= 'Z' ? (c) - 'A' : (c) >= 'a' && (c) <= 'z' ? (c) - 'a' + 26 : (c) >= '0' && (c) <= '9' ? (c) - '0' + 52 :          \
     (c) == (x) ? 62 : (c) == (y) ? 63 : -1)
#define V4(c, x, y) V1(c, x, y), V1((c) + 1, x, y), V1((c) + 2, x, y), V1((c) + 3, x, y)
#define V16(c, x, y) V4(c, x, y), V4((c) + 4, x, y), V4((c) + 8, x, y), V4((c) + 12, x, y)
#define V64(c, x, y) V16(c, x, y), V16((c) + 16, x, y), V16((c) + 32, x, y), V16((c) + 48, x, y)
#define V256(x, y) {V64(0, x, y), V64(64, x, y), V64(128, x, y), V64(192, x, y)}
static const signed char values[2][256] = {V256('+', '/'), V256('-', '_')};

Str *base64_encode_(Str *s, i64 url) {
    const u8 *t = letters[url], *p = s->p;
    i64 n = s->len, r = n % 3;
    if (n == 0) return s;
    u8 *q;
    Str *out = str_buf(n / 3 * 4 + (r == 0 ? 0 : url ? r + 1 : 4), &q);
#ifdef NEON
    const uint8x16x4_t tab = vld1q_u8_x4(t);
    const uint8x16_t low6 = vdupq_n_u8(63);
    for (; n >= 48; n -= 48, p += 48, q += 64) {
        uint8x16x3_t a = vld3q_u8(p);
        uint8x16x4_t b;
        b.val[0] = vqtbl4q_u8(tab, vshrq_n_u8(a.val[0], 2));
        b.val[1] = vqtbl4q_u8(tab, vandq_u8(vsliq_n_u8(vshrq_n_u8(a.val[1], 4), a.val[0], 4), low6));
        b.val[2] = vqtbl4q_u8(tab, vandq_u8(vsliq_n_u8(vshrq_n_u8(a.val[2], 6), a.val[1], 2), low6));
        b.val[3] = vqtbl4q_u8(tab, vandq_u8(a.val[2], low6));
        vst4q_u8(q, b);
    }
#endif
    for (; n >= 3; n -= 3, p += 3, q += 4) {
        u32 x = (u32)p[0] << 16 | (u32)p[1] << 8 | p[2];
        q[0] = t[x >> 18], q[1] = t[x >> 12 & 63], q[2] = t[x >> 6 & 63], q[3] = t[x & 63];
    }
    if (n > 0) {
        u32 x = (u32)p[0] << 16 | (n == 2 ? (u32)p[1] << 8 : 0);
        q[0] = t[x >> 18], q[1] = t[x >> 12 & 63];
        if (n == 2) q[2] = t[x >> 6 & 63];
        else if (!url) q[2] = '=';
        if (!url) q[3] = '=';
    }
    return out;
}

static _Noreturn void bad_at(Str *s, i64 i, const char *what) {
    u8 c = s->p[i];
    failf("base64_decode: %s at position %d %c%c", quote(str_new(&c, 1)), i, what, c == ' ' || (c >= '\t' && c <= '\r') ? ": take out white space first" : "");
}

// Where a text ends or its padding begins at i: the bits of the letter before it that belong to no byte must be 0.
static void check_bits(Str *s, i64 i, i64 url) {
    i64 r = i % 4;
    if (r > 1 && values[url][s->p[i - 1]] & (r == 2 ? 15 : 3)) bad_at(s, i - 1, "has bits set that belong to no byte");
}

// Fails at the first wrong byte of s; there is one before end.
static _Noreturn void bad_byte(Str *s, i64 end, i64 url) {
    i64 i = 0;
    while (i < end && values[url][s->p[i]] >= 0) i++;
    u8 c = s->p[i];
    if (c == '=') { // padding, with something behind it that is not
        if (i % 4 < 2) bad_at(s, i, "is misplaced");
        check_bits(s, i, url);
        while (i % 4 != 0 && s->p[i] == '=') i++;
        bad_at(s, i, "stands behind the padding");
    }
    if (values[!url][c] >= 0) bad_at(s, i, url ? "is not in the alphabet of URLs: leave out url=true" : "is not in the standard alphabet: use url=true");
    bad_at(s, i, "is not Base64");
}

Str *base64_decode_(Str *s, i64 url) {
    const signed char *v = values[url];
    const u8 *p = s->p;
    i64 m = s->len;
    while (m > 0 && p[m - 1] == '=') m--;
    i64 pad = s->len - m, r = m % 4, want = r == 2 ? 2 : r == 3 ? 1 : 0; // m characters, then pad times =
    if (m == 0 && pad == 0) return s;
    u8 *q;
    Str *out = str_buf(m / 4 * 3 + (r > 1 ? r - 1 : 0), &q);
    i64 n = m;
    u32 bad = 0; // from bit 24 on not 0 if there was a wrong byte: -1 shifted reaches there from every place
#ifdef NEON
    const uint8x16x4_t t0 = vld1q_u8_x4((const u8 *)v), t1 = vld1q_u8_x4((const u8 *)v + 64);
    uint8x16_t wrong = vdupq_n_u8(0); // its high bits: of -1 in the tables, and of every byte from 128 on
    for (; n >= 64; n -= 64, p += 64, q += 48) {
        uint8x16x4_t a = vld4q_u8(p);
        for (int k = 0; k < 4; k++) {
            uint8x16_t x = vqtbx4q_u8(vqtbl4q_u8(t0, a.val[k]), t1, vsubq_u8(a.val[k], vdupq_n_u8(64)));
            wrong = vorrq_u8(wrong, vorrq_u8(x, a.val[k]));
            a.val[k] = x;
        }
        uint8x16x3_t b;
        b.val[0] = vsliq_n_u8(vshrq_n_u8(a.val[1], 4), a.val[0], 2);
        b.val[1] = vsliq_n_u8(vshrq_n_u8(a.val[2], 2), a.val[1], 4);
        b.val[2] = vsliq_n_u8(a.val[3], a.val[2], 6);
        vst3q_u8(q, b);
    }
    if (vmaxvq_u8(wrong) > 127) bad = 1u << 24;
#endif
    for (; n >= 4; n -= 4, p += 4, q += 3) {
        u32 x = (u32)v[p[0]] << 18 | (u32)v[p[1]] << 12 | (u32)v[p[2]] << 6 | (u32)v[p[3]];
        bad |= x;
        q[0] = (u8)(x >> 16), q[1] = (u8)(x >> 8), q[2] = (u8)x;
    }
    u32 x = 0;
    for (i64 k = 0; k < n; k++) x |= (u32)v[p[k]] << (18 - 6 * k);
    if ((bad | x) >> 24) bad_byte(s, m, url);
    check_bits(s, m, url);
    if (pad > want) bad_at(s, m + want, want ? "stands behind the padding" : "is misplaced");
    if (r == 1) failf("base64_decode: the text ends too early, at position %d", m);
    if (pad < want && !(url && pad == 0))
        failf("base64_decode: padding is missing at position %d%c", s->len, url || pad ? "" : " (only with url=true it may be left out)");
    if (r > 1) q[0] = (u8)(x >> 16);
    if (r > 2) q[1] = (u8)(x >> 8);
    return out;
}
