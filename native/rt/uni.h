// unicode.IsPrint and the digits of unicode.Nd, from the tables of unitab.h (Go's unicode package).
#ifndef ZEPTO_UNI_H
#define ZEPTO_UNI_H
#include "rt.h"
#include "unitab.h"

// unicode.IsPrint: letters, marks, numbers, punctuation, symbols and the ASCII space.
static inline bool rune_isprint(i32 r) {
    if (r < 0x80) return r >= 0x20 && r < 0x7f;
    i64 lo = 0, hi = (i64)(sizeof uni_print / sizeof uni_print[0]) - 1;
    while (lo <= hi) {
        i64 m = (lo + hi) / 2;
        if (r < uni_print[m][0]) hi = m - 1;
        else if (r > uni_print[m][1]) lo = m + 1;
        else return true;
    }
    return false;
}

// The value of a decimal digit of another script as rt.go's plainDigits computes it, or -1.
static inline i32 rune_digit(i32 r) {
    for (u64 i = 0; i < sizeof uni_nd / sizeof uni_nd[0]; i++)
        if (r >= uni_nd[i][0] && r <= uni_nd[i][1]) return (r - uni_nd[i][0]) % 10;
    return -1;
}

// The escape rt.go's quote writes for a rune that is not printable (from 0x80 on): its length, and
// the text in b (at least 10 bytes) when b is not NULL.
static inline i64 rune_escape(i32 r, u8 *b) {
    static const char hx[] = "0123456789abcdef";
    i64 n = r < 0x100 ? 2 : r < 0x10000 ? 4 : 8;
    if (b) {
        b[0] = '\\';
        b[1] = r < 0x100 ? 'x' : r < 0x10000 ? 'u' : 'U';
        for (i64 i = 0; i < n; i++) b[2 + i] = (u8)hx[(r >> (4 * (n - 1 - i))) & 15];
    }
    return 2 + n;
}

// utf8.DecodeRune for n > 0: the rune and its width; an invalid byte is U+FFFD of width 1.
static inline i64 uni_decode(const u8 *p, i64 n, i32 *r) {
    u8 b = p[0];
    *r = 0xFFFD;
    if (b < 0x80) {
        *r = b;
        return 1;
    }
    u8 lo = 0x80, hi = 0xBF;
    i64 need;
    u32 v;
    if (b < 0xC2 || b >= 0xF5) return 1;
    if (b < 0xE0) need = 2, v = b & 0x1F;
    else if (b < 0xF0) need = 3, v = b & 0x0F, lo = b == 0xE0 ? 0xA0 : 0x80, hi = b == 0xED ? 0x9F : 0xBF;
    else need = 4, v = b & 0x07, lo = b == 0xF0 ? 0x90 : 0x80, hi = b == 0xF4 ? 0x8F : 0xBF;
    if (n < need || p[1] < lo || p[1] > hi) return 1;
    v = v << 6 | (p[1] & 0x3F);
    for (i64 k = 2; k < need; k++) {
        if (p[k] < 0x80 || p[k] > 0xBF) return 1;
        v = v << 6 | (p[k] & 0x3F);
    }
    *r = (i32)v;
    return need;
}

// unicode.IsDigit
static inline bool uni_isdigit(i32 r) { return r < 0x80 ? r >= '0' && r <= '9' : rune_digit(r) >= 0; }

// rt.go's plainDigits: a single _ between two digits goes, and the decimal digits of other scripts
// become ASCII digits. (An invalid byte stays; Go makes it U+FFFD: either way it is no number.)
static inline Str *uni_plain_digits(Str *s) {
    bool special = false;
    for (i64 i = 0; i < s->len; i++)
        if (s->p[i] == '_' || s->p[i] >= 0x80) special = true;
    if (!special) return s;
    i32 *rs = rt_alloc(4 * (s->len + 1), ATOMIC);
    i64 *ws = rt_alloc(8 * (s->len + 1), ATOMIC);
    i64 n = 0;
    for (i64 i = 0; i < s->len; n++) i += ws[n] = uni_decode(s->p + i, s->len - i, &rs[n]);
    u8 *q;
    Str *out = str_buf(s->len, &q); // never longer: a digit of another script takes more than one byte
    i64 len = 0;
    for (i64 i = 0, at = 0; i < n; at += ws[i], i++) {
        i32 r = rs[i];
        if (r == '_' && i > 0 && uni_isdigit(rs[i - 1]) && i + 1 < n && uni_isdigit(rs[i + 1])) continue;
        if (r >= 0x80 && rune_digit(r) >= 0) {
            q[len++] = (u8)('0' + rune_digit(r));
        } else {
            memcpy(q + len, s->p + at, ws[i]);
            len += ws[i];
        }
    }
    out->len = len;
    return out;
}
#endif
