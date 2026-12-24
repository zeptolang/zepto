// Strings: the methods of str, text to numbers, and quote.
// Results and errors are those of version 0.2.7 and before, byte for byte. The
// Unicode rules (decoding, white space, case) are those of Go's unicode and unicode/utf8.
// A slice of a string shares its bytes: it is a new header pointing into the old ones.
#include "rt.h"
#include "strings.h"
#include "escape.h"
#include "copy.h"
#include "simd.h"
#include "unicase.h"
#include "uni.h"

#define RUNE_ERROR 0xFFFD
#define MAX_INT ((i64)0x7fffffffffffffff)

// --- small helpers ---

static const u8 first_bytes[32] = {255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255};
static const u8 first_ones[32] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};

// Lazily initialized .bss table for the empty string and all 256 one-byte strings.
// Zero initialized writable .data and zero pointer relocations.
RtStrTab rt_str_tab;

static __attribute__((noinline, cold)) void one_init(void) {
    for (i64 i = 1; i < 256; i++) {
        rt_str_tab.bytes[i] = (u8)i;
        rt_str_tab.one[i].len = 1;
        rt_str_tab.one[i].p = &rt_str_tab.bytes[i];
    }
    rt_str_tab.bytes[0] = 0;
    rt_str_tab.empty.len = 0;
    rt_str_tab.empty.p = &rt_str_tab.bytes[0];
    rt_str_tab.one[0].p = &rt_str_tab.bytes[0];
    rt_str_tab.one[0].len = 1;
}

__attribute__((noinline, cold)) Str *rt_str_init_empty(void) {
    one_init();
    return &rt_str_tab.empty;
}

__attribute__((noinline, cold)) Str *rt_str_init_one(u8 c) {
    one_init();
    return &rt_str_tab.one[c];
}

static inline Str *empty(void) {
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) return rt_str_init_empty();
    return &rt_str_tab.empty;
}

static inline Str *one_byte(u8 c) {
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) return rt_str_init_one(c);
    return &rt_str_tab.one[c];
}

// The characters of two bytes (Latin with accents, Greek, Cyrillic, Hebrew, Arabic ...) as strings, made when first
// needed: like the one-byte strings they are never allocated again.
static struct {
    Str h[0x800];
    u8 b[0x800][2];
} two_tab;

static inline bool is_two(const u8 *p) { return p[0] >= 0xC2 && p[0] < 0xE0 && (p[1] & 0xC0) == 0x80; }

static inline Str *two_byte(const u8 *p) {
    u32 c = (u32)(p[0] & 0x1F) << 6 | (p[1] & 0x3F);
    Str *h = &two_tab.h[c];
    if (__builtin_expect(!h->len, 0)) {
        two_tab.b[c][0] = p[0], two_tab.b[c][1] = p[1];
        h->p = two_tab.b[c];
        h->len = 2;
    }
    return h;
}

// A slice of n bytes. (A copy of the short ones, behind their headers, was not faster and took 12% more memory where a
// program keeps many: the compiler's own names.)
static inline Str *view_alloc(const u8 *p, i64 n) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    s->len = n;
    s->p = p;
    return s;
}

static inline Str *view(const u8 *p, i64 n) {
    if (n == 0) return empty();
    if (n == 1) return one_byte(p[0]);
    if (n == 2 && is_two(p)) return two_byte(p);
    return view_alloc(p, n);
}

// s[a:b]
static inline Str *slice(Str *s, i64 a, i64 b) {
    i64 n = b - a;
    if (n == 0) return empty();
    if (n == 1) return one_byte(s->p[a]);
    if (a == 0 && b == s->len) return s;
    return view_alloc(s->p + a, n);
}

// Batched Str header pool for split/splitlines/strChars: allocates <= 256 Str headers
// (<= 4 KB, one P_SMALL block) at a time to cut rt_alloc and GC scan overhead while
// bounding slice-header retention.
typedef struct {
    Str *cur;
    i64 rem;
} StrPool;

static inline Str *pool_slice(StrPool *pool, const u8 *base, i64 a, i64 b, i64 total_rem) {
    i64 n = b - a;
    if (n == 0) return empty();
    if (n == 1) return one_byte(base[a]);
    if (pool->rem == 0) {
        i64 take = total_rem < 256 ? total_rem : 256;
        if (take < 1) take = 1;
        pool->cur = rt_alloc((u64)take * sizeof(Str), SCAN);
        pool->rem = take;
    }
    Str *r = pool->cur++;
    pool->rem--;
    r->len = n;
    r->p = base + a;
    return r;
}

Str *rt_cat(Str *a, Str *b) {
    i64 al = a->len, bl = b->len;
    if (bl == 0) return a;
    if (al == 0) return b;
    u8 *p;
    Str *r = str_buf(al + bl, &p);
    copy_bytes(p, a->p, al);
    copy_bytes(p + al, b->p, bl);
    return r;
}

// The place of the first byte c, or -1.
static __attribute__((noinline)) i64 find_byte(const u8 *s, i64 n, u8 c) {
    v16 want = v_all(c);
    if (n < 16) {
        if (n <= 0) return -1;
        u64 m = v_mask(v_eq(v_load_part(s, n), want)) & v_first(n);
        return m ? v_at(m) : -1;
    }
    i64 i = 0;
    for (; i + 64 <= n; i += 64) {
        v16 a = v_or(v_eq(v_load(s + i), want), v_eq(v_load(s + i + 16), want));
        v16 b = v_or(v_eq(v_load(s + i + 32), want), v_eq(v_load(s + i + 48), want));
        if (v_any(v_or(a, b))) break;
    }
    for (; i + 16 <= n; i += 16) {
        u64 m = v_mask(v_eq(v_load(s + i), want));
        if (m) return i + v_at(m);
    }
    if (i == n) return -1;
    u64 m = v_mask(v_eq(v_load(s + n - 16), want)); // the bytes before i hold none
    return m ? n - 16 + v_at(m) : -1;
}

static i64 count_byte(const u8 *s, i64 n, u8 c) {
    v16 want = v_all(c);
    i64 total = 0, i = 0;
    while (n - i >= 64) { // a lane counts to 255
        i64 end = n - i > 255 * 32 ? i + 255 * 32 : i + ((n - i) & ~(i64)63);
        v16 a = v_all(0), b = a;
        for (; i + 64 <= end; i += 64) {
            a = v_sub(v_sub(a, v_eq(v_load(s + i), want)), v_eq(v_load(s + i + 16), want));
            b = v_sub(v_sub(b, v_eq(v_load(s + i + 32), want)), v_eq(v_load(s + i + 48), want));
        }
        total += (i64)(v_sum(a) + v_sum(b));
    }
    if (n - i >= 16) {
        v16 a = v_all(0);
        for (; n - i >= 16; i += 16) a = v_sub(a, v_eq(v_load(s + i), want));
        total += (i64)v_sum(a);
    }
    if (i < n) total += (i64)v_sum(v_and(v_eq(v_load_part(s + i, n - i), want), v_load(first_ones + 16 - (n - i))));
    return total;
}

// Where t (m bytes) begins in s, or -1: 16 places at a time by the first and the last byte of t.
static __attribute__((noinline)) i64 index_of_long(const u8 *s, i64 n, const u8 *t, i64 m) {
    if (m == 0) return 0;
    if (m > n) return -1;
    v16 a = v_all(t[0]), z = v_all(t[m - 1]);
    i64 places = n - m + 1;
    for (i64 i = 0; i < places; i += 16) {
        u64 k;
        if (i + 16 <= places) {
            k = v_mask(v_and(v_eq(v_load(s + i), a), v_eq(v_load(s + i + m - 1), z)));
        } else {
            i64 r = places - i;
            k = v_mask(v_and(v_eq(v_load_part(s + i, r), a), v_eq(v_load_part(s + i + m - 1, r), z))) & v_first(r);
        }
        for (k &= V_ONES; k; k &= k - 1) {
            i64 j = i + v_at(k);
            if (same_bytes(s + j + 1, t + 1, m - 2)) return j;
        }
    }
    return -1;
}

// One byte is what programs look for most: that is done where it is asked for.
static inline i64 index_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    return m == 1 ? find_byte(s, n, t[0]) : index_of_long(s, n, t, m);
}

// Where t begins for the last time in s, or -1.
static i64 last_index_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    if (m == 0) return n;
    if (m > n) return -1;
    v16 a = v_all(t[0]), z = v_all(t[m - 1]);
    for (i64 end = n - m + 1; end > 0; end -= 16) { // the places before end
        i64 i = end >= 16 ? end - 16 : 0;
        u64 k;
        if (end >= 16) k = v_mask(v_and(v_eq(v_load(s + i), a), v_eq(v_load(s + i + m - 1), z)));
        else k = v_mask(v_and(v_eq(v_load_part(s, end), a), v_eq(v_load_part(s + m - 1, end), z))) & v_first(end);
        for (k &= V_ONES; k;) {
            i64 b = 63 - __builtin_clzll(k), j = i + b / V_BITS;
            if (m <= 2 || same_bytes(s + j + 1, t + 1, m - 2)) return j;
            k ^= 1ull << b;
        }
    }
    return -1;
}

// strings.Count for a non-empty sep: non-overlapping matches from the left.
static i64 count_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    if (m == 1) return count_byte(s, n, t[0]);
    i64 c = 0;
    for (;;) {
        i64 i = index_of(s, n, t, m);
        if (i < 0) return c;
        c++;
        s += i + m;
        n -= i + m;
    }
}

// --- UTF-8, as unicode/utf8 ---

// DecodeRuneInString for n > 0: the rune and its width; an invalid byte is RUNE_ERROR of width 1.
static i64 decode(const u8 *p, i64 n, i32 *r) {
    u8 b = p[0];
    if (b < 0x80) {
        *r = b;
        return 1;
    }
    u8 lo = 0x80, hi = 0xBF;
    i64 need;
    u32 v;
    if (b < 0xC2) goto bad;
    if (b < 0xE0) {
        need = 2;
        v = b & 0x1F;
    } else if (b < 0xF0) {
        need = 3;
        v = b & 0x0F;
        if (b == 0xE0) lo = 0xA0;
        if (b == 0xED) hi = 0x9F;
    } else if (b < 0xF5) {
        need = 4;
        v = b & 0x07;
        if (b == 0xF0) lo = 0x90;
        if (b == 0xF4) hi = 0x8F;
    } else {
        goto bad;
    }
    if (n < need || p[1] < lo || p[1] > hi) goto bad;
    v = v << 6 | (p[1] & 0x3F);
    for (i64 k = 2; k < need; k++) {
        if (p[k] < 0x80 || p[k] > 0xBF) goto bad;
        v = v << 6 | (p[k] & 0x3F);
    }
    *r = (i32)v;
    return need;
bad:
    *r = RUNE_ERROR;
    return 1;
}

// The width decode gives, for a byte p[0] >= 0x80, without the character itself.
static inline i64 wide_len(const u8 *p, i64 n) {
    u8 b = p[0];
    if (n >= 2 && is_two(p)) return 2;
    if (n >= 3 && b > 0xE0 && b < 0xF0 && b != 0xED && (p[1] & 0xC0) == 0x80 && (p[2] & 0xC0) == 0x80) return 3;
    if (n >= 4 && b > 0xF0 && b < 0xF4 && (p[1] & 0xC0) == 0x80 && (p[2] & 0xC0) == 0x80 && (p[3] & 0xC0) == 0x80) return 4;
    i32 r;
    return decode(p, n, &r);
}

// DecodeLastRuneInString for n > 0.
static i64 decode_last(const u8 *p, i64 n, i32 *r) {
    i64 end = n, start = end - 1;
    if (p[start] < 0x80) {
        *r = p[start];
        return 1;
    }
    i64 lim = end - 4;
    if (lim < 0) lim = 0;
    for (start--; start >= lim; start--)
        if ((p[start] & 0xC0) != 0x80) break;
    if (start < 0) start = 0;
    i64 size = decode(p + start, end - start, r);
    if (start + size != end) {
        *r = RUNE_ERROR;
        return 1;
    }
    return size;
}

static i64 rune_len(i32 r) {
    if (r < 0) return 3;
    if (r < 0x80) return 1;
    if (r < 0x800) return 2;
    if (r >= 0xD800 && r <= 0xDFFF) return 3;
    if (r < 0x10000) return 3;
    if (r <= 0x10FFFF) return 4;
    return 3;
}

// utf8.EncodeRune: invalid runes become U+FFFD.
static i64 encode(i32 r, u8 *p) {
    if (r >= 0 && r < 0x80) {
        p[0] = (u8)r;
        return 1;
    }
    if (r >= 0 && r < 0x800) {
        p[0] = (u8)(0xC0 | r >> 6);
        p[1] = (u8)(0x80 | (r & 0x3F));
        return 2;
    }
    if (r < 0 || r > 0x10FFFF || (r >= 0xD800 && r <= 0xDFFF)) r = RUNE_ERROR;
    if (r < 0x10000) {
        p[0] = (u8)(0xE0 | r >> 12);
        p[1] = (u8)(0x80 | (r >> 6 & 0x3F));
        p[2] = (u8)(0x80 | (r & 0x3F));
        return 3;
    }
    p[0] = (u8)(0xF0 | r >> 18);
    p[1] = (u8)(0x80 | (r >> 12 & 0x3F));
    p[2] = (u8)(0x80 | (r >> 6 & 0x3F));
    p[3] = (u8)(0x80 | (r & 0x3F));
    return 4;
}

static __attribute__((noinline)) i64 count_chars(const u8 *p, i64 n) { // of any bytes, one character after the other
    i64 c = 0;
    for (i64 i = 0; i < n; c++) i += p[i] < 0x80 ? 1 : wide_len(p + i, n - i);
    return c;
}

// What is wrong with the 16 bytes v that follow the 16 bytes b, if both are UTF-8: a byte that has to continue a
// character does not, or continues none, or the lead before it forbids this one (as decode). An unfinished character at the end is
// not seen. *follow are the bytes that continue one.
static inline v16 utf8_wrong(v16 v, v16 b, v16 *follow) {
    v16 p1 = v_prev(v, b, 1), p2 = v_prev(v, b, 2), p3 = v_prev(v, b, 3);
    v16 f = v_eq(v_and(v, v_all(0xC0)), v_all(0x80));
    v16 due = v_or(v_ge(p1, v_all(0xC2)), v_or(v_ge(p2, v_all(0xE0)), v_ge(p3, v_all(0xF0))));
    v16 a0 = v_ge(v, v_all(0xA0)), n90 = v_ge(v, v_all(0x90));
    v16 bad = v_xor(due, f);
    bad = v_or(bad, v_or(v_not_and(a0, v_eq(p1, v_all(0xE0))), v_and(a0, v_eq(p1, v_all(0xED)))));
    bad = v_or(bad, v_or(v_not_and(n90, v_eq(p1, v_all(0xF0))), v_and(n90, v_eq(p1, v_all(0xF4)))));
    bad = v_or(bad, v_or(v_ge(v, v_all(0xF5)), v_eq(v_and(v, v_all(0xFE)), v_all(0xC0))));
    *follow = f;
    return bad;
}

// The bytes from the first one that is not ASCII, rounded down to 16; or n.
static inline i64 ascii_len(const u8 *p, i64 n) {
    v16 high = v_all(0x80);
    if (n < 16) return n <= 0 || !v_any(v_ge(v_and(v_load_part(p, n), v_load(first_bytes + 16 - n)), high)) ? n : 0;
    i64 i = 0;
    for (; i + 64 <= n; i += 64) {
        v16 a = v_or(v_load(p + i), v_load(p + i + 16)), b = v_or(v_load(p + i + 32), v_load(p + i + 48));
        if (v_any(v_ge(v_or(a, b), high))) break;
    }
    for (; i + 16 <= n; i += 16)
        if (v_any(v_ge(v_load(p + i), high))) return i;
    return i == n || !v_any(v_ge(v_load(p + n - 16), high)) ? n : i;
}

// The characters of a text that is not all ASCII: every byte that does not continue one, if it is UTF-8.
static __attribute__((noinline)) i64 count_wide(const u8 *p, i64 n, i64 i) {
    v16 zero = v_all(0), one = v_all(1), before = zero, bad = zero, f;
    i64 less = 0;
    for (; i + 16 <= n; i += 16) {
        v16 v = v_load(p + i);
        bad = v_or(bad, utf8_wrong(v, before, &f));
        less += (i64)v_sum(v_and(f, one));
        before = v;
    }
    // The rest, with zeros behind it: they show an unfinished character.
    v16 v = i < n ? v_and(v_load_part(p + i, n - i), v_load(first_bytes + 16 - (n - i))) : zero;
    bad = v_or(bad, utf8_wrong(v, before, &f));
    less += (i64)v_sum(v_and(f, one));
    return v_any(bad) ? count_chars(p, n) : n - less;
}

i64 rt_runecount(Str *s) {
    i64 n = s->len, i = ascii_len(s->p, n);
    return i == n ? n : count_wide(s->p, n, i);
}

// 0 = ASCII non-space, 1 = ASCII space (' ', '\t'..'\r'), 2 = non-ASCII (>= 0x80)
static const u8 space_cls[256] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
};

// unicode.IsSpace
static int is_space(i32 r) {
    if (r <= 0xFF) return r == ' ' || (r >= 9 && r <= 13) || r == 0x85 || r == 0xA0;
    return r == 0x1680 || (r >= 0x2000 && r <= 0x200A) || r == 0x2028 || r == 0x2029 || r == 0x202F ||
           r == 0x205F || r == 0x3000;
}

static i32 case_map(const i32 (*t)[4], i64 n, i32 r) {
    i64 lo = 0, hi = n;
    while (lo < hi) {
        i64 m = (lo + hi) / 2;
        if (r < t[m][0]) {
            hi = m;
        } else if (r > t[m][1]) {
            lo = m + 1;
        } else {
            if (t[m][2] == 1 || ((r - t[m][0]) & 1) == 0) return r + t[m][3];
            return r;
        }
    }
    return r;
}

static i32 to_upper(i32 r) {
    if (r < 0x80) return r >= 'a' && r <= 'z' ? r - 32 : r;
    return case_map(uc_upper, sizeof uc_upper / sizeof uc_upper[0], r);
}

static i32 to_lower(i32 r) {
    if (r < 0x80) return r >= 'A' && r <= 'Z' ? r + 32 : r;
    return case_map(uc_lower, sizeof uc_lower / sizeof uc_lower[0], r);
}

// The ASCII letters of v that change: those from `from` on, 26 of them.
static inline v16 letters(v16 v, u8 from) { return v_not_and(v_ge(v, v_all(from + 26)), v_ge(v, v_all(from))); }

// strings.ToUpper / ToLower: rune by rune; an invalid byte becomes U+FFFD.
static Str *map_case(Str *s, int upper) {
    const u8 *p = s->p;
    i64 n = s->len, i;
    u8 from = upper ? 'a' : 'A';
    if (ascii_len(p, n) == n) {
        v16 bit = v_all(0x20);
        if (n < 16) {
            if (n == 0) return s;
            v16 v = v_and(v_load_part(p, n), v_load(first_bytes + 16 - n)), c = letters(v, from);
            if (!v_any(c)) return s;
            u8 b[16];
            v_store(b, v_xor(v, v_and(c, bit)));
            return str_new(b, n);
        }
        for (i = 0; i + 16 <= n; i += 16)
            if (v_any(letters(v_load(p + i), from))) break;
        if (i + 16 > n && !v_any(letters(v_load(p + n - 16), from))) return s;
        u8 *q;
        Str *r = str_buf(n, &q);
        for (i = 0; i + 16 <= n; i += 16) {
            v16 v = v_load(p + i);
            v_store(q + i, v_xor(v, v_and(letters(v, from), bit)));
        }
        v16 v = v_load(p + n - 16);
        v_store(q + n - 16, v_xor(v, v_and(letters(v, from), bit)));
        return r;
    }
    i64 len = 0;
    i32 r;
    for (i = 0; i < n;) {
        i += decode(p + i, n - i, &r);
        len += rune_len(upper ? to_upper(r) : to_lower(r));
    }
    u8 *q;
    Str *res = str_buf(len, &q);
    for (i = 0; i < n;) {
        i += decode(p + i, n - i, &r);
        q += encode(upper ? to_upper(r) : to_lower(r), q);
    }
    return res;
}

Str *str_upper(Str *s) { return map_case(s, 1); }
Str *str_lower(Str *s) { return map_case(s, 0); }

Str *str_capitalize(Str *s) {
    i32 r;
    i64 n = s->len ? decode(s->p, s->len, &r) : 0;
    return rt_cat(map_case(slice(s, 0, n), 1), map_case(slice(s, n, s->len), 0));
}

// --- quote and indexing ---

static const char hexdig[] = "0123456789abcdef";

Str *quote(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    u8 q = '\'';
    if (index_of(p, n, (const u8 *)"'", 1) >= 0 && index_of(p, n, (const u8 *)"\"", 1) < 0) q = '"';
    i64 len = 2;
    i32 r;
    for (i64 i = 0; i < n;) {
        i64 w = decode(p + i, n - i, &r);
        if (r == q || r == '\\' || r == '\n' || r == '\t' || r == '\r') len += 2;
        else if (r < 32 || r == 127 || (r == RUNE_ERROR && w == 1)) len += 4;
        else if (!rune_isprint(r)) len += rune_escape(r, NULL);
        else len += w;
        i += w;
    }
    u8 *b;
    Str *res = str_buf(len, &b);
    *b++ = q;
    for (i64 i = 0; i < n;) {
        i64 w = decode(p + i, n - i, &r);
        if (r == q || r == '\\') {
            *b++ = '\\';
            *b++ = (u8)r;
        } else if (r == '\n' || r == '\t' || r == '\r') {
            *b++ = '\\';
            *b++ = r == '\n' ? 'n' : r == '\t' ? 't' : 'r';
        } else if (r < 32 || r == 127 || (r == RUNE_ERROR && w == 1)) {
            *b++ = '\\';
            *b++ = 'x';
            *b++ = (u8)hexdig[p[i] >> 4];
            *b++ = (u8)hexdig[p[i] & 15];
        } else if (!rune_isprint(r)) { // as Python's repr: a separator or an invisible character is written out
            b += rune_escape(r, b);
        } else {
            memcpy(b, p + i, w);
            b += w;
        }
        i += w;
    }
    *b = q;
    return res;
}

static _Noreturn void bad_index(i64 i, i64 n) { failf("index out of range [%d] with length %d", i, n); }

static __attribute__((noinline, cold)) Str *bad_index_str(i64 i, i64 n) { bad_index(i, n); }

static __attribute__((noinline, cold)) i64 bad_index_i64(i64 i, i64 n) { bad_index(i, n); }

Str *strAt(Str *s, i64 i) {
    i64 n = s->len;
    if (__builtin_expect((u64)i >= (u64)n, 0)) return bad_index_str(i, n);
    u8 c = s->p[i];
    Str *base = rt_str_tab.one;
    if (__builtin_expect(!base[0].len, 0)) return rt_str_init_one(c);
    return &base[c];
}

i64 byteAt(Str *s, i64 i) {
    i64 n = s->len;
    if (__builtin_expect((u64)i >= (u64)n, 0)) return bad_index_i64(i, n);
    return s->p[i];
}

Str *strBack(Str *s, i64 i) {
    i64 n = s->len;
    i64 idx = (i64)((u64)n + (u64)i);
    if (__builtin_expect((u64)idx >= (u64)n, 0)) return bad_index_str(idx, n);
    u8 c = s->p[idx];
    Str *base = rt_str_tab.one;
    if (__builtin_expect(!base[0].len, 0)) return rt_str_init_one(c);
    return &base[c];
}

_Noreturn void rt_bad_bound(i64 x) { failf("negative slice bound %d", x); }

static i64 fix_bound(i64 n, i64 x, i64 k, i64 def, i64 low, i64 high) {
    if (k == NO_BOUND) return def;
    if (k == FROM_END) x = (i64)((u64)x + (u64)n);
    else if (x < 0) rt_bad_bound(x);
    if (x < low) x = low;
    return x > high ? high : x;
}

void rt_bounds(i64 n, i64 a, i64 ka, i64 b, i64 kb, i64 step, i64 *lo, i64 *hi) {
    if (step == 0) failc("a slice step cannot be 0");
    i64 low = 0, high = n;
    if (step < 0) low = -1, high = n - 1;
    if (step > 0) {
        *lo = fix_bound(n, a, ka, low, low, high);
        *hi = fix_bound(n, b, kb, high, low, high);
    } else {
        *lo = fix_bound(n, a, ka, high, low, high);
        *hi = fix_bound(n, b, kb, low, low, high);
    }
}

__attribute__((noinline)) Str *slice_step(Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    i64 lo, hi;
    rt_bounds(s->len, a, ka, b, kb, step, &lo, &hi);
    if (step == -1 && ka == NO_BOUND && kb == NO_BOUND) { // reverse whole characters
        i64 n = s->len;
        if (n <= 1) return s;
        const u8 *p = s->p;
        i64 i = 0;
        for (; i + 8 <= n; i += 8) {
            u64 w;
            __builtin_memcpy(&w, p + i, 8);
            if (w & 0x8080808080808080ull) break;
        }
        for (; i < n; i++)
            if (p[i] >= 0x80) break;
        u8 *q;
        Str *res = str_buf(n, &q);
        if (i == n) {
            i64 k = 0;
            for (; k + 8 <= n; k += 8) {
                u64 w;
                __builtin_memcpy(&w, p + n - k - 8, 8);
                w = __builtin_bswap64(w);
                __builtin_memcpy(q + k, &w, 8);
            }
            for (; k < n; k++) q[k] = p[n - 1 - k];
            return res;
        }
        i32 r;
        for (i64 m = n; m > 0;) {
            i64 w = decode_last(p, m, &r);
            memcpy(q, p + m - w, w);
            q += w;
            m -= w;
        }
        return res;
    }
    i64 cnt = 0;
    for (i64 i = lo; step > 0 ? i < hi : i > hi; i = (i64)((u64)i + (u64)step)) {
        if (i < 0) failf("index out of range [%d]", i); // i + step wrapped around, as in Go
        cnt++;
    }
    if (cnt == 0) return empty();
    if (cnt == 1) return one_byte(s->p[lo]);
    u8 *q;
    Str *res = str_buf(cnt, &q);
    for (i64 j = 0; j < cnt; j++) q[j] = s->p[(i64)((u64)lo + (u64)j * (u64)step)];
    return res;
}

__attribute__((noinline)) Str *slice_cut(Str *s, i64 lo, i64 hi) { return hi <= lo ? empty() : slice(s, lo, hi); }

// Programs have it inlined (--release), and there little of the bounds is left: their kinds and the step are constants. So
// what it calls is not static.
Str *strSlice(Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    if (__builtin_expect(step != 1, 0)) return slice_step(s, a, ka, b, kb, step);
    i64 lo = bound1(s->len, a, ka, 0), hi = bound1(s->len, b, kb, s->len);
    return slice_cut(s, lo, hi);
}

i64 strRuneLen(Str *s, i64 i) {
    if (i >= s->len) return 0;
    if (s->p[i] < 0x80) return 1;
    return wide_len(s->p + i, s->len - i);
}

Str *strSub(Str *s, i64 i, i64 n) { return view(s->p + i, n); }

// Characters as numbers (compiler/ir/chars.zepto): one of a single byte is this byte, 0 to 255; a longer one is its bytes, the
// first one highest, so more than 255; the empty text is -1. The small functions are compiled into programs too
// (release/rt_inline.sh).
// Characters of three and four bytes come again and again too: the texts made last are kept, each at the place of its number.
// They never lie in the memory of a request, which ends before others that have got the same text from here.
#define WIDE 2048
static struct {
    i64 c;
    Str *s;
} wide_tab[WIDE];
static inline i64 wide_at(i64 c) { return ((u32)c * 0x9E3779B1u >> 16) & (WIDE - 1); }

static __attribute__((noinline)) Str *char_make(i64 c) {
    if (c < 0) return empty();
    u8 b[4];
    i64 w = c < 0x10000 ? 2 : c < 0x1000000 ? 3 : 4;
    for (i64 k = 0; k < w; k++) b[k] = (u8)(c >> (8 * (w - 1 - k)));
    if (w == 2 && is_two(b)) return two_byte(b);
    bool arena = rt_arena_on;
    rt_arena_on = false;
    Str *s = str_new(b, w);
    rt_arena_on = arena;
    i64 at = wide_at(c);
    wide_tab[at].c = c, wide_tab[at].s = s;
    return s;
}
static inline Str *wide_char(i64 c) {
    i64 at = wide_at(c);
    return wide_tab[at].c == c ? wide_tab[at].s : char_make(c);
}

__attribute__((noinline)) Str *char_str_long(i64 c) {
    if (c >= 0x10000) return wide_char(c);
    Str *h = &two_tab.h[(c >> 8 & 0x1F) << 6 | (c & 0x3F)];
    return c >= 0xC280 && c < 0xE000 && (c & 0xC0) == 0x80 && h->len ? h : char_make(c);
}
Str *char_str(i64 c) { return (u64)c < 256 ? one_byte((u8)c) : char_str_long(c); }

// The order of two characters as texts: less than 0, 0 or more than 0. Their first bytes decide, wherever these stand.
static inline i64 first_high(i64 c) { return c < 256 ? c * (1 << 24) : c < 0x10000 ? c << 16 : c < 0x1000000 ? c << 8 : c; }
i64 charCmp(i64 a, i64 b) { return first_high(a) - first_high(b); }

// The character that begins at byte i, which is there: its number, and above the 32 bits of it the number of its bytes.
i64 strCharAt(Str *s, i64 i) {
    const u8 *p = s->p + i;
    if (s->len - i >= 2 && is_two(p)) return (i64)2 << 32 | p[0] << 8 | p[1];
    i64 w = wide_len(p, s->len - i), c = 0;
    for (i64 k = 0; k < w; k++) c = c << 8 | p[k];
    return w << 32 | c;
}
i64 char_ord(i64 c) { // of 256 or more, or -1
    if (c < 0) return ord(empty());
    i64 r = c & 0x3F, high = c < 0x10000 ? 0x1F : c < 0x1000000 ? 0x0F : 0x07;
    for (int k = 6; (c >>= 8) != 0; k += 6) r |= (c & (c < 256 ? high : 0x3F)) << k;
    return r;
}
i64 char_code(i64 n) { // the number of chr(n)
    if ((u64)n < 0x80) return n;
    Str *s = chr(n);
    return strCharAt(s, 0) & 0xFFFFFFFF;
}
i64 strIsChar(Str *s, i64 c) {
    if ((u64)c < 256) return s->len == 1 && s->p[0] == (u8)c;
    return strEq(s, char_str_long(c));
}
i64 strHasChar(Str *s, i64 c) {
    if ((u64)c < 256) return find_byte(s->p, s->len, (u8)c) >= 0;
    return strHas(s, char_str_long(c));
}
// Whether c is one of the characters of ASCII whose bits are set; none stands for the empty text.
i64 char_in(i64 c, i64 lo, i64 hi, i64 none) {
    if ((u64)c < 128) return ((u64)(c < 64 ? lo : hi) >> (c & 63)) & 1;
    return c < 0 ? none : 0;
}

// The texts of the characters of s in a, which has room for them: returns how many.
static inline i64 chars_into(Str *s, Str **a, i64 room) {
    const u8 *p = s->p;
    i64 n = s->len, k = 0, made = 0;
    StrPool pool = {0, 0};
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) one_init();
    for (i64 i = 0; i < n; k++) {
        if (p[i] < 0x80) {
            a[k] = &rt_str_tab.one[p[i++]];
            continue;
        }
        i64 m = wide_len(p + i, n - i);
        if (m <= 2) {
            a[k] = m == 1 ? one_byte(p[i]) : two_byte(p + i);
        } else {
            i64 c = p[i] << 16 | p[i + 1] << 8 | p[i + 2];
            if (m == 4) c = c << 8 | p[i + 3];
            i64 at = wide_at(c);
            if (wide_tab[at].c == c) a[k] = wide_tab[at].s;
            else if (made < 256 + k / 32) a[k] = char_make(c), made++;
            else a[k] = pool_slice(&pool, p, i, i + m, room - k); // a text of very many characters: too many for the table
        }
        i += m;
    }
    return k;
}

List *strChars(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    bool plain = ascii_len(p, n) == n;
    List *l;
    if (n <= 24) { // a word: one block with room for as many characters as it has bytes
        l = rt_alloc(sizeof(List) + (u64)n * sizeof(Str *), SCAN);
        l->len = l->cap = n, l->esz = 8, l->kind = SCAN, l->data = l + 1;
    } else {
        l = list_new(plain ? n : rt_runecount(s), 8, SCAN);
    }
    Str **a = l->data;
    if (!plain) {
        l->len = chars_into(s, a, l->cap);
        return l;
    }
    if (__builtin_expect(!rt_str_tab.one[0].len, 0)) one_init();
    for (i64 i = 0; i < n; i++) a[i] = &rt_str_tab.one[p[i]];
    return l;
}

// --- s + x ---

// Building a string with s += x in a loop is linear: a result with a first part of 256 bytes or more gets a buffer of twice
// its size, and a string that still ends where the used part of its buffer ends is extended in place. Only bytes that no
// string refers to yet are written. There are 8 buffers. The one that costs least to lose goes first: its worth is its length
// and what the lost ones were worth, counted from its last step. So short texts drive out a long one only after they have
// cost as much as its copy, and all steps together stay linear while no more than 8 long texts grow at the same time.
// Only + and variables that grow (below) come here. An f-string is a plain copy of its parts (strConcatN).
#define NCAT 8
static u8 *cat_p[NCAT];
static i64 cat_len[NCAT], cat_cap[NCAT], cat_last; // cat_last: where the last step was, most often that of the next one
static u64 cat_worth[NCAT], cat_lost;              // 0 for one that is free

// The collector (gc.c) takes these pointers away while it marks, and brings back those that something else points to.
void rt_cat_swap(u64 hold[NCAT]) {
    static bool away;
    for (i64 i = 0; i < NCAT; i++) {
        if (away) {
            if (!(cat_p[i] = (u8 *)hold[i])) cat_worth[i] = 0;
        }
        else hold[i] = (u64)cat_p[i], cat_p[i] = 0;
    }
    away = !away;
}

// The memory of a request (gc.c) is given back: buffers in it are forgotten.
void rt_cat_forget(u8 *lo, u8 *hi) {
    for (i64 i = 0; i < NCAT; i++)
        if (cat_p[i] >= lo && cat_p[i] < hi) cat_p[i] = 0, cat_worth[i] = 0;
}

// cat_find is the buffer whose used part is these bytes, or -1; cat_room is one for another text.
static inline __attribute__((always_inline)) i64 cat_find(const u8 *p, i64 len) {
    i64 j = cat_last;
    if (cat_p[j] == p && cat_len[j] == len) return j;
    for (j = NCAT - 1; j >= 0; j--)
        if (cat_p[j] == p && cat_len[j] == len) break;
    return j;
}
static inline __attribute__((always_inline)) i64 cat_room(void) {
    i64 k = cat_last;
    if (cat_worth[k] == 0) return k;
    for (i64 j = 0; j < NCAT; j++)
        if (cat_worth[j] < cat_worth[k]) k = j;
    if (cat_worth[k]) cat_lost = cat_worth[k];
    return k;
}
static inline __attribute__((always_inline)) void cat_put(i64 j, u8 *p, i64 len, i64 cap) {
    cat_p[j] = p, cat_len[j] = len, cat_cap[j] = cap, cat_worth[j] = cat_lost + (u64)len, cat_last = j;
}

static inline __attribute__((always_inline)) Str *cat_grow(Str *a, Str **more, i64 n, i64 len) { // a is long, len is the length of a and the n others
    i64 al = a->len, j = cat_find(a->p, al), cap;
    u8 *p;
    if (j < 0 || len > (cap = cat_cap[j])) { // as Go's append: a bigger buffer
        cap = 2 * len;
        p = rt_alloc((u64)cap, ATOMIC); // may collect: the buffers change
        memcpy(p, a->p, (size_t)al);
        if (j < 0) j = cat_room();
    } else {
        p = cat_p[j];
    }
    u8 *q = p + al;
    for (i64 k = 0; k < n; k++) {
        copy_bytes(q, more[k]->p, more[k]->len);
        q += more[k]->len;
    }
    cat_put(j, p, len, cap);
    return view_alloc(p, len);
}

static __attribute__((noinline)) Str *cat_long(Str *a, Str *b) { return cat_grow(a, &b, 1, a->len + b->len); }

// a + b
Str *strCat(Str *a, Str *b) {
    i64 al = a->len, bl = b->len;
    if (bl == 0) return a;
    if (al == 0) return b;
    if (al >= 256) return cat_long(a, b);
    u8 *p;
    Str *r = str_buf(al + bl, &p);
    copy_bytes(p, a->p, al);
    copy_bytes(p + al, b->p, bl);
    return r;
}

// strConcatN joins the parts of an f-string.
#define GROW_LARGE (64 << 10)
Str *strConcatN(Str **parts, i64 n) {
    i64 len = 0;
    for (i64 i = 0; i < n; i++) len += parts[i]->len;
    u8 *b;
    Str *s = str_buf(len, &b);
    for (i64 i = 0; i < n; i++) {
        i64 k = parts[i]->len;
        copy_bytes(b, parts[i]->p, k);
        b += k;
    }
    if (len > GROW_LARGE) __builtin_memset(parts, 0, (size_t)n * 8); // as in rt_out_parts: they would keep large texts alive
    return s;
}

// strCatN is a + b + c + ...: one new text instead of one per +.
Str *strCatN(Str **parts, i64 n) {
    while (n > 1 && parts[0]->len == 0) parts++, n--;
    if (parts[0]->len < 256) return strConcatN(parts, n);
    i64 len = 0;
    for (i64 i = 0; i < n; i++) len += parts[i]->len;
    if (len == parts[0]->len) return parts[0];
    Str *s = cat_grow(parts[0], parts + 1, n - 1, len);
    if (len > GROW_LARGE) __builtin_memset(parts, 0, (size_t)n * 8);
    return s;
}

// --- a variable that grows ---

// See Growing in strings.h. The room behind a text that was given out belongs to one owner, or two would write there: to the
// buffers of s + x. There whoever goes on with the text finds it: this variable, another one (a, b = b, a), a function that
// takes a page and gives back a longer one, or +. The variable has a buffer only while no text of its value lies there.
#define GROW_COPY 4096 // the first text of a value is a copy up to this length, and the buffer serves again

static void grow_own(Growing *g) { // its buffer is gone: the first one serves again
    g->p = g->at = g->end = g->own, g->how = sizeof g->own | (g->how & GROW_READ);
}
// Both put n bytes behind the value: those at s, or room for them if s is 0. If the value lies in no buffer it is `made`.
static __attribute__((noinline)) void grow_slow(Growing *g, Str *made, const u8 *s, i64 n) {
    const u8 *old = g->p;
    u8 *q = g->p;
    i64 len = g->at - old, size = g->how & ~GROW_BITS, how = g->how & GROW_BITS, j = -1;
    if (len == 0 && made) {
        old = made->p, len = made->len;
        if (len >= 256) j = cat_find(old, len);
        if (j >= 0) q = cat_p[j], size = cat_cap[j] & ~GROW_BITS, how |= GROW_GONE;
    }
    if (len + n > size) { // there may be no memory, and the program catches that: g and the buffers change only behind it
        size = (2 * (len + n) + 79) & ~GROW_BITS;
        q = rt_alloc((u64)size, ATOMIC);
        how = (how & ~GROW_GONE) | (size > GROW_LARGE ? GROW_GONE : 0);
    }
    if (j >= 0) cat_p[j] = 0, cat_worth[j] = 0, cat_last = j;
    if (q != old) copy_bytes(q, old, len);
    if (s) copy_bytes(q + len, s, n);
    g->p = q, g->at = q + len + n, g->end = q + size, g->made = 0, g->how = size | how;
}
static __attribute__((noinline)) void grow_more(Growing *g, Str *made, const u8 *s, i64 n) {
    if (n <= 0) return;
    if (!made || made->len < 256 || g->at != g->p) return grow_slow(g, made, s, n);
    // most often the text that was given out last, with room behind it
    i64 len = made->len, j = cat_last, cap = cat_cap[j] & ~GROW_BITS;
    u8 *q = cat_p[j];
    if (q != made->p || cat_len[j] != len || len + n > cap) return grow_slow(g, made, s, n);
    cat_p[j] = 0, cat_worth[j] = 0;
    if (s) copy_bytes(q + len, s, n);
    g->how = cap | (g->how & GROW_BITS) | GROW_GONE;
    g->p = q, g->at = q + len + n, g->end = q + cap, g->made = 0;
}
static __attribute__((noinline)) Str *grow_make(Growing *g) {
    u8 *p = g->p;
    i64 n = g->at - p;
    if (n < 256) return g->made = n == 0 ? empty() : n == 1 ? one_byte(p[0]) : str_new(p, n);
    if (n <= GROW_COPY && !(g->how & GROW_READ)) {
        g->how |= GROW_READ;
        return g->made = str_new(p, n);
    }
    i64 cap = g->end - p;
    bool much = !(g->how & GROW_GONE) && cap > 4 * n;
    if (much) { // a short text would hold a large buffer: it gets another one, and this one serves again
        cap = 2 * n, p = rt_alloc((u64)cap, ATOMIC);
        copy_bytes(p, g->p, n);
    }
    Str *s = view_alloc(p, n); // may collect: the buffers change
    cat_put(cat_room(), p, n, cap);
    if (much) g->at = g->end = g->p;
    else grow_own(g);
    return g->made = s;
}
// The value ends, and there is something in `how`.
__attribute__((noinline)) void grow_end(Growing *g) {
    if (g->how & GROW_GONE) grow_own(g);
    g->how &= ~GROW_BITS;
}
void grow_new(Growing *g) { g->p = g->at = g->own, g->end = g->own + sizeof g->own, g->how = sizeof g->own, g->made = 0; }
void grow_clear(Growing *g) {
    if (g->how & GROW_BITS) grow_end(g);
    g->at = g->p, g->end = g->p + (g->how & ~GROW_BITS), g->made = 0;
}
void grow_set(Growing *g, Str *s) {
    if (g->how & GROW_BITS) grow_end(g);
    g->at = g->end = g->p, g->made = s;
    if (s->len >= 256) g->how |= GROW_READ; // see grow_part
}
Str *grow_text(Growing *g) { return g->made ? g->made : grow_make(g); }
i64 grow_len(Growing *g) { return g->made ? g->made->len : g->at - g->p; }
static __attribute__((noinline)) void grow_part(Growing *g, Str *s) { // a long part, or no room for it
    if (g->at != g->p || (g->made && g->made->len)) return grow_more(g, g->made, s->p, s->len);
    g->end = g->p, g->made = s; // the empty text and s: s itself, no copy
    if (s->len >= 256) g->how |= GROW_READ; // it may be a text that grows from hand to hand
}
void grow_add(Growing *g, Str *s) {
    u8 *at = g->at;
    i64 n = s->len;
    if (n >= g->end - at || n >= 256) return grow_part(g, s);
    g->at = at + n, g->made = at == g->p ? s : 0; // the first part is a text already
    copy_bytes(at, s->p, n);
}
// All parts or, if there is no memory for them, none: for a program that may catch that.
void grow_parts(Growing *g, Str **parts, i64 n) {
    Str *made = g->made;
    if (g->at == g->p && (!made || made->len == 0) && parts[0]->len >= 256) { // it may be a text that grows from hand to hand
        made = *parts++, n--, g->how |= GROW_READ;
        g->end = g->p; // the value is still empty, and the next step goes on with `made`
    }
    i64 len = 0;
    for (i64 i = 0; i < n; i++) len += parts[i]->len;
    if (len == 0) {
        if (made != g->made) g->made = made;
        return;
    }
    if (g->end - g->at < len) grow_more(g, made, 0, len);
    else g->at += len, g->made = 0;
    u8 *q = g->at - len;
    for (i64 i = 0; i < n; i++) {
        copy_bytes(q, parts[i]->p, parts[i]->len);
        q += parts[i]->len;
    }
}
void grow_word(Growing *g, u64 w, i64 n) {
    if (g->end - g->at < 8) return grow_more(g, g->made, (u8 *)&w, n);
    __builtin_memcpy(g->at, &w, 8);
    g->at += n, g->made = 0;
}
static __attribute__((noinline)) void grow_wide(Growing *g, i64 c) {
    u8 b[4];
    i64 w = c < 0 ? 0 : c < 256 ? 1 : c < 0x10000 ? 2 : c < 0x1000000 ? 3 : 4;
    for (i64 k = 0; k < w; k++) b[k] = (u8)(c >> (8 * (w - 1 - k)));
    grow_more(g, g->made, b, w);
}
void grow_char(Growing *g, i64 c) {
    if ((u64)c >= 256 || g->at == g->end) return grow_wide(g, c);
    *g->at++ = (u8)c, g->made = 0;
}

// strings.Repeat's checks: the length of count copies of a string of len bytes.
static i64 repeat_len(i64 len, i64 count) {
    if (count < 0) failc("strings: negative Repeat count");
    u64 r;
    if (__builtin_mul_overflow((u64)len, (u64)count, &r) || r > (u64)MAX_INT)
        failc("strings: Repeat output length overflow");
    if (r > (u64)1 << 48) failc("makeslice: len out of range"); // more than Go can allocate

    return (i64)r;
}

static u8 *put_repeat(u8 *q, Str *s, i64 count) {
    i64 sl = s->len;
    if (sl == 0 || count == 0) return q;
    if (sl == 1) {
        u8 c = s->p[0];
        if (count <= 8) {
            for (i64 i = 0; i < count; i++) q[i] = c;
        } else {
            memset(q, c, (size_t)count);
        }
        return q + count;
    }
    for (i64 i = 0; i < count; i++, q += sl) copy_bytes(q, s->p, sl);
    return q;
}

Str *strRepeat(Str *s, i64 n) {
    if (n < 0) n = 0;
    if (n == 0) return empty();
    if (n == 1) return s;
    i64 len = repeat_len(s->len, n);
    if (len == s->len) return s;
    u8 *q;
    Str *r = str_buf(len, &q);
    put_repeat(q, s, n);
    return r;
}

// --- searching ---

static LONG_JOB Str *str_join_job(Str *sep, List *l) {
    i64 n = l->len;
    if (n == 0) return empty();
    Str **a = l->data;
    if (n == 1) return a[0];
    i64 sl = sep->len;
    i64 len = sl * (n - 1);
    for (i64 i = 0; i < n; i++) len += a[i]->len;
    if (len == 0) return empty();
    u8 *q;
    Str *r = str_buf(len, &q);
    if (sl == 0) {
        for (i64 i = 0; i < n; i++) {
            i64 al = a[i]->len;
            copy_bytes(q, a[i]->p, al);
            q += al;
        }
        return r;
    }
    if (sl == 1) {
        u8 sb = sep->p[0];
        i64 al0 = a[0]->len;
        copy_bytes(q, a[0]->p, al0);
        q += al0;
        for (i64 i = 1; i < n; i++) {
            *q++ = sb;
            i64 al = a[i]->len;
            copy_bytes(q, a[i]->p, al);
            q += al;
        }
        return r;
    }
    i64 al0 = a[0]->len;
    copy_bytes(q, a[0]->p, al0);
    q += al0;
    const u8 *sp = sep->p;
    for (i64 i = 1; i < n; i++) {
        copy_bytes(q, sp, sl);
        q += sl;
        i64 al = a[i]->len;
        copy_bytes(q, a[i]->p, al);
        q += al;
    }
    return r;
}

Str *str_join(Str *sep, List *l) {
    rt_long_job(l->len * 16);
    return str_join_job(sep, l);
}

i64 strHas(Str *s, Str *sub) { return index_of(s->p, s->len, sub->p, sub->len) >= 0; }

// A byte beyond ASCII comes, and no place before i is the one: those that end before that byte, then the whole text.
static __attribute__((noinline, cold)) i64 has_lower_slow(Str *s, Str *sub, i64 i) {
    i64 end = i;
    while (end < s->len && s->p[end] < 0x80) end++;
    Str head = {end - i, s->p + i};
    return strHasLower(&head, sub) || strHas(str_lower(s), sub);
}

static inline v16 small(v16 v) { return v_or(v, v_and(letters(v, 'A'), v_all(0x20))); }

// Whether the n bytes at p, all ASCII, are those at t when they are in small letters.
static bool same_small(const u8 *p, const u8 *t, i64 n) {
    i64 i = 0;
    for (; n - i >= 16; i += 16)
        if (!v_zero(v_xor(small(v_load(p + i)), v_load(t + i)))) return false;
    if (i >= n) return true;
    u64 all = v_first(n - i);
    return (v_mask(v_eq(small(v_load_part(p + i, n - i)), v_load_part(t + i, n - i))) & all) == all;
}

// sub in s.lower(), without making that text: 16 places at a time by the first and the last byte of sub, as in
// index_of_long. That holds for ASCII only: a letter beyond it can change its length or become ASCII. So no byte may be
// passed over unseen before the answer is no, nor before a place that is compared.
i64 strHasLower(Str *s, Str *sub) {
    const u8 *p = s->p, *t = sub->p;
    i64 n = s->len, m = sub->len, places = n - m + 1;
    if (m == 0) return 1;
    if (places <= 0) return ascii_len(p, n) == n ? 0 : has_lower_slow(s, sub, 0);
    if (m > 17 && ascii_len(p + 16, m - 17) != m - 17) return has_lower_slow(s, sub, 0); // between the first two blocks
    v16 a = v_all(t[0]), z = v_all(t[m - 1]), high = v_all(0x80);
    for (i64 i = 0; i < places; i += 16) {
        u64 k;
        if (i + 16 <= places) {
            v16 x = v_load(p + i), y = v_load(p + i + m - 1);
            if (v_any(v_ge(v_or(x, y), high))) return has_lower_slow(s, sub, i);
            k = v_mask(v_and(v_eq(small(x), a), v_eq(small(y), z)));
        } else {
            i64 r = places - i, q = n - i < 16 ? n - i : 16; // of x also the bytes that begin no place
            v16 x = v_load_part(p + i, q), y = v_load_part(p + i + m - 1, r);
            if (v_mask(v_ge(x, high)) & v_first(q) || v_mask(v_ge(y, high)) & v_first(r)) return has_lower_slow(s, sub, i);
            k = v_mask(v_and(v_eq(small(x), a), v_eq(small(y), z))) & v_first(r);
        }
        for (k &= V_ONES; k; k &= k - 1)
            if (m <= 2 || same_small(p + i + v_at(k) + 1, t + 1, m - 2)) return 1;
    }
    return 0;
}

i64 str_find(Str *s, Str *x) { return index_of(s->p, s->len, x->p, x->len); }
i64 str_rfind(Str *s, Str *x) { return last_index_of(s->p, s->len, x->p, x->len); }

i64 str_find_(Str *s, Str *x, i64 from) {
    if (from < 0) failf("negative start %d", from);
    if (from > s->len) return -1;
    i64 i = index_of(s->p + from, s->len - from, x->p, x->len);
    return i >= 0 ? i + from : -1;
}

i64 str_count(Str *s, Str *x) {
    if (x->len == 0) return rt_runecount(s) + 1;
    return count_of(s->p, s->len, x->p, x->len);
}

// Small enough to be compiled into programs (--release): most tests end at the first byte, or the last.
i64 str_startswith(Str *s, Str *x) {
    i64 n = x->len;
    if (s->len < n) return 0;
    if (n == 0) return 1;
    return s->p[0] == x->p[0] && (n == 1 || rt_same_bytes(s->p, x->p, n));
}
i64 str_endswith(Str *s, Str *x) { // by its last byte
    i64 n = x->len, at = s->len - n;
    if (at < 0) return 0;
    if (n == 0) return 1;
    return s->p[s->len - 1] == x->p[n - 1] && (n == 1 || rt_same_bytes(s->p + at, x->p, n));
}
Str *str_removeprefix(Str *s, Str *x) { return str_startswith(s, x) ? slice(s, x->len, s->len) : s; }
Str *str_removesuffix(Str *s, Str *x) { return str_endswith(s, x) ? slice(s, 0, s->len - x->len) : s; }

u64 *str_partition(Str *s, Str *sep) {
    u64 *t = rt_alloc(24, SCAN);
    i64 i = index_of(s->p, s->len, sep->p, sep->len);
    if (i >= 0) {
        t[0] = (u64)slice(s, 0, i);
        t[1] = (u64)sep;
        t[2] = (u64)slice(s, i + sep->len, s->len);
    } else {
        t[0] = (u64)s;
        t[1] = (u64)empty();
        t[2] = (u64)empty();
    }
    return t;
}

// strings.Replace
Str *str_replace_(Str *s, Str *old, Str *new, i64 n) {
    if ((old->len == new->len && rt_same_bytes(old->p, new->p, old->len)) || n == 0) return s;
    i64 first = 0, m;
    if (old->len == 0) {
        m = rt_runecount(s) + 1;
    } else {
        first = index_of(s->p, s->len, old->p, old->len);
        if (first < 0) return s;
        i64 rest = first + old->len;
        m = n == 1 ? 1 : 1 + count_of(s->p + rest, s->len - rest, old->p, old->len);
    }
    if (n < 0 || m < n) n = m;
    i64 len = s->len + n * (new->len - old->len);
    u8 *q;
    Str *r = str_buf(len, &q);
    i64 start = 0;
    i32 rr;
    for (i64 i = 0; i < n; i++) {
        i64 j = start;
        if (old->len == 0) {
            if (i > 0 && start < s->len) j += decode(s->p + start, s->len - start, &rr);
        } else {
            j = i == 0 ? first : j + index_of(s->p + start, s->len - start, old->p, old->len);
        }
        copy_bytes(q, s->p + start, j - start);
        q += j - start;
        copy_bytes(q, new->p, new->len);
        q += new->len;
        start = j + old->len;
    }
    copy_bytes(q, s->p + start, s->len - start);
    return r;
}

Str *str_replace(Str *s, Str *a, Str *b) { return str_replace_(s, a, b, -1); }

// --- splitting ---

static inline List *split_single(Str *s) {
    u8 *mem = rt_alloc(sizeof(List) + sizeof(Str *), SCAN);
    List *l = (List *)mem;
    Str **a = (Str **)(mem + sizeof(List));
    l->len = l->cap = 1;
    l->esz = 8;
    l->kind = SCAN;
    l->data = a;
    a[0] = s;
    return l;
}

// The list of a small split: its elements point to `cnt` headers. The bytes of short texts are copied behind the
// headers into one ATOMIC block, so that a collection marks the strings and never reads them, and a kept word keeps
// its line alive, not the whole input. The pieces of a longer text stay slices of it.
#define SPLIT_COPY 1024
typedef struct {
    List *l;
    Str *strs;
    const u8 *p; // where the byte that was at p[0] of the text is now
} SmallSplit;

static inline SmallSplit small_split(const u8 *p, i64 from, i64 to, i64 cnt, i64 copy) { // copies up to so many bytes
    SmallSplit r;
    i64 bytes = to - from;
    if (__builtin_expect(bytes <= copy, 1)) {
        r.l = rt_alloc(sizeof(List) + (u64)cnt * sizeof(Str *), SCAN);
        r.strs = rt_alloc((u64)cnt * sizeof(Str) + (u64)bytes, ATOMIC);
        u8 *b = (u8 *)(r.strs + cnt);
        copy_bytes(b, p + from, bytes);
        r.p = b - from;
    } else {
        r.l = rt_alloc(sizeof(List) + (u64)cnt * (sizeof(Str *) + sizeof(Str)), SCAN);
        r.strs = (Str *)((Str **)(r.l + 1) + cnt);
        r.p = p;
    }
    r.l->len = r.l->cap = cnt;
    r.l->esz = 8;
    r.l->kind = SCAN;
    r.l->data = (Str **)(r.l + 1);
    return r;
}

static inline Str *small_piece(Str *h, const u8 *p, i64 n) {
    if (n == 0) return empty();
    if (n == 1) return one_byte(p[0]);
    h->len = n;
    h->p = p;
    return h;
}

static List *split_make_small_ranges(const u8 *p, const i64 *st, const i64 *en, i64 cnt) {
    SmallSplit r = small_split(p, st[0], en[cnt - 1], cnt, SPLIT_COPY);
    Str **a = r.l->data;
    for (i64 i = 0; i < cnt; i++) a[i] = small_piece(&r.strs[i], r.p + st[i], en[i] - st[i]);
    return r.l;
}

static List *split_make_small_pos(const u8 *p, i64 slen, const i64 *pos, i64 k) {
    SmallSplit r = small_split(p, 0, slen, k + 1, SPLIT_COPY);
    Str **a = r.l->data;
    i64 prev = 0;
    for (i64 i = 0; i < k; i++) {
        a[i] = small_piece(&r.strs[i], r.p + prev, pos[i] - prev);
        prev = pos[i] + 1;
    }
    a[k] = small_piece(&r.strs[k], r.p + prev, slen - prev);
    return r.l;
}

// Single-pass chunked list builder for large splits (> 64 tokens). The pieces of a chunk get one block of up to 8 KB
// that holds their headers and, behind them, a copy of their bytes. Such a block points nowhere outside of itself, so
// it is ATOMIC: the lines of the input, which most programs keep for their whole run, cost every collection one word
// each (the list) instead of three, and a piece that is kept keeps its chunk alive, not the whole text. A piece of
// more than half a chunk stays a slice of the text.
// Of a text of more than SB_COPY all pieces stay slices (headers in a SCAN block): copies beside a large text that lives
// on would be felt as memory, while up to there a split costs at most that much more. Measured on both sides: with an
// input of 20 MB copies save the collector 5-10% of a program's instructions, with a text of 150 MB they cost 40% memory.
#ifndef SB_COPY // (the test sets a small one)
#define SB_COPY (64 << 20)
#endif
#define SB_BLOCK 8192
#define SB_SLICES 256 // headers in a chunk of slices
#define SB_MAX (SB_BLOCK / (i64)(sizeof(Str) + 1) + 1) // headers in a chunk: every further piece adds at least one byte
typedef struct {
    Str *hs;
    i64 n;
} SplitChunk;
typedef struct {
    SplitChunk stack[64];
    SplitChunk *chunks;
    i64 nchunks, ccap, total;
    const u8 *from, *to; // the bytes of the pieces collected for the next chunk
    i64 n;
    bool copy;
    Str *cur; // without copies: the headers of the next chunk, written at once
    u32 at[SB_MAX], len[SB_MAX]; // and where they lie, from `from`
} SplitBuf;

static void sb_init(SplitBuf *sb, i64 text) {
    sb->copy = text <= SB_COPY;
    sb->chunks = sb->stack;
    sb->nchunks = 0;
    sb->ccap = 64;
    sb->total = 0;
    sb->from = sb->to = 0;
    sb->n = 0;
    sb->cur = 0;
    // Most of this frame may stay unused for the whole split, and the collector would find in it what stood there before:
    // the list that a join just read, for example, and with it all its texts.
    memset(sb->stack, 0, sizeof sb->stack);
    memset(sb->at, 0, sizeof sb->at);
    memset(sb->len, 0, sizeof sb->len);
}

static void sb_add(SplitBuf *sb, Str *hs, i64 n) {
    if (sb->nchunks == sb->ccap) {
        i64 nc = sb->ccap * 2;
        SplitChunk *c = rt_alloc((u64)nc * sizeof(SplitChunk), SCAN);
        memcpy(c, sb->chunks, (size_t)sb->nchunks * sizeof(SplitChunk));
        sb->chunks = c;
        sb->ccap = nc;
    }
    sb->chunks[sb->nchunks++] = (SplitChunk){hs, n};
    sb->total += n;
}

static __attribute__((noinline)) void sb_flush(SplitBuf *sb) {
    i64 n = sb->n, bytes = sb->to - sb->from;
    if (n == 0) return;
    sb->n = 0;
    if (!sb->copy) {
        sb_add(sb, sb->cur, n);
        return;
    }
    Str *hs = rt_alloc((u64)n * sizeof(Str) + (u64)bytes, ATOMIC);
    u8 *b = (u8 *)(hs + n);
    if (bytes > 0) memcpy(b, sb->from, (size_t)bytes);
    for (i64 i = 0; i < n; i++) hs[i].len = sb->len[i], hs[i].p = b + sb->at[i];
    sb_add(sb, hs, n);
}

static __attribute__((noinline)) void sb_push_slow(SplitBuf *sb, const u8 *p, i64 len) {
    sb_flush(sb);
    if (!sb->copy) {
        sb->cur = rt_alloc(SB_SLICES * sizeof(Str), SCAN);
        sb->cur[0] = (Str){len, p};
        sb->n = 1;
        return;
    }
    if (len > SB_BLOCK / 2) {
        Str *s = rt_alloc(sizeof(Str), SCAN);
        s->len = len, s->p = p;
        sb_add(sb, s, 1);
        return;
    }
    sb->from = p, sb->to = p + len;
    sb->at[0] = 0, sb->len[0] = (u32)len;
    sb->n = 1;
}

// The pieces come in the order of the text.
static inline void sb_push(SplitBuf *sb, const u8 *p, i64 len) {
    i64 n = sb->n;
    if (!sb->copy) {
        if (n == 0 || n == SB_SLICES) sb_push_slow(sb, p, len);
        else sb->cur[n] = (Str){len, p}, sb->n = n + 1;
        return;
    }
    if (__builtin_expect(n == 0 || p + len - sb->from + (n + 1) * (i64)sizeof(Str) > SB_BLOCK, 0)) {
        sb_push_slow(sb, p, len);
        return;
    }
    sb->at[n] = (u32)(p - sb->from), sb->len[n] = (u32)len;
    sb->to = p + len;
    sb->n = n + 1;
}

static List *sb_finish(SplitBuf *sb) {
    sb_flush(sb);
    List *l = list_new(sb->total, 8, SCAN);
    Str **dst = l->data;
    for (i64 c = 0; c < sb->nchunks; c++) {
        Str *hs = sb->chunks[c].hs;
        i64 n = sb->chunks[c].n;
        for (i64 j = 0; j < n; j++) dst[j] = &hs[j];
        dst += n;
    }
    return l;
}

static List *split_byte(Str *s, u8 sep, i64 n) {
    if (n == 0) return list_new(0, 8, SCAN);
    const u8 *p = s->p;
    i64 slen = s->len;
    if (n == 1) return split_single(s);
    i64 pos[64 + 16];
    i64 max_splits = n < 0 ? slen : (n - 1 < slen ? n - 1 : slen);
    i64 cap = max_splits < 64 ? max_splits : 64;
    i64 k = 0;
    v16 want = v_all(sep);
    for (i64 at = 0; at < slen; at += 16) {
        i64 left = slen - at;
        u64 m = v_mask(v_eq(left >= 16 ? v_load(p + at) : v_load_part(p + at, left), want)) & V_ONES;
        if (left < 16) m &= v_first(left);
        for (; m; m &= m - 1) pos[k++] = at + v_at(m);
        if (k >= cap) break;
    }
    bool more = k >= cap; // there may be places that are not in pos
    if (more) k = cap;
    if (!more || k == max_splits) {
        if (k == 0) return split_single(s);
        return split_make_small_pos(p, slen, pos, k);
    }
    // > 64 splits: continue in a single pass, with the pieces in chunks.
    SplitBuf sb;
    sb_init(&sb, slen);
    i64 prev = 0;
    for (i64 i = 0; i < k; i++) {
        sb_push(&sb, p + prev, pos[i] - prev);
        prev = pos[i] + 1;
    }
    i64 splits = k;
    while (splits < max_splits) {
        i64 m = find_byte(p + prev, slen - prev, sep);
        if (m < 0) break;
        sb_push(&sb, p + prev, m);
        prev += m + 1;
        splits++;
    }
    sb_push(&sb, p + prev, slen - prev);
    return sb_finish(&sb);
}

static LONG_JOB List *gen_split(Str *s, Str *sep, i64 n) {
    if (sep->len == 1) return split_byte(s, sep->p[0], n);
    if (n == 0) return list_new(0, 8, SCAN);
    if (n < 0) n = count_of(s->p, s->len, sep->p, sep->len) + 1;
    if (n > s->len + 1) n = s->len + 1;
    List *l = list_new(n, 8, SCAN);
    Str **a = l->data;
    StrPool pool = {0, 0};
    n--;
    i64 i = 0, at = 0;
    while (i < n) {
        i64 m = index_of(s->p + at, s->len - at, sep->p, sep->len);
        if (m < 0) break;
        a[i] = pool_slice(&pool, s->p, at, at + m, n + 1 - i);
        i++;
        at += m + sep->len;
    }
    a[i] = i == 0 ? s : pool_slice(&pool, s->p, at, s->len, 1);
    l->len = i + 1;
    return l;
}

List *str_split__(Str *s, Str *sep, i64 n) {
    if (sep->len == 0) failc("empty separator (use list(s) for the characters)");
    rt_long_job(s->len);
    return gen_split(s, sep, n < 0 ? -1 : (i64)((u64)n + 1));
}

List *str_split_(Str *s, Str *sep) {
    if (sep->len == 0) failc("empty separator (use list(s) for the characters)");
    rt_long_job(s->len);
    return gen_split(s, sep, -1);
}

// The bytes of the first `left` of 16 at p + at that belong to white space, as strings.Fields sees it; the others behind the
// text count as white space too. Beside ASCII there are the characters of is_space: they begin with C2, E1, E2 or E3, and the first or
// the last of their bytes may lie outside of the 16.
static __attribute__((noinline)) u64 wide_spaces(const u8 *p, i64 n, i64 at, v16 v) {
    u64 m = 0; // the white space beyond ASCII begins with C2, E1, E2 or E3; it can have begun up to two bytes before
    u64 b = v_mask(v_or(v_eq(v, v_all(0xC2)), v_not_and(v_ge(v_sub(v, v_all(0xE1)), v_all(3)), v_all(255)))) & V_ONES;
    for (i64 j = at < 2 ? 0 : at - 2;; j++) {
        if (j >= at) {
            if (!b) return m;
            j = at + v_at(b), b &= b - 1;
        }
        i32 r;
        if (j >= n) return m;
        i64 w = decode(p + j, n - j, &r);
        if (w > 1 && is_space(r))
            for (i64 k = j < at ? at : j; k < j + w && k < at + 16; k++) m |= v_first(1) << (V_BITS * (k - at));
    }
}

static inline u64 spaces(const u8 *p, i64 n, i64 at) {
    i64 left = n - at;
    v16 v = left >= 16 ? v_load(p + at) : v_load_part(p + at, left);
    u64 m = v_mask(v_or(v_eq(v, v_all(' ')), v_not_and(v_ge(v_sub(v, v_all('\t')), v_all('\r' + 1 - '\t')), v_all(255))));
    if (__builtin_expect(v_any(v_ge(v, v_all(0x80))), 0)) m |= wide_spaces(p, n, at, v);
    return left < 16 ? m | ~v_first(left) : m;
}

// The rest of str_split for more than 64 words: those in st and en, and what comes from byte at on.
static LONG_JOB List *split_words(Str *s, i64 *st, i64 *en, i64 ks, i64 ke, i64 at, u64 was) {
    const u8 *p = s->p;
    i64 n = s->len;
    SplitBuf sb;
    sb_init(&sb, n);
    for (;;) {
        for (i64 i = 0; i < ke; i++) sb_push(&sb, p + st[i], en[i] - st[i]);
        if (ks > ke) st[0] = st[ke]; // a word that has not ended yet
        ks -= ke, ke = 0;
        if (at >= n) break;
        u64 sp = spaces(p, n, at) & v_first(16);
        u64 before = sp << V_BITS | (was ? v_first(1) : 0);
        was = sp >> (V_BITS * 15);
        for (u64 b = ~sp & before & V_ONES; b; b &= b - 1) st[ks++] = at + v_at(b);
        for (u64 b = sp & ~before & V_ONES; b; b &= b - 1) en[ke++] = at + v_at(b);
        at += 16;
    }
    if (ks) sb_push(&sb, p + st[0], n - st[0]);
    return sb_finish(&sb);
}

// A long text gets its stack cleared before the arrays below exist: what stands in their unused part would be found by
// the collector (the list that a join just read, for example, and with it all its texts).
static LONG_JOB List *str_split_job(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    i64 st[64 + 16], en[64 + 16];
    i64 ks = 0, ke = 0; // words that have begun and that have ended
    u64 was = 1; // the byte before is no part of a word
    for (i64 at = 0; at < n; at += 16) {
        u64 sp = spaces(p, n, at) & v_first(16);
        u64 before = sp << V_BITS | (was ? v_first(1) : 0);
        was = sp >> (V_BITS * 15);
        for (u64 b = ~sp & before & V_ONES; b; b &= b - 1) st[ks++] = at + v_at(b);
        for (u64 b = sp & ~before & V_ONES; b; b &= b - 1) en[ke++] = at + v_at(b);
        if (__builtin_expect(ks > 64, 0)) return split_words(s, st, en, ks, ke, at + 16, was);
    }
    if (ke < ks) en[ke] = n;
    if (ks == 0) return list_new(0, 8, SCAN);
    if (ks == 1 && st[0] == 0 && en[0] == n) return split_single(s);
    return split_make_small_ranges(p, st, en, ks);
}

// strings.Fields
List *str_split(Str *s) {
    rt_long_job(s->len);
    return str_split_job(s);
}

// --- a split whose list does not leave its function ---
// X_at(to, ...) is X(...) with the list and the heads of its pieces in the place `to` in the frame of that function, if there are at
// most PLACE_SPLIT pieces: compiler/ir/escape.zepto calls it. Else the list lies in the heap, and to->l says that it holds nothing.
// The pieces are slices: they keep all of s alive until the place is given back. s and sep may lie in a frame, their heads in `to`
// itself, so they are read before it is written; bytes that lie in a frame could be written over while a piece is read, and move.
_Static_assert(sizeof(SplitPlace) == 28 * 8 && PLACE_SPLIT == PLACE_LIST, "ESC_WORDS of compiler/ir/escape.zepto; in_place");

// A piece that is kept is copied if it is short (text_own), else it keeps the bytes that it points to. The heap copies the pieces of up to
// SPLIT_COPY bytes, so that they do not keep a large text of which s is a part: a split with a longer piece than text_own copies goes there.
static inline bool split_keeps(const i64 *st, const i64 *en, i64 cnt) {
    if (cnt == 0 || en[cnt - 1] - st[0] <= PLACE_TEXT || en[cnt - 1] - st[0] > SPLIT_COPY) return false;
    i64 most = 0;
    for (i64 i = 0; i < cnt; i++) most = en[i] - st[i] > most ? en[i] - st[i] : most;
    return most > PLACE_TEXT;
}

// The pieces of p[0:n] that begin at st[i] and end at en[i].
static inline void split_clear(SplitPlace *to) {
#ifdef __clang__
    __builtin_memset_inline(to->a, 0, sizeof to->a + sizeof to->h); // 6 pairs of stores instead of a call
#else
    memset(to->a, 0, sizeof to->a + sizeof to->h);
#endif
}
static inline List *split_put(SplitPlace *to, const u8 *p, const i64 *st, const i64 *en, i64 cnt) {
    split_clear(to); // the collector reads all of it
    for (i64 i = 0; i < cnt; i++) {
        i64 n = en[i] - st[i];
        to->h[i].len = n, to->h[i].p = p + st[i];
        to->a[i] = __builtin_expect(n > 1, 1) ? &to->h[i] : n ? one_byte(p[st[i]]) : empty();
    }
    List *l = &to->l;
    l->len = cnt, l->cap = PLACE_SPLIT, l->data = to->a, l->esz = 8, l->kind = SCAN;
    return l;
}
// The list in the heap. The place held a list before, or nobody knows what.
static __attribute__((noinline)) List *split_far(SplitPlace *to, Str *s, Str *sep, i64 most) {
    if (in_frame(s->p)) s = text_own(s); // the pieces point to its bytes
    if (to) to->l.cap = 0;
    rt_long_job(s->len);
    List *l = sep ? gen_split(s, sep, most) : str_split_job(s);
    if (l->len == 1 && ((Str **)l->data)[0] == s && in_frame(s)) { // one piece that is all of s is s itself
        Str *h = rt_alloc(sizeof(Str), SCAN);
        h->len = s->len, h->p = s->p, ((Str **)l->data)[0] = h;
    }
    if (to) split_clear(to); // only now: sep may lie there
    return l;
}
static inline const u8 *split_bytes(Str *s) { return __builtin_expect(in_frame(s->p), 0) ? text_own(s)->p : s->p; }

static List *split_sep(SplitPlace *to, Str *s, Str *sep, i64 most) { // most: so many pieces, or -1
    i64 n = s->len, m = sep->len, k = 0;
    if (m == 0) failc("empty separator (use list(s) for the characters)");
    if (!to || most == 0) return split_far(to, s, sep, most);
    const u8 *p = split_bytes(s);
    i64 st[PLACE_SPLIT + 1], en[PLACE_SPLIT + 1];
    st[0] = 0;
    i64 last = most < 0 || most > PLACE_SPLIT ? PLACE_SPLIT : most - 1; // so many places of sep are looked for
    if (m == 1) {
        v16 want = v_all(sep->p[0]);
        for (i64 at = 0; at < n && k < last; at += 16) {
            i64 left = n - at;
            u64 b = v_mask(v_eq(left >= 16 ? v_load(p + at) : v_load_part(p + at, left), want)) & V_ONES;
            if (left < 16) b &= v_first(left);
            for (; b && k < last; b &= b - 1) en[k] = at + v_at(b), st[k + 1] = en[k] + 1, k++;
        }
    } else {
        while (k < last) {
            i64 at = index_of(p + st[k], n - st[k], sep->p, m);
            if (at < 0) break;
            en[k] = st[k] + at, st[k + 1] = en[k] + m, k++;
        }
    }
    if (k == PLACE_SPLIT) return split_far(to, s, sep, most);
    en[k] = n;
    if (split_keeps(st, en, k + 1)) return split_far(to, s, sep, most);
    return split_put(to, p, st, en, k + 1);
}
List *str_split__at(SplitPlace *to, Str *s, Str *sep) { return split_sep(to, s, sep, -1); }
List *str_split___at(SplitPlace *to, Str *s, Str *sep, i64 n) { return split_sep(to, s, sep, n < 0 ? -1 : (i64)((u64)n + 1)); }

List *str_split_at(SplitPlace *to, Str *s) { // the loop of str_split_job
    if (!to) return split_far(to, s, 0, 0);
    const u8 *p = split_bytes(s);
    i64 n = s->len, st[PLACE_SPLIT + 9], en[PLACE_SPLIT + 9], ks = 0, ke = 0;
    u64 was = 1;
    for (i64 at = 0; at < n; at += 16) {
        u64 sp = spaces(p, n, at) & v_first(16);
        u64 before = sp << V_BITS | (was ? v_first(1) : 0);
        was = sp >> (V_BITS * 15);
        for (u64 b = ~sp & before & V_ONES; b; b &= b - 1) st[ks++] = at + v_at(b);
        for (u64 b = sp & ~before & V_ONES; b; b &= b - 1) en[ke++] = at + v_at(b);
        if (ks > PLACE_SPLIT) return split_far(to, s, 0, 0);
    }
    if (ke < ks) en[ke] = n;
    if (split_keeps(st, en, ks)) return split_far(to, s, 0, 0);
    return split_put(to, p, st, en, ks);
}

void split_drop(SplitPlace *to) { // where nobody reads the list and its pieces any more, also if there was none: cap is 0 then
    List *l = &to->l;
    if (!l->cap) return;
    if (!in_place(l)) rt_free(l->data, l->cap * 8); // it has grown
    l->cap = 0, l->data = 0;
    split_clear(to);
}

// A line ends with \n, \r\n or \r.
// The bytes before the first \n or \r, or all n.
static __attribute__((noinline)) i64 line_len(const u8 *s, i64 n) {
    v16 lf = v_all('\n'), cr = v_all('\r');
    i64 i = 0;
    for (; i + 16 <= n; i += 16) {
        v16 v = v_load(s + i);
        u64 m = v_mask(v_or(v_eq(v, lf), v_eq(v, cr)));
        if (m) return i + v_at(m);
    }
    if (i == n) return n;
    v16 v = v_load_part(s + i, n - i);
    u64 m = v_mask(v_or(v_eq(v, lf), v_eq(v, cr))) & v_first(n - i);
    return m ? i + v_at(m) : n;
}

// The next lines of s from byte `from` on, until there are `most` of them or they have more than `bytes` bytes; the lines
// get their places in st and en, which have room for 17 more. Returns where the line after them begins, or n if there is
// none.
static inline __attribute__((always_inline)) i64 lines_from(const u8 *p, i64 n, i64 from, i64 *st, i64 *en, i64 *count, i64 most, i64 bytes) {
    v16 lf = v_all('\n'), cr = v_all('\r');
    i64 k = 0, i = from;
    st[0] = from;
    for (;;) {
        u64 m = 0;
        for (; i + 16 <= n; i += 16) {
            v16 v = v_load(p + i);
            m = v_mask(v_or(v_eq(v, lf), v_eq(v, cr))) & V_ONES;
            if (m) break;
        }
        if (i >= n) break;
        if (i + 16 > n) {
            v16 v = v_load_part(p + i, n - i);
            m = v_mask(v_or(v_eq(v, lf), v_eq(v, cr))) & v_first(n - i) & V_ONES;
        }
        for (; m; m &= m - 1) {
            i64 e = i + v_at(m);
            if (e < st[k]) continue; // the second byte of \r\n
            en[k++] = e;
            st[k] = p[e] == '\r' && e + 1 < n && p[e + 1] == '\n' ? e + 2 : e + 1;
        }
        i += 16;
        if (i >= n) break;
        if (__builtin_expect(k >= most || i - from >= bytes, 0) && k > 0) {
            if (k > most) k = most;
            *count = k;
            return st[k];
        }
    }
    if (st[k] < n) en[k++] = n;
    *count = k;
    return n;
}

static LONG_JOB List *str_splitlines_job(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    if (n == 0) return list_new(0, 8, SCAN);
    i64 st[64 + 17], en[64 + 17], k;
    i64 at = lines_from(p, n, 0, st, en, &k, 64, n);
    if (at < n) {
        SplitBuf sb;
        sb_init(&sb, n);
        for (;;) {
            for (i64 t = 0; t < k; t++) sb_push(&sb, p + st[t], en[t] - st[t]);
            if (at >= n) return sb_finish(&sb);
            at = lines_from(p, n, at, st, en, &k, 64, n);
        }
    }
    if (k == 1 && st[0] == 0 && en[0] == n) return split_single(s);
    return split_make_small_ranges(p, st, en, k);
}

List *str_splitlines(Str *s) {
    rt_long_job(s->len);
    return str_splitlines_job(s);
}

// The line of s that starts at byte *at, and *at moves to the next one; 0 at the end. `for line in read_lines()` takes
// its lines from here one by one, so they need not all exist at once.
i64 rt_line_end(Str *s, i64 a, i64 *next) {
    i64 n = s->len, e = a + line_len(s->p + a, n - a);
    *next = e + 1 < n && s->p[e] == '\r' && s->p[e + 1] == '\n' ? e + 2 : e + 1;
    return e;
}
Str *str_next_line(Str *s, i64 *at) {
    i64 a = *at;
    return a < s->len ? slice(s, a, rt_line_end(s, a, at)) : 0;
}

// Loops over a split: `for x in s.split()` and its like take a part of the pieces at a time, as a small list, so a long
// text needs no list of all. *at is where the next part begins, 0 at first, and -1 when nothing is left; a part without a
// piece is 0. A part has at most PART pieces and ends when it has PART_BYTES. Before the first part of a long text the stack is cleared as for a
// long job: the loop runs for long, and the collector would find in it what the program had before.
#define PART 64
#define PART_BYTES 4096

// A part with a long piece, which stays a slice. The short ones beside it are copied: they must not keep the whole text.
static __attribute__((noinline)) List *part_long(Str *s, const i64 *st, const i64 *en, i64 cnt) {
    i64 bytes = 0;
    for (i64 i = 0; i < cnt; i++)
        if (en[i] - st[i] <= SB_BLOCK / 2) bytes += en[i] - st[i];
    SmallSplit r = small_split(s->p, 0, 0, cnt, 0);
    r.strs = rt_alloc((u64)cnt * sizeof(Str) + (u64)bytes, ATOMIC);
    Str **a = r.l->data;
    u8 *b = (u8 *)(r.strs + cnt);
    for (i64 i = 0; i < cnt; i++) {
        i64 n = en[i] - st[i];
        if (n > SB_BLOCK / 2) {
            a[i] = view_alloc(s->p + st[i], n);
            continue;
        }
        copy_bytes(b, s->p + st[i], n);
        a[i] = small_piece(&r.strs[i], b, n);
        b += n;
    }
    return r.l;
}
static List *part_of(Str *s, const i64 *st, const i64 *en, i64 cnt) {
    if (cnt == 1 && st[0] == 0 && en[0] == s->len) return split_single(s);
    if (en[cnt - 1] - st[0] > SB_BLOCK && s->len <= SB_COPY) return part_long(s, st, en, cnt);
    SmallSplit r = small_split(s->p, st[0], en[cnt - 1], cnt, s->len <= SB_COPY ? SB_BLOCK : 0);
    Str **a = r.l->data;
    for (i64 i = 0; i < cnt; i++) a[i] = small_piece(&r.strs[i], r.p + st[i], en[i] - st[i]);
    return r.l;
}

static LONG_JOB List *split_part(Str *s, i64 *at) {
    const u8 *p = s->p;
    i64 n = s->len, from = *at;
    i64 st[PART + 16], en[PART + 16];
    i64 ks = 0, ke = 0; // words that have begun and that have ended
    u64 was = 1;        // a part ends at white space
    for (i64 i = from; i < n; i += 16) {
        u64 sp = spaces(p, n, i) & v_first(16);
        u64 before = sp << V_BITS | (was ? v_first(1) : 0);
        was = sp >> (V_BITS * 15);
        for (u64 b = ~sp & before & V_ONES; b; b &= b - 1) st[ks++] = i + v_at(b);
        for (u64 b = sp & ~before & V_ONES; b; b &= b - 1) en[ke++] = i + v_at(b);
        if (__builtin_expect(ke > 0 && (ke >= PART || i - from >= PART_BYTES), 0)) {
            if (ke > PART) ke = PART;
            *at = en[ke - 1];
            return part_of(s, st, en, ke);
        }
    }
    *at = -1;
    if (ks == 0) return 0;
    if (ke < ks) en[ke] = n;
    return part_of(s, st, en, ks);
}

static LONG_JOB List *split_part_at(Str *s, Str *sep, i64 *at) {
    const u8 *p = s->p;
    i64 n = s->len, from = *at, k = 0;
    i64 st[PART + 16 + 1], en[PART + 16 + 1];
    st[0] = from;
    if (sep->len == 1) {
        v16 want = v_all(sep->p[0]);
        for (i64 i = from; i < n; i += 16) {
            i64 left = n - i;
            u64 m = v_mask(v_eq(left >= 16 ? v_load(p + i) : v_load_part(p + i, left), want)) & V_ONES;
            if (left < 16) m &= v_first(left);
            for (; m; m &= m - 1) en[k] = i + v_at(m), st[k + 1] = en[k] + 1, k++;
            if (k > 0 && (k >= PART || i - from >= PART_BYTES)) goto full;
        }
    } else {
        for (i64 i = from, d; (d = index_of(p + i, n - i, sep->p, sep->len)) >= 0;) {
            en[k] = i + d, i += d + sep->len, st[k + 1] = i, k++;
            if (k >= PART || i - from >= PART_BYTES) goto full;
        }
    }
    en[k] = n, *at = -1;
    return part_of(s, st, en, k + 1);
full:
    if (k > PART) k = PART;
    *at = st[k];
    return part_of(s, st, en, k);
}

static LONG_JOB List *splitlines_part(Str *s, i64 *at) {
    i64 n = s->len;
    if (n == 0) return 0;
    i64 st[PART + 17], en[PART + 17], k;
    i64 next = lines_from(s->p, n, *at, st, en, &k, PART, PART_BYTES);
    *at = next < n ? next : -1;
    return part_of(s, st, en, k);
}

// A short text gives the list of all its pieces at once.
#ifndef PART_ALL // (the test sets a small one)
#define PART_ALL SPLIT_COPY
#endif
static inline List *all_parts(List *l, i64 *at) {
    *at = -1;
    return l->len ? l : 0;
}
List *str_split_part(Str *s, i64 *at) {
    if (s->len <= PART_ALL) return all_parts(str_split_job(s), at);
    if (*at == 0) rt_long_job(s->len);
    return split_part(s, at);
}
List *str_split_part_(Str *s, Str *sep, i64 *at) {
    if (sep->len == 0) failc("empty separator (use list(s) for the characters)");
    if (s->len <= PART_ALL) return all_parts(gen_split(s, sep, -1), at);
    if (*at == 0) rt_long_job(s->len);
    return split_part_at(s, sep, at);
}
List *str_splitlines_part(Str *s, i64 *at) {
    if (s->len <= PART_ALL) return all_parts(str_splitlines_job(s), at);
    if (*at == 0) rt_long_job(s->len);
    return splitlines_part(s, at);
}

// --- stripping ---

static __attribute__((noinline)) i64 left_space_slow(const u8 *p, i64 n) {
    i64 i = 0;
    while (i < n) {
        u8 b = p[i];
        if (b < 0x80) {
            if (!space_cls[b]) break;
            i++;
        } else {
            i32 r;
            i64 w = decode(p + i, n - i, &r);
            if (!is_space(r)) break;
            i += w;
        }
    }
    return i;
}

static __attribute__((noinline)) i64 right_space_slow(const u8 *p, i64 lo, i64 n) {
    while (n > lo) {
        u8 b = p[n - 1];
        if (b < 0x80) {
            if (!space_cls[b]) break;
            n--;
        } else {
            i32 r;
            i64 w = decode_last(p + lo, n - lo, &r);
            if (!is_space(r)) break;
            n -= w;
        }
    }
    return n;
}

// Most texts have nothing to trim, which their first and last byte show.
static inline bool no_space(u8 b) { return (u8)(b - 0x21) < 0x5F; } // ASCII, and no white space

static inline i64 left_space_p(const u8 *p, i64 n) { // the start after trimming white space from p[0:n]
    return n > 0 && no_space(p[0]) ? 0 : left_space_slow(p, n);
}

static inline i64 right_space_p(const u8 *p, i64 lo, i64 n) { // the end after trimming white space from p[lo:n]
    return n > lo && no_space(p[n - 1]) ? n : right_space_slow(p, lo, n);
}

static __attribute__((noinline)) Str *strip_slow(Str *s) {
    i64 a = left_space_p(s->p, s->len);
    return slice(s, a, right_space_p(s->p, a, s->len));
}
Str *str_strip(Str *s) {
    i64 n = s->len;
    if (n == 0 || (no_space(s->p[0]) && no_space(s->p[n - 1]))) return s;
    return strip_slow(s);
}
Str *str_lstrip(Str *s) { return slice(s, left_space_p(s->p, s->len), s->len); }
Str *str_rstrip(Str *s) { return slice(s, 0, right_space_p(s->p, 0, s->len)); }

// strings.ContainsRune(cutset, r) for a decoded r
static int in_cutset(Str *c, i32 r) {
    if (r == RUNE_ERROR) {
        i32 x;
        for (i64 i = 0; i < c->len;) {
            i += decode(c->p + i, c->len - i, &x);
            if (x == RUNE_ERROR) return 1;
        }
        return 0;
    }
    u8 b[4];
    i64 w = encode(r, b);
    return index_of(c->p, c->len, b, w) >= 0;
}

static i64 left_cut(Str *s, Str *c) {
    i64 i = 0;
    i32 r;
    while (i < s->len) {
        i64 w = decode(s->p + i, s->len - i, &r);
        if (!in_cutset(c, r)) break;
        i += w;
    }
    return i;
}

static i64 right_cut(Str *s, i64 lo, Str *c) {
    i64 n = s->len;
    i32 r;
    while (n > lo) {
        i64 w = decode_last(s->p + lo, n - lo, &r);
        if (!in_cutset(c, r)) break;
        n -= w;
    }
    return n;
}

Str *str_strip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    i64 b = right_cut(s, 0, c);
    Str *t = slice(s, 0, b);
    return slice(t, left_cut(t, c), b);
}

Str *str_lstrip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    return slice(s, left_cut(s, c), s->len);
}

Str *str_rstrip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    return slice(s, 0, right_cut(s, 0, c));
}

// --- classes ---

// bytes_ is the reverse of str_bytes: a str of exactly these bytes, which need not be UTF-8.
Str *bytes_(List *xs) {
    u8 *b;
    i64 n = xs->len, i = 0;
    Str *s = str_buf(n, &b);
    const u64 *a = xs->data;
    for (; n - i >= 16; i += 16) {
        u64 all = 0;
        for (int k = 0; k < 16; k++) all |= a[i + k];
        if (all > 255) break;
        v_store(b + i, v_narrow(a + i));
    }
    for (; i < n; i++) {
        if (a[i] > 255) failf("bytes: %d is not a byte (0..255)", (i64)a[i]);
        b[i] = (u8)a[i];
    }
    return s;
}

List *str_bytes(Str *s) {
    i64 n = s->len, i = 0;
    List *l = list_new(n, 8, ATOMIC);
    u64 *a = l->data;
    const u8 *p = s->p;
    for (; n - i >= 16; i += 16) v_widen(a + i, v_load(p + i));
    for (; i < n; i++) a[i] = p[i];
    return l;
}

static int is_lower(u8 c) { return c >= 'a' && c <= 'z'; }
static int is_upper(u8 c) { return c >= 'A' && c <= 'Z'; }
static int is_dig(u8 c) { return c >= '0' && c <= '9'; }

#define ALL_BYTES(s, cond)                                                                                    \
    do {                                                                                                      \
        for (i64 i_ = 0; i_ < (s)->len; i_++) {                                                               \
            u8 c = (s)->p[i_];                                                                                \
            if (!(cond)) return 0;                                                                            \
        }                                                                                                     \
        return (s)->len != 0;                                                                                 \
    } while (0)

i64 str_isdigit(Str *s) { ALL_BYTES(s, is_dig(c)); }
i64 str_isalpha(Str *s) { ALL_BYTES(s, is_lower(c) || is_upper(c)); }
i64 str_isalnum(Str *s) { ALL_BYTES(s, is_lower(c) || is_upper(c) || is_dig(c)); }
i64 str_isspace(Str *s) { ALL_BYTES(s, c == ' ' || (c >= 9 && c <= 13)); }

// Bytes below 128 are always whole characters, so looking at bytes is looking at characters.
static int has_byte(Str *s, int (*f)(u8)) {
    for (i64 i = 0; i < s->len; i++)
        if (f(s->p[i])) return 1;
    return 0;
}

i64 str_isupper(Str *s) { return has_byte(s, is_upper) && !has_byte(s, is_lower); }
i64 str_islower(Str *s) { return has_byte(s, is_lower) && !has_byte(s, is_upper); }

// --- padding ---

static Str *pad3(i64 left, Str *fill, Str *s, i64 right) {
    if (fill->len == 1 && (u64)left < ((u64)1 << 40) && (u64)right < ((u64)1 << 40)) {
        if (left == 0 && right == 0) return s;
        u8 fc = fill->p[0];
        u8 *q;
        Str *r = str_buf(left + s->len + right, &q);
        if (left <= 8) {
            for (i64 i = 0; i < left; i++) q[i] = fc;
        } else {
            memset(q, fc, (size_t)left);
        }
        q += left;
        copy_bytes(q, s->p, s->len);
        q += s->len;
        if (right <= 8) {
            for (i64 i = 0; i < right; i++) q[i] = fc;
        } else {
            memset(q, fc, (size_t)right);
        }
        return r;
    }
    i64 a = repeat_len(fill->len, left), b = repeat_len(fill->len, right);
    if (a == 0 && b == 0) return s;
    u8 *q;
    Str *r = str_buf(a + s->len + b, &q);
    q = put_repeat(q, fill, left);
    copy_bytes(q, s->p, s->len);
    put_repeat(q + s->len, fill, right);
    return r;
}

Str *rt_pad(Str *s, Str *fill, i64 align, i64 width) {
    i64 n = (i64)((u64)width - (u64)rt_runecount(s));
    if (n <= 0) return s;
    if (align == '<') return pad3(0, fill, s, n);
    if (align == '^') return pad3(n / 2, fill, s, n - n / 2);
    return pad3(n, fill, s, 0);
}

static inline Str *space(void) { return one_byte(' '); }

Str *str_ljust(Str *s, i64 n) { return rt_pad(s, space(), '<', n); }
Str *str_rjust(Str *s, i64 n) { return rt_pad(s, space(), '>', n); }
Str *str_center(Str *s, i64 n) { return str_center_(s, n, space()); }
Str *str_ljust_(Str *s, i64 n, Str *f) { return rt_pad(s, f, '<', n); }
Str *str_rjust_(Str *s, i64 n, Str *f) { return rt_pad(s, f, '>', n); }

// center puts the extra space on the left when the width is odd, as Python does.
Str *str_center_(Str *s, i64 w, Str *f) {
    i64 n = (i64)((u64)w - (u64)rt_runecount(s));
    if (n <= 0) return s;
    i64 left = n / 2 + (n & w & 1);
    return pad3(left, f, s, n - left);
}

Str *str_zfill(Str *s, i64 n) {
    Str *zero = one_byte('0');
    if (s->len && (s->p[0] == '-' || s->p[0] == '+'))
        return rt_cat(slice(s, 0, 1), rt_pad(slice(s, 1, s->len), zero, '>', (i64)((u64)n - 1)));
    return rt_pad(s, zero, '>', n);
}

// --- characters and numbers ---

i64 ord(Str *s) {
    if (s->len == 1) return s->p[0];
    i32 r = 0;
    i64 n = s->len ? decode(s->p, s->len, &r) : 0;
    if (n == 0 || n != s->len) failf("ord needs exactly one character, got %s", quote(s));
    return r;
}

Str *chr(i64 n) {
    if (__builtin_expect((u64)n < 0x80, 1)) return one_byte((u8)n);
    if (n < 0 || n > 0x10FFFF) failf("chr: %d is not a code point", n);
    u8 b[4];
    i64 w = encode((i32)n, b);
    return str_new(b, w);
}

static Str *base_text(i64 n, u64 base, const char *prefix) {
    u64 u = n < 0 ? 0 - (u64)n : (u64)n;
    u8 b[72];
    i64 i = sizeof b;
    do {
        b[--i] = (u8)hexdig[u % base];
        u /= base;
    } while (u);
    b[--i] = (u8)prefix[1];
    b[--i] = (u8)prefix[0];
    if (n < 0) b[--i] = '-';
    return str_new(b + i, sizeof b - i);
}

Str *hex(i64 n) { return base_text(n, 16, "0x"); }
Str *bin(i64 n) { return base_text(n, 2, "0b"); }
Str *oct(i64 n) { return base_text(n, 8, "0o"); }

static const u8 hex_val[256] = {
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
      0,  1,  2,  3,  4,  5,  6,  7,  8,  9,255,255,255,255,255,255,
    255, 10, 11, 12, 13, 14, 15,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255, 10, 11, 12, 13, 14, 15,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
};

static const u64 cutoff_tab[37] = {
    0, 0,
    (u64)-1 / 2 + 1,  (u64)-1 / 3 + 1,  (u64)-1 / 4 + 1,  (u64)-1 / 5 + 1,
    (u64)-1 / 6 + 1,  (u64)-1 / 7 + 1,  (u64)-1 / 8 + 1,  (u64)-1 / 9 + 1,
    (u64)-1 / 10 + 1, (u64)-1 / 11 + 1, (u64)-1 / 12 + 1, (u64)-1 / 13 + 1,
    (u64)-1 / 14 + 1, (u64)-1 / 15 + 1, (u64)-1 / 16 + 1, (u64)-1 / 17 + 1,
    (u64)-1 / 18 + 1, (u64)-1 / 19 + 1, (u64)-1 / 20 + 1, (u64)-1 / 21 + 1,
    (u64)-1 / 22 + 1, (u64)-1 / 23 + 1, (u64)-1 / 24 + 1, (u64)-1 / 25 + 1,
    (u64)-1 / 26 + 1, (u64)-1 / 27 + 1, (u64)-1 / 28 + 1, (u64)-1 / 29 + 1,
    (u64)-1 / 30 + 1, (u64)-1 / 31 + 1, (u64)-1 / 32 + 1, (u64)-1 / 33 + 1,
    (u64)-1 / 34 + 1, (u64)-1 / 35 + 1, (u64)-1 / 36 + 1,
};

// Eight digits, the first in the lowest byte: whether they are digits, and their number.
static inline bool eight_digits(u64 v) {
    return (((v + 0x4646464646464646ull) | (v - 0x3030303030303030ull)) & 0x8080808080808080ull) == 0;
}
static inline u64 of_digits(u64 v) {
    v = (v & 0x0f0f0f0f0f0f0f0full) * (10 << 8 | 1) >> 8;
    v = (v & 0x00ff00ff00ff00ffull) * (100ull << 16 | 1) >> 16;
    return (v & 0x0000ffff0000ffffull) * (10000ull << 32 | 1) >> 32;
}

static inline int fast_dec(const u8 *p, i64 n, i64 *out) {
    if (n <= 0) return 0;
    bool neg = false;
    if (p[0] < '0') {
        if (p[0] != '-' && p[0] != '+') return 0;
        neg = p[0] == '-';
        p++, n--;
        if (n == 0) return 0;
    }
    u64 v = 0, w;
    if (n < 4) {
        u32 a = (u8)(p[0] - '0'), b = (u8)(p[n >> 1] - '0'), c = (u8)(p[n - 1] - '0');
        if (a > 9 || b > 9 || c > 9) return 0;
        v = n == 1 ? a : n == 2 ? a * 10 + c : a * 100 + b * 10 + c;
    } else if (n < 8) {
        u32 a, b;
        __builtin_memcpy(&a, p, 4);
        __builtin_memcpy(&b, p + n - 4, 4);
        w = (u64)a << (8 * (8 - n)) | (u64)b << 32 | 0x3030303030303030ull >> (8 * n); // zeros before them
        if (!eight_digits(w)) return 0;
        v = of_digits(w);
    } else {
        if (n > 18) return 0;
        for (; n >= 8; p += 8, n -= 8) {
            __builtin_memcpy(&w, p, 8);
            if (!eight_digits(w)) return 0;
            v = v * 100000000 + of_digits(w);
        }
        for (; n; p++, n--) {
            u8 d = (u8)(*p - '0');
            if (d > 9) return 0;
            v = v * 10 + d;
        }
    }
    *out = neg ? (i64)(0 - v) : (i64)v;
    return 1;
}

static inline int fast_hex(const u8 *p, i64 n, i64 *out) {
    if (n == 0) return 0;
    i64 i = 0;
    if (n >= 3 && p[0] == '0' && (p[1] | 0x20) == 'x') i = 2;
    if (n - i > 15) return 0;
    u64 v = 0;
    for (; i < n; i++) {
        u8 d = hex_val[p[i]];
        if (d >= 16) return 0;
        v = (v << 4) | d;
    }
    *out = (i64)v;
    return 1;
}

// strconv.ParseInt(s, base, 64) for 2 <= base <= 36: 1 and *out, or 0 on any error.
static int parse_int64(const u8 *p, i64 n, i64 base, i64 *out) {
    if (n == 0) return 0;
    int neg = 0;
    if (p[0] == '+' || p[0] == '-') {
        neg = p[0] == '-';
        p++;
        n--;
    }
    if (n == 0) return 0;
    u64 cutoff = cutoff_tab[base], v = 0;
    if (base == 10) {
        for (i64 i = 0; i < n; i++) {
            u8 d = (u8)(p[i] - '0');
            if (d > 9 || v >= cutoff) return 0;
            v *= 10;
            if (v + d < v) return 0;
            v += d;
        }
    } else if (base == 16) {
        for (i64 i = 0; i < n; i++) {
            u8 d = hex_val[p[i]];
            if (d >= 16 || v >= cutoff) return 0;
            v <<= 4;
            if (v + d < v) return 0;
            v += d;
        }
    } else {
        for (i64 i = 0; i < n; i++) {
            u8 c = p[i], l = c | 0x20;
            u64 d;
            if (c >= '0' && c <= '9') d = c - '0';
            else if (l >= 'a' && l <= 'z') d = l - 'a' + 10;
            else return 0;
            if (d >= (u64)base || v >= cutoff) return 0;
            v *= (u64)base;
            if (v + d < v) return 0;
            v += d;
        }
    }
    if (!neg && v >= (u64)1 << 63) return 0;
    if (neg && v > (u64)1 << 63) return 0;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return 1;
}

// The int in an already-trimmed byte range (p, n); 0x, 0b or 0o may stand before it if base is 16, 2 or 8.
static int parse_int_raw(const u8 *p, i64 n, i64 base, i64 *out) {
    if (base < 2 || base > 36) failc("the base must be from 2 to 36");
    char letter = base == 16 ? 'x' : base == 2 ? 'b' : base == 8 ? 'o' : 0;
    if (letter && n >= 2 && p[0] == '0' && (p[1] | 0x20) == letter) p += 2, n -= 2;
    return parse_int64(p, n, base, out);
}

// whether new(Big).SetString(t, base) would succeed
static int big_syntax(const u8 *p, i64 len, i64 base) {
    i64 i = 0;
    if (len && (p[0] == '+' || p[0] == '-')) i = 1;
    if (i == len) return 0;
    for (; i < len; i++) {
        u8 c = p[i], l = c | 0x20;
        i64 d = c >= '0' && c <= '9' ? c - '0' : l >= 'a' && l <= 'z' ? l - 'a' + 10 : 99;
        if (d >= base) return 0;
    }
    return 1;
}

static bool has_underscore(const u8 *p, i64 len) {
    for (i64 i = 0; i < len; i++)
        if (p[i] == '_') return true;
    return false;
}

static int parse_int_slow(Str *s, i64 base, i64 *out, const u8 **plain_p, i64 *plain_n, i64 *trim_a, i64 *trim_b) {
    i64 a = left_space_p(s->p, s->len);
    i64 b = right_space_p(s->p, a, s->len);
    *trim_a = a;
    *trim_b = b;
    const u8 *p = s->p + a;
    i64 n = b - a;
    bool special = false;
    for (i64 i = 0; i < n; i++)
        if (p[i] == '_' || p[i] >= 0x80) {
            special = true;
            break;
        }
    if (!special) {
        *plain_p = p;
        *plain_n = n;
        return parse_int_raw(p, n, base, out);
    }
    Str *plain = uni_plain_digits(slice(s, a, b));
    i64 pa = left_space_p(plain->p, plain->len);
    i64 pb = right_space_p(plain->p, pa, plain->len);
    *plain_p = plain->p;
    *plain_n = plain->len;
    return parse_int_raw(plain->p + pa, pb - pa, base, out);
}

static __attribute__((noinline)) i64 intBase_slow(Str *s, i64 base) {
    i64 n, plain_n, a, b;
    const u8 *plain_p;
    if (!parse_int_slow(s, base, &n, &plain_p, &plain_n, &a, &b)) {
        if (big_syntax(plain_p, plain_n, base) && !has_underscore(plain_p, plain_n))
            failf("%s does not fit in an int (use big)", slice(s, a, b));
        failf("invalid number for int: %s", quote(s));
    }
    return n;
}

i64 intBase(Str *s, i64 base) {
    i64 n;
    if (base == 10 && fast_dec(s->p, s->len, &n)) return n;
    if (base == 16 && fast_hex(s->p, s->len, &n)) return n;
    return intBase_slow(s, base);
}

// strconv.Atoi(s) succeeds only where intBase(s, 10) gives the same number.
i64 strToInt(Str *s) {
    i64 n;
    if (__builtin_expect(fast_dec(s->p, s->len, &n), 1)) return n;
    return intBase_slow(s, 10);
}
i64 strToIntBase(Str *s) { return strToInt(s); }

void *parse_int(Str *s) {
    i64 n;
    if (__builtin_expect(fast_dec(s->p, s->len, &n), 1)) return rt_box((u64)n);
    i64 plain_n, a, b;
    const u8 *plain_p;
    return parse_int_slow(s, 10, &n, &plain_p, &plain_n, &a, &b) ? rt_box((u64)n) : 0;
}

static int parse_float_(Str *s0, f64 *out) {
    Str *s = str_strip(s0);
    i64 e = rt_parse_float(s->p, s->len, out);
    if (e == 2) return 0; // 1 is out of range: *out is then infinite
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c == '_' || c == 'x' || c == 'X' || c == 'p' || c == 'P') return 0;
    }
    return 1;
}

f64 strToFloat(Str *s) {
    f64 f;
    if (__builtin_expect(rt_short_float(s->p, s->len, &f), 1)) return f;
    if (!parse_float_(uni_plain_digits(str_strip(s)), &f)) failf("invalid number for float: %s", quote(s));
    return f;
}

void *parse_float(Str *s) {
    f64 f;
    if (!rt_short_float(s->p, s->len, &f) && !parse_float_(uni_plain_digits(str_strip(s)), &f)) return 0;
    u64 u;
    memcpy(&u, &f, 8);
    return rt_box(u);
}
