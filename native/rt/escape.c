// Texts and big integers that do not leave the function that makes them: X_at(to, ...) is X(...) with its result in the
// place `to` in the frame of that function if it fits, else in the heap as ever. to can be 0: the heap. What an X_at returns never
// lies in or points into a frame, but for `to` itself, and the arguments may lie in `to`: they are read before it is written.
// (compiler/ir/escape.zepto decides who gets a place.)
#include "rt.h"
#include "strings.h"
#include "escape.h"

Str *showInt(i64 v);
Str *strCatN(Str **parts, i64 n);
Str *strConcatN(Str **parts, i64 n);

#if defined(__aarch64__)
#include <arm_neon.h>
typedef uint8x16_t V16;
#define LOAD16(p) vld1q_u8(p)
#define STORE16(p, v) vst1q_u8(p, v)
#define DUP16(c) vdupq_n_u8(c)
#else
#include <emmintrin.h>
typedef __m128i V16;
#define LOAD16(p) _mm_loadu_si128((const __m128i *)(p))
#define STORE16(p, v) _mm_storeu_si128((__m128i *)(p), v)
#define DUP16(c) _mm_set1_epi8((char)(c))
#endif

#ifdef ZEPTO_RT_VISIBLE // tests without core.c: host_init of test_map/host.h sets them. With 0 all above sp is a frame, and nothing in_stack
__attribute__((weak)) u8 *rt_stack_lo, *rt_stack_hi;
#endif

// n <= 48 bytes; all are read before one is written
static inline void move_bytes(u8 *d, const u8 *s, i64 n) {
    if (n >= 16) {
        V16 a = LOAD16(s), c = LOAD16(s + n - 16);
        if (n > 32) {
            V16 b = LOAD16(s + 16);
            STORE16(d + 16, b);
        }
        STORE16(d, a);
        STORE16(d + n - 16, c);
    } else if (n >= 8) {
        u64 a, b;
        __builtin_memcpy(&a, s, 8), __builtin_memcpy(&b, s + n - 8, 8);
        __builtin_memcpy(d, &a, 8), __builtin_memcpy(d + n - 8, &b, 8);
    } else if (n >= 4) {
        u32 a, b;
        __builtin_memcpy(&a, s, 4), __builtin_memcpy(&b, s + n - 4, 4);
        __builtin_memcpy(d, &a, 4), __builtin_memcpy(d + n - 4, &b, 4);
    } else if (n > 0) {
        u8 a = s[0], b = s[n >> 1], c = s[n - 1];
        d[0] = a, d[n >> 1] = b, d[n - 1] = c;
    }
}

static inline void fill(u8 *q, u8 c) { // all PLACE_TEXT bytes
    V16 v = DUP16(c);
    STORE16(q, v), STORE16(q + 16, v), STORE16(q + 32, v);
}

static inline Str *head(TextPlace *to, const u8 *p, i64 n) {
    to->s.len = n, to->s.p = p;
    return &to->s;
}

// A text that may lie in a frame, for who keeps it.
__attribute__((noinline)) static Str *to_heap(Str *s) {
    if (s->len <= PLACE_TEXT) return str_new(s->p, s->len); // a block without pointers, also if the bytes lie in the heap: a head would keep all of its source
    Str *r = rt_alloc(sizeof(Str), SCAN); // only its head is in the frame
    r->len = s->len, r->p = s->p;
    return r;
}
Str *text_own(Str *s) { return in_frame(s) ? to_heap(s) : s; }

static inline Str *text_put(TextPlace *to, const u8 *p, i64 n) { // bytes that may lie in a frame if n <= PLACE_TEXT
    if (n > PLACE_TEXT) return head(to, p, n);
    move_bytes(to->bytes, p, n);
    return head(to, to->bytes, n);
}
static __attribute__((noinline)) Str *text_copy(TextPlace *to, Str *s) { return text_put(to, s->p, s->len); }
static inline Str *text_move(TextPlace *to, Str *s) { // s itself as a result
    if (!in_frame(s) || (void *)s == (void *)to) return s;
    if (!to) return to_heap(s);
    return in_frame(s->p) ? text_copy(to, s) : head(to, s->p, s->len);
}
Str *text_ret(Str *s, u8 *frame, u64 size, TextPlace *to) { return (u64)s - (u64)frame < size ? text_move(to, s) : s; }

static inline bool inside(TextPlace *to, const u8 *p) { return (u64)p - (u64)to - offsetof(TextPlace, bytes) < PLACE_TEXT; }

static __attribute__((noinline)) Str *cat_heap(TextPlace *to, Str *a, Str *b) {
    if (a->len == 0 || b->len == 0) return text_move(to, a->len ? a : b);
    return strCat(a, b);
}
Str *strConcatN_at(TextPlace *to, Str **parts, i64 n);
Str *strCat_at(TextPlace *to, Str *a, Str *b) {
    i64 al = a->len, n = al + b->len;
    // If one of them is empty the result is the other one itself: who keeps it needs no new block for it.
    if (!to || n > PLACE_TEXT || __builtin_expect((al == 0) | (n == al), 0)) return cat_heap(to, a, b);
    u8 *q = to->bytes;
    const u8 *p = a->p;
    if (p != q && inside(to, p)) { // a number lies at the end of its place
        Str *two[2] = {a, b};
        return strConcatN_at(to, two, 2);
    }
    move_bytes(q + al, b->p, n - al); // first: b may lie here
    if (p != q) move_bytes(q, p, al);
    return head(to, q, n);
}
Str *rt_cat_at(TextPlace *to, Str *a, Str *b) { return strCat_at(to, a, b); }

static __attribute__((noinline)) Str *cats_heap(TextPlace *to, Str **parts, i64 n, i64 len, bool grow) {
    for (i64 i = 0; i < n; i++)
        if (parts[i]->len == len) return text_move(to, parts[i]); // the others are empty
    return grow ? strCatN(parts, n) : strConcatN(parts, n);
}
static inline Str *cats(TextPlace *to, Str **parts, i64 n, bool grow) {
    i64 len = 0, some = 0;
    bool here = false; // one that is not the first lies in the place
    for (i64 i = 0; i < n; i++) {
        i64 k = parts[i]->len;
        len += k, some += k != 0, here |= inside(to, parts[i]->p) && (i > 0 || parts[i]->p != to->bytes);
    }
    if (!to || len > PLACE_TEXT || some < 2) return cats_heap(to, parts, n, len, grow);
    u8 tmp[PLACE_TEXT], *b = here ? tmp : to->bytes, *q = b;
    i64 k = parts[0]->len;
    if (parts[0]->p != q) move_bytes(q, parts[0]->p, k);
    q += k;
    for (i64 i = 1; i < n; i++) {
        k = parts[i]->len;
        move_bytes(q, parts[i]->p, k);
        q += k;
    }
    if (here) {
        V16 x = LOAD16(tmp), y = LOAD16(tmp + 16), z = LOAD16(tmp + 32);
        STORE16(to->bytes, x), STORE16(to->bytes + 16, y), STORE16(to->bytes + 32, z);
    }
    return head(to, to->bytes, len);
}
Str *strCatN_at(TextPlace *to, Str **parts, i64 n) { return cats(to, parts, n, true); }
Str *strConcatN_at(TextPlace *to, Str **parts, i64 n) { return cats(to, parts, n, false); }

static const char digits[201] = "0001020304050607080910111213141516171819202122232425262728293031323334353637383940414243444546474849"
                                "5051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";
static inline u8 *put_int(u8 *p, u64 u) { // backwards from p
    while (u >= 100) {
        u64 q = u / 100;
        __builtin_memcpy(p -= 2, digits + 2 * (u - q * 100), 2);
        u = q;
    }
    if (u >= 10) __builtin_memcpy(p -= 2, digits + 2 * u, 2);
    else *--p = (u8)('0' + u);
    return p;
}
Str *showInt_at(TextPlace *to, i64 v) {
    if (!to) return showInt(v);
    u8 *end = to->bytes + 24, *p = put_int(end, v < 0 ? 0 - (u64)v : (u64)v);
    if (v < 0) *--p = '-';
    return head(to, p, end - p);
}
Str *fmtInt_at(TextPlace *to, i64 v, Str *pad, i64 flags, i64 width, i64 prec) {
    i64 typ = flags >> 16 & 0xff;
    if (!to || (flags & ~((i64)0xff << 16 | (i64)1 << 33)) != 0 || (typ != 0 && typ != 'd') || (u64)width > PLACE_TEXT || pad->len != 1) return fmtInt(v, pad, flags, width, prec);
    bool zero = flags >> 33 & 1;
    u8 fc = pad->p[0], *end = to->bytes + PLACE_TEXT;
    if (width) fill(to->bytes, zero && fc == ' ' ? '0' : fc);
    u8 *p = put_int(end, v < 0 ? 0 - (u64)v : (u64)v);
    if (v < 0 && !zero) *--p = '-';
    u8 *from = end - width + (v < 0 && zero);
    if (p > from) p = from;
    if (v < 0 && zero) *--p = '-';
    return head(to, p, end - p);
}

// A piece of s. The bytes of nearly every text lie in the heap or in the program: then the piece is a head in its place and
// nothing else. This path is in line in release programs (release/rt_inline.py), so what it calls is not static.
// (The head keeps all of s alive until the place is used again or the function returns. One character has a text of its own, which does not.)
__attribute__((noinline)) Str *piece_slow(TextPlace *to, Str *s, i64 a, i64 n) {
    if (n == s->len) return text_move(to, s); // s itself: who keeps it needs no new head
    if (n <= 1) return str_new(s->p + a, n);
    if (to) return in_frame(s->p) ? text_put(to, s->p + a, n) : head(to, s->p + a, n);
    return in_frame(s->p) ? str_new(s->p + a, n) : strSub(s, a, n);
}
static inline Str *piece(TextPlace *to, Str *s, i64 a, i64 n) {
    const u8 *p = s->p;
    if (__builtin_expect(!to || in_stack(p) || n == s->len || n <= 1, 0)) return piece_slow(to, s, a, n);
    return head(to, p + a, n);
}
Str *strSub_at(TextPlace *to, Str *s, i64 i, i64 n) { return piece(to, s, i, n); }
__attribute__((noinline)) Str *slice_step_at(TextPlace *to, Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    return text_move(to, strSlice(text_own(s), a, ka, b, kb, step));
}
Str *strSlice_at(TextPlace *to, Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    if (__builtin_expect(step != 1, 0)) return slice_step_at(to, s, a, ka, b, kb, step);
    i64 n = s->len, lo = bound1(n, a, ka, 0), hi = bound1(n, b, kb, n);
    return piece(to, s, lo, hi <= lo ? 0 : hi - lo);
}
static __attribute__((noinline)) Str *strip_slow(TextPlace *to, Str *s) { return text_move(to, str_strip(text_own(s))); }
static inline bool blank(u8 c) { return c == ' ' || (c >= 9 && c <= 13); }
Str *str_strip_at(TextPlace *to, Str *s) {
    const u8 *p = s->p;
    i64 a = 0, b = s->len;
    while (a < b && blank(p[a])) a++;
    while (a < b && blank(p[b - 1])) b--;
    if (a < b && (p[a] | p[b - 1]) & 0x80) return strip_slow(to, s);
    return piece(to, s, a, b - a);
}
Str *str_next_line_at(TextPlace *to, Str *s, i64 *at) {
    i64 a = *at;
    if (a >= s->len) return 0;
    i64 e = rt_line_end(s, a, at);
    return piece(to, s, a, e - a);
}
static inline Str *pad_at(TextPlace *to, Str *s, u8 c, i64 pad, bool left) { // s and pad times c after it (left) or before it
    i64 n = s->len;
    const u8 *p = s->p;
    u8 tmp[PLACE_TEXT];
    if (__builtin_expect(inside(to, p), 0)) move_bytes(tmp, p, n), p = tmp;
    fill(to->bytes, c);
    move_bytes(to->bytes + (left ? 0 : pad), p, n);
    return head(to, to->bytes, n + pad);
}
static inline Str *just(TextPlace *to, Str *s, i64 w, bool left) {
    i64 n = s->len, pad = (i64)((u64)w - (u64)rt_runecount(s)); // as rt_pad does it, for a w next to the smallest int
    if (pad <= 0) return text_move(to, s);
    if (!to || pad > PLACE_TEXT || n + pad > PLACE_TEXT) return left ? str_ljust(s, w) : str_rjust(s, w);
    return pad_at(to, s, ' ', pad, left);
}
Str *str_ljust_at(TextPlace *to, Str *s, i64 w) { return just(to, s, w, true); }
Str *str_rjust_at(TextPlace *to, Str *s, i64 w) { return just(to, s, w, false); }
Str *fmtStr_at(TextPlace *to, Str *s, Str *pad, i64 flags, i64 width, i64 prec) {
    i64 align = flags & 0xff;
    if (prec < 0 && flags >> 8 == 0 && (align == 0 || align == '<' || align == '>') && pad->len == 1) {
        i64 n = s->len, left = (i64)((u64)width - (u64)rt_runecount(s));
        if (left <= 0) return text_move(to, s);
        if (to && left <= PLACE_TEXT && n + left <= PLACE_TEXT) return pad_at(to, s, pad->p[0], left, align != '>');
    }
    return text_move(to, fmtStr(text_own(s), pad, flags, width, prec));
}
Str *strRepeat_at(TextPlace *to, Str *s, i64 n) {
    i64 k = s->len;
    if (!to || n <= 1 || n > PLACE_TEXT || k * n > PLACE_TEXT) return in_frame(s) ? text_move(to, strRepeat(to_heap(s), n)) : strRepeat(s, n);
    u8 *q = to->bytes;
    if (k == 1) {
        fill(q, s->p[0]);
    } else {
        if (inside(to, s->p)) s = to_heap(s);
        for (i64 i = 0; i < n; i++, q += k) move_bytes(q, s->p, k);
    }
    return head(to, to->bytes, k * n);
}

// --- big integers ---
static __attribute__((noinline)) Big *big_heap(Big *b) {
    Big *r = rt_alloc(sizeof(Big) + (u64)b->n * 8, ATOMIC);
    memcpy(r, b, sizeof(Big) + (u64)b->n * 8);
    return r;
}
Big *big_own(Big *b) { return in_frame(b) ? big_heap(b) : b; }
static inline Big *big_put(BigPlace *to, const Big *b) {
    i64 n = b->n, neg = b->neg;
    u64 x = 0, y = 0, z = 0, w = 0;
    if (n > 0) x = b->d[0];
    if (n > 1) y = b->d[1];
    if (n > 2) z = b->d[2];
    if (n > 3) w = b->d[3];
    to->n = n, to->neg = neg, to->d[0] = x, to->d[1] = y, to->d[2] = z, to->d[3] = w;
    return (Big *)to;
}
Big *big_ret(Big *b, u8 *frame, u64 size, BigPlace *to) { return (u64)b - (u64)frame < size ? to ? big_put(to, b) : big_heap(b) : b; }
static inline Big *big2(BigPlace *to, u64 lo, u64 hi, u64 neg) {
    i64 n = hi ? 2 : lo != 0;
    to->n = n, to->neg = n ? (i64)neg : 0, to->d[0] = lo, to->d[1] = hi;
    return (Big *)to;
}
Big *bigOf_at(BigPlace *to, i64 v) { return to ? big2(to, v < 0 ? 0 - (u64)v : (u64)v, 0, v < 0) : bigOf(v); }
static inline u128 val(const Big *a) { return a->n == 0 ? 0 : a->n == 1 ? a->d[0] : (u128)a->d[1] << 64 | a->d[0]; }
static inline Big *addsub(BigPlace *to, Big *a, Big *b, i64 neg) {
    if (!to || a->n > 2 || b->n > 2) return neg ? bigSub(a, b) : bigAdd(a, b);
    u128 x = val(a), y = val(b);
    i64 an = a->neg, bn = b->neg ^ neg;
    if (an == bn) {
        u128 s = x + y;
        i64 n = s < x ? 3 : (u64)(s >> 64) ? 2 : (u64)s != 0;
        to->n = n, to->neg = n ? an : 0, to->d[0] = (u64)s, to->d[1] = (u64)(s >> 64), to->d[2] = 1;
        return (Big *)to;
    }
    if (x < y) x = y - x, an = bn;
    else x -= y;
    return big2(to, (u64)x, (u64)(x >> 64), an);
}
Big *bigAdd_at(BigPlace *to, Big *a, Big *b) { return addsub(to, a, b, 0); }
Big *bigSub_at(BigPlace *to, Big *a, Big *b) { return addsub(to, a, b, 1); }
Big *bigMul_at(BigPlace *to, Big *a, Big *b) {
    if (!to || a->n > 2 || b->n > 2) return bigMul(a, b);
    i64 neg = a->neg ^ b->neg;
    if (a->n <= 1 && b->n <= 1) {
        u128 t = (u128)(a->n ? a->d[0] : 0) * (b->n ? b->d[0] : 0);
        return big2(to, (u64)t, (u64)(t >> 64), neg);
    }
    u128 x = val(a), y = val(b);
    u64 x0 = (u64)x, x1 = (u64)(x >> 64), y0 = (u64)y, y1 = (u64)(y >> 64);
    u128 p00 = (u128)x0 * y0, p01 = (u128)x0 * y1, p10 = (u128)x1 * y0, p11 = (u128)x1 * y1;
    u128 m = (p00 >> 64) + (u64)p01 + (u64)p10;
    u128 h = p11 + (p01 >> 64) + (p10 >> 64) + (m >> 64);
    u64 d0 = (u64)p00, d1 = (u64)m, d2 = (u64)h, d3 = (u64)(h >> 64);
    i64 n = d3 ? 4 : d2 ? 3 : d1 ? 2 : d0 != 0;
    to->n = n, to->neg = n ? neg : 0, to->d[0] = d0, to->d[1] = d1, to->d[2] = d2, to->d[3] = d3;
    return (Big *)to;
}
static inline Big *divmod_at(BigPlace *to, Big *a, Big *b, bool mod) {
    if (to && a->n <= 1 && b->n == 1) {
        u64 x = a->n ? a->d[0] : 0, y = b->d[0], q = x / y, r = x - q * y;
        bool up = r != 0 && a->neg != b->neg; // rounded toward zero: one more away from it
        i64 bn = b->neg, neg = a->neg ^ bn;
        return mod ? big2(to, up ? y - r : r, 0, bn) : big2(to, q + up, 0, neg);
    }
    return mod ? bigMod(a, b) : bigDiv(a, b);
}
Big *bigDiv_at(BigPlace *to, Big *a, Big *b) { return divmod_at(to, a, b, false); }
Big *bigMod_at(BigPlace *to, Big *a, Big *b) { return divmod_at(to, a, b, true); }
Big *bigNeg_at(BigPlace *to, Big *a) {
    if (!to || a->n > 4) return bigNeg(a);
    big_put(to, a);
    to->neg = to->n ? !to->neg : 0;
    return (Big *)to;
}

// All places of a function, n words, where it begins, if it may run for long: what earlier calls have left there could be the address of
// something large, and the collector would keep that until the place is filled.
void places_empty(u64 *at, i64 n) { __builtin_memset(at, 0, (u64)n * 8); }

// --- lists ---
// A list that does not leave its function: its head lies in the frame, and up to PLACE_LIST words of its elements. list_drop gives
// back what it holds; compiler/ir/escape.zepto calls it where nobody needs the list any more, also if there was none: cap is 0 then.
_Static_assert(sizeof(ListPlace) == 12 * 8, "ESC_WORDS of compiler/ir/escape.zepto");
__attribute__((noinline)) void list_drop_full(List *l) {
    if (in_place(l)) place_left(l);
    else if (l->esz > 8) flat_leave(l);
    else rt_free(l->data, l->cap * l->esz);
    l->cap = 0, l->data = 0;
}
void list_drop(List *l) { // in line in release programs
    if (l->cap) list_drop_full(l);
}
__attribute__((noinline)) List *list_new_far(List *l, i64 len, i64 esz, int kind) { // not static: list_new_in is in line in release programs
    l->cap = 0; // rt_alloc can fail or collect
    l->len = len, l->esz = (int)esz, l->kind = kind;
    l->data = rt_alloc((u64)(len * esz), kind), l->cap = len;
    return l;
}
List *list_new_in(ListPlace *to, i64 len, i64 esz, int kind) {
    List *l = &to->l;
    if (__builtin_expect(len * esz > (i64)sizeof to->words, 0)) return list_new_far(l, len, esz, kind);
    l->len = len, l->esz = (int)esz, l->kind = kind, l->data = to->words;
    l->cap = esz == 8 ? PLACE_LIST : PLACE_LIST * 8;
    // All words, not only the first len: the collector would keep alive what earlier calls have left in the others.
    __builtin_memset(to->words, 0, sizeof to->words);
    return l;
}
// list_for: up to PLACE_LIST words lie in the place, and the first of a longer list, too, if its first room is no larger.
List *list_for_at(ListPlace *to, u64 n, i64 esz, int kind, u64 first) {
    List *l = &to->l;
    u64 most = esz == 8 ? PLACE_LIST : PLACE_LIST * 8, len = n < first ? n : first;
    l->esz = esz, l->kind = kind, l->data = to->words;
    if (__builtin_expect(len > most, 0)) {
        l->len = l->cap = 0; // rt_alloc can fail or collect
        list_first_room(l, n, first);
        return l;
    }
    l->len = (i64)len, l->cap = (i64)most;
    for (int i = 0; i < PLACE_LIST; i += 4) to->words[i] = to->words[i + 1] = to->words[i + 2] = to->words[i + 3] = 0;
    return l;
}
