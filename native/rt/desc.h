// Type descriptions. The compiler writes one for every type whose values the runtime has to compare,
// order or print without knowing the type at compile time: {kind, n, args...}.
#ifndef ZEPTO_DESC_H
#define ZEPTO_DESC_H
#include "rt.h"

enum { K_INT = 1, K_FLOAT, K_BOOL, K_STR, K_BIG, K_LIST, K_SET, K_MAP, K_TUPLE, K_OPT, K_STRUCT, K_ENUM, K_FN };

typedef struct Desc {
    i64 kind;
    i64 n;
    struct Desc *args[];
} Desc;

// A struct is described as {K_STRUCT, n, name, (field name, field description) * n, default * n},
// where a default is 0 or a function of the program that returns the default value of the field
// (only in programs that call parse_json); an enum as {K_ENUM, n, name, variant * n, flags} with
// the variants below, flags 1 for the Json enum. The value of an enum is a pointer to {number of
// the variant, values...}; variants without values are single objects in the data.
typedef struct Variant {
    i64 n;
    Str *name;
    Desc *args[]; // the descriptions of the n values, the names of their fields ("" if they have
                  // none), and for a variant without values its single object
} Variant;

// The block of a value of an enum: the number of the variant, then its values. The low 3 bits of the value may hold the number
// too (compiler/ir/embed.zepto), but never for an enum of a row, of a request or of parse_json.
static inline u64 *enum_block(u64 v) { return (u64 *)(v & ~(u64)7); }

i64 rt_eq(Desc *d, u64 a, u64 b);  // a == b
i64 rt_cmp(Desc *d, u64 a, u64 b); // -1, 0, 1
Str *rt_show(Desc *d, u64 v);      // as inside a list: strings in quotes
Str *rt_show_optstr(Str *s);       // str(x) of a str?: the text itself, or none

// A text under construction.
typedef struct Buf {
    u8 *p;
    i64 n, cap;
} Buf;
void buf_add(Buf *b, const u8 *p, i64 n);
void buf_str(Buf *b, Str *s);
void buf_c(Buf *b, const char *s);
Str *buf_done(Buf *b);

// An element of more than 8 bytes lies in the list itself (flat.c): its value is its address.
static inline u64 list_get(List *l, i64 i) {
    if (__builtin_expect(l->esz > 8, 0)) return (u64)l->data + (u64)(i * l->esz);
    return l->esz == 8 ? ((u64 *)l->data)[i] : ((u8 *)l->data)[i];
}
i64 flat_place(List *l, u64 x);
void flat_delete(List *l, i64 i);
void flat_reverse(List *l);
void flat_sort(List *l, List *keys, Desc *d, i64 rev);
void flat_heapify(List *h, Desc *d);
static inline void list_set(List *l, i64 i, u64 w) {
    if (l->esz == 8) ((u64 *)l->data)[i] = w;
    else ((u8 *)l->data)[i] = (u8)w;
}
static inline f64 bits_float(u64 w) {
    f64 f;
    __builtin_memcpy(&f, &w, 8);
    return f;
}
static inline u64 float_bits(f64 f) {
    u64 w;
    __builtin_memcpy(&w, &f, 8);
    return w;
}
// few_runs: numbers with `down` steps down in their row are so many sorted runs. Is it less work to merge these than to sort by
// every byte in which the numbers can differ? A round of merges costs about as much as three bytes: the runs do not end where the
// merge sort cuts.
static inline bool few_runs(i64 down, u64 range) { return (64 - __builtin_clzll(down)) * 24 <= 64 - __builtin_clzll(range | 1); }

// float_order gives the bits of a float as an int that keeps the order: NaN is below everything, -0.0 is 0.0.
static inline i64 float_order(u64 w) {
    if (w << 1 > (u64)0x7ff << 53) return INT64_MIN;
    return w >> 63 ? -(i64)(w << 1 >> 1) : (i64)w;
}

// Two texts: the same one, or the same bytes.
static inline i64 eq_str(const Str *a, const Str *b) {
    if (a == b) return 1;
    i64 n = a->len;
    if (n != b->len) return 0;
    const u8 *ap = a->p, *bp = b->p;
    if (n >= 8) {
        u64 p, q;
        __builtin_memcpy(&p, ap, 8);
        __builtin_memcpy(&q, bp, 8);
        if (p != q) return 0;
        if (n == 8) return 1;
        return memcmp(ap + 8, bp + 8, (size_t)(n - 8)) == 0;
    }
    if (n >= 4) {
        u32 p, q;
        __builtin_memcpy(&p, ap, 4);
        __builtin_memcpy(&q, bp, 4);
        if (p != q) return 0;
        __builtin_memcpy(&p, ap + n - 4, 4);
        __builtin_memcpy(&q, bp + n - 4, 4);
        return p == q;
    }
    for (i64 i = 0; i < n; i++)
        if (ap[i] != bp[i]) return 0;
    return 1;
}

#endif
