// Comparing, ordering and printing values by their type description.
#include "desc.h"
#include "strings.h"

i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
i64 eqMap(void *a, void *b, Desc *vd);
i64 eqSet(void *a, void *b);
void rt_show_map(Buf *b, Desc *d, u64 v, void (*show)(Buf *, Desc *, u64));
Str *showInt(i64 v);
Str *showBool(i64 v);

__attribute__((noinline)) void buf_add(Buf *b, const u8 *p, i64 n) { // in show() it would cost every level of a deep value stack
    if (n <= 0) return;
    if (b->n + n > b->cap) {
        i64 cap = b->cap ? b->cap * 2 : 64;
        while (cap < b->n + n) cap *= 2;
        u8 *q = rt_alloc(cap, ATOMIC);
        if (b->n) memcpy(q, b->p, b->n);
        b->p = q, b->cap = cap;
    }
    memcpy(b->p + b->n, p, n);
    b->n += n;
}

void buf_str(Buf *b, Str *s) { buf_add(b, s->p, s->len); }

void buf_c(Buf *b, const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    buf_add(b, (const u8 *)s, n);
}

Str *buf_done(Buf *b) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    s->len = b->n, s->p = b->p ? b->p : (const u8 *)"";
    return s;
}

// boxed reports whether an optional of this type is a pointer to a word (see rt.h).
static bool boxed(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_OPT; }

static inline i64 cmp_str(const Str *a, const Str *b) {
    if (a == b) return 0;
    i64 al = a->len, bl = b->len;
    i64 n = al < bl ? al : bl;
    const u8 *ap = a->p, *bp = b->p;
    if (n >= 8) {
        u64 p, q;
        __builtin_memcpy(&p, ap, 8);
        __builtin_memcpy(&q, bp, 8);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap64(p);
            q = __builtin_bswap64(q);
#endif
            return p < q ? -1 : 1;
        }
        if (n > 8) {
            int c = memcmp(ap + 8, bp + 8, (size_t)(n - 8));
            if (c != 0) return c < 0 ? -1 : 1;
        }
    } else if (n >= 4) {
        u32 p, q;
        __builtin_memcpy(&p, ap, 4);
        __builtin_memcpy(&q, bp, 4);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap32(p);
            q = __builtin_bswap32(q);
#endif
            return p < q ? -1 : 1;
        }
        __builtin_memcpy(&p, ap + n - 4, 4);
        __builtin_memcpy(&q, bp + n - 4, 4);
        if (p != q) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            p = __builtin_bswap32(p);
            q = __builtin_bswap32(q);
#endif
            return p < q ? -1 : 1;
        }
    } else {
        for (i64 i = 0; i < n; i++)
            if (ap[i] != bp[i]) return ap[i] < bp[i] ? -1 : 1;
    }
    return al < bl ? -1 : al > bl;
}

static inline i64 cmp_float(f64 a, f64 b) { // as Go's cmp.Compare: NaN is below everything and equal to itself
    if (a < b) return -1;
    if (a > b) return 1;
    if (a == b) return 0;
    return a != a ? (b != b ? 0 : -1) : 1;
}

i64 rt_eq(Desc *d, u64 a, u64 b) {
    switch (d->kind) {
    case K_INT:
    case K_BOOL:
    case K_STRUCT:
        return a == b;
    case K_FLOAT:
        return bits_float(a) == bits_float(b);
    case K_STR:
        return eq_str((Str *)a, (Str *)b);
    case K_BIG:
        return cmpBig((Big *)a, (Big *)b) == 0;
    case K_LIST: {
        List *x = (List *)a, *y = (List *)b;
        if (x->len != y->len) return 0;
        if (x->len == 0) return 1;
        Desc *ed = d->args[0];
        if (x->esz > 8) {
            for (i64 i = 0; i < x->len; i++)
                if (!rt_eq(ed, list_get(x, i), list_get(y, i))) return 0;
            return 1;
        }
        if (x == y && (ed->kind == K_INT || ed->kind == K_STRUCT || ed->kind == K_BOOL || ed->kind == K_STR || ed->kind == K_BIG)) return 1;
        if (ed->kind == K_INT || ed->kind == K_STRUCT) return memcmp(x->data, y->data, (size_t)x->len * 8) == 0;
        if (ed->kind == K_BOOL) return memcmp(x->data, y->data, (size_t)x->len) == 0;
        if (ed->kind == K_STR) {
            Str **xp = (Str **)x->data, **yp = (Str **)y->data;
            for (i64 i = 0; i < x->len; i++)
                if (!eq_str(xp[i], yp[i])) return 0;
            return 1;
        }
        for (i64 i = 0; i < x->len; i++)
            if (!rt_eq(ed, list_get(x, i), list_get(y, i))) return 0;
        return 1;
    }
    case K_TUPLE: {
        const u64 *xa = (const u64 *)a, *yb = (const u64 *)b;
        for (i64 i = 0; i < d->n; i++) {
            u64 x = xa[i], y = yb[i];
            Desc *fd = d->args[i];
            i64 eq;
            if (fd->kind == K_INT || fd->kind == K_BOOL || fd->kind == K_STRUCT) eq = (x == y);
            else if (fd->kind == K_STR) eq = eq_str((Str *)x, (Str *)y);
            else if (fd->kind == K_FLOAT) eq = (bits_float(x) == bits_float(y));
            else eq = rt_eq(fd, x, y);
            if (!eq) return 0;
        }
        return 1;
    }
    case K_OPT:
        if (a == 0 || b == 0) return a == b;
        if (boxed(d->args[0])) return rt_eq(d->args[0], *(u64 *)a, *(u64 *)b);
        return rt_eq(d->args[0], a, b);
    case K_FN:
        return 0;
    case K_MAP:
        return eqMap((void *)a, (void *)b, d->args[1]);
    case K_SET:
        return eqSet((void *)a, (void *)b);
    case K_ENUM: {
        u64 *x = enum_block(a), *y = enum_block(b);
        if (x == y) return 1;
        if (x[0] != y[0]) return 0;
        Variant *v = (Variant *)d->args[1 + x[0]];
        for (i64 i = 0; i < v->n; i++)
            if (!rt_eq(v->args[i], x[1 + i], y[1 + i])) return 0;
        return 1;
    }
    }
    return a == b; // int, bool, and structs, which are compared by identity
}

i64 rt_cmp(Desc *d, u64 a, u64 b) {
    switch (d->kind) {
    case K_INT:
    case K_BOOL:
        return (i64)a < (i64)b ? -1 : (i64)a > (i64)b;
    case K_FLOAT:
        return cmp_float(bits_float(a), bits_float(b));
    case K_STR:
        return cmp_str((Str *)a, (Str *)b);
    case K_BIG:
        return cmpBig((Big *)a, (Big *)b);
    case K_LIST: {
        List *x = (List *)a, *y = (List *)b;
        i64 m = x->len < y->len ? x->len : y->len;
        Desc *ed = d->args[0];
        if (ed->kind == K_INT) {
            const i64 *xp = (const i64 *)x->data, *yp = (const i64 *)y->data;
            for (i64 i = 0; i < m; i++)
                if (xp[i] != yp[i]) return xp[i] < yp[i] ? -1 : 1;
        } else if (ed->kind == K_STR) {
            Str **xp = (Str **)x->data, **yp = (Str **)y->data;
            for (i64 i = 0; i < m; i++) {
                i64 c = cmp_str(xp[i], yp[i]);
                if (c != 0) return c;
            }
        } else {
            for (i64 i = 0; i < m; i++) {
                i64 c = rt_cmp(ed, list_get(x, i), list_get(y, i));
                if (c != 0) return c;
            }
        }
        return x->len < y->len ? -1 : x->len > y->len;
    }
    case K_TUPLE: {
        const u64 *xa = (const u64 *)a, *yb = (const u64 *)b;
        for (i64 i = 0; i < d->n; i++) {
            u64 x = xa[i], y = yb[i];
            Desc *fd = d->args[i];
            i64 c;
            if (fd->kind == K_INT || fd->kind == K_BOOL) {
                if (x == y) continue;
                return (i64)x < (i64)y ? -1 : 1;
            } else if (fd->kind == K_STR) {
                c = cmp_str((Str *)x, (Str *)y);
            } else if (fd->kind == K_FLOAT) {
                c = cmp_float(bits_float(x), bits_float(y));
            } else {
                c = rt_cmp(fd, x, y);
            }
            if (c != 0) return c;
        }
        return 0;
    }
    }
    return (i64)a < (i64)b ? -1 : (i64)a > (i64)b; // int, bool
}

static void show(Buf *b, Desc *d, u64 v) {
    switch (d->kind) {
    case K_INT:
        buf_str(b, showInt((i64)v));
        return;
    case K_FLOAT:
        buf_str(b, showFloat(bits_float(v)));
        return;
    case K_BOOL:
        buf_c(b, v ? "true" : "false");
        return;
    case K_STR:
        buf_str(b, quote((Str *)v));
        return;
    case K_BIG:
        buf_str(b, showBig((Big *)v));
        return;
    case K_LIST: {
        List *l = (List *)v;
        buf_c(b, "[");
        for (i64 i = 0; i < l->len; i++) {
            if (i > 0) buf_c(b, ", ");
            show(b, d->args[0], list_get(l, i));
        }
        buf_c(b, "]");
        return;
    }
    case K_TUPLE:
        buf_c(b, "(");
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) buf_c(b, ", ");
            show(b, d->args[i], ((u64 *)v)[i]);
        }
        buf_c(b, ")");
        return;
    case K_OPT:
        if (v == 0) buf_c(b, "none");
        else show(b, d->args[0], boxed(d->args[0]) ? *(u64 *)v : v);
        return;
    case K_MAP:
    case K_SET:
        rt_show_map(b, d, v, show);
        return;
    case K_STRUCT:
        buf_str(b, (Str *)d->args[0]);
        buf_c(b, "(");
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) buf_c(b, ", ");
            buf_str(b, (Str *)d->args[1 + 2 * i]);
            buf_c(b, "=");
            show(b, d->args[2 + 2 * i], ((u64 *)v)[i]);
        }
        buf_c(b, ")");
        return;
    case K_ENUM: {
        u64 *x = enum_block(v);
        Variant *vd = (Variant *)d->args[1 + x[0]];
        buf_str(b, vd->name);
        if (vd->n == 0) return;
        buf_c(b, "(");
        for (i64 i = 0; i < vd->n; i++) {
            if (i > 0) buf_c(b, ", ");
            show(b, vd->args[i], x[1 + i]);
        }
        buf_c(b, ")");
        return;
    }
    }
    buf_c(b, "<function>");
}

Str *rt_show(Desc *d, u64 v) {
    Buf b = {0};
    show(&b, d, v);
    return buf_done(&b);
}

Str *rt_show_optstr(Str *s) { return s ? s : S("none"); }

// assertFail is a failed assert: the text of the statement, the message and both sides.
_Noreturn void assertFail(Str *text, Str *msg, i64 sides, Str *left, Str *right, i64 structs) {
    Buf b = {0};
    buf_str(&b, text);
    if (msg->len > 0) {
        buf_c(&b, "\n    message: ");
        buf_str(&b, msg);
    }
    if (sides) {
        buf_c(&b, "\n    left:  ");
        buf_str(&b, left);
        buf_c(&b, "\n    right: ");
        buf_str(&b, right);
    }
    if (structs && strEq(left, right)) buf_c(&b, "\n    help: `==` on structs asks whether both are the same object; compare `to_json(a) == to_json(b)`");
    fail(buf_done(&b));
}

// copyWords is x.copy() of a struct.
void *copyWords(void *p, i64 bytes, i64 kind) {
    void *q = rt_alloc(bytes, kind);
    memcpy(q, p, bytes);
    return q;
}

// sortByKeys sorts the list by the keys the program computed for its elements (sort(key=...)).
// All specialized paths are 100% stable: equal keys preserve original order.
void sortList(List *l, Desc *d, i64 rev);

// texts_shared: how many bytes do all these texts begin with? They are column col of the keys at the places in a, or
// without a at i; col is -1 if the keys are the texts. The first `from` bytes are known to be the same; `most` is enough.
typedef struct ColKey { u64 low, k; } ColKey; // for sort_by_cols; the lower half of low is the place of the element in the list

static i64 texts_shared(const u64 *keys, const ColKey *a, i64 n, i64 col, i64 from, i64 most) {
#define KEY_TEXT(i) ((const Str *)(col < 0 ? keys[i] : ((const u64 *)keys[a ? (u32)a[i].low : (u64)(i)])[col]))
    const Str *f = KEY_TEXT(0);
    i64 k = f->len < most ? f->len : most;
    for (i64 i = 1; i < n; i++) k = KEY_TEXT(i)->len < k ? KEY_TEXT(i)->len : k; // first: no text is compared further
    for (i64 i = 1; i < n && k > from; i++) {
        const Str *s = KEY_TEXT(i);
        if (s == f) continue;
        i64 j = from;
        while (j + 8 <= k && memcmp(s->p + j, f->p + j, 8) == 0) j += 8;
        while (j < k && s->p[j] == f->p[j]) j++;
        k = j;
    }
#undef KEY_TEXT
    return k;
}

// Strings are sorted by the first 8 bytes in which they can differ: those behind sort_skip, the bytes that all of them
// share ("order-00017" and "order-00018"). Set at the start of a sort.
static i64 sort_skip;

static inline u64 str_prefix8(const Str *s) {
    i64 len = s->len - sort_skip;
    const u8 *p = s->p + sort_skip;
    if (len >= 8) {
        u64 w;
        __builtin_memcpy(&w, p, 8);
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        return __builtin_bswap64(w);
#else
        return w;
#endif
    }
    u64 w = 0;
    if (len >= 4) {
        u32 v;
        __builtin_memcpy(&v, p, 4);
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        v = __builtin_bswap32(v);
#endif
        w = (u64)v << 32;
        p += 4;
        len -= 4;
        if (len >= 2) {
            u16 u;
            __builtin_memcpy(&u, p, 2);
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            u = __builtin_bswap16(u);
#endif
            w |= (u64)u << 16;
            p += 2;
            len -= 2;
            if (len) w |= (u64)p[0] << 8;
        } else if (len) {
            w |= (u64)p[0] << 24;
        }
        return w;
    }
    if (len >= 2) {
        u16 u;
        __builtin_memcpy(&u, p, 2);
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        u = __builtin_bswap16(u);
#endif
        w = (u64)u << 48;
        if (len == 3) w |= (u64)p[2] << 40;
        return w;
    }
    if (len == 1) w = (u64)p[0] << 56;
    return w;
}

typedef struct { u64 k; u64 v; } KV64;
typedef struct { u64 pref; u32 idx; u32 slen; } StrKey;
typedef struct { u64 u0; u64 pref; u32 idx; u32 slen; } IntStrKey;

// --- K_INT sortByKeys ---

static void msort_kv64(KV64 *dst, KV64 *src, i64 n) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(KV64));
        for (i64 i = 1; i < n; i++) {
            KV64 x = dst[i];
            i64 j = i;
            for (; j > 0 && x.k < dst[j - 1].k; j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_kv64(src, dst, m);
    msort_kv64(src + m, dst + m, n - m);
    if (src[m - 1].k <= src[m].k) {
        memcpy(dst, src, (size_t)n * sizeof(KV64));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        bool r = src[j].k < src[i].k;
        dst[k++] = r ? src[j] : src[i];
        j += r;
        i += !r;
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(KV64));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(KV64));
}

// Turns round the elements from a up to b.
static void turn(List *l, i64 a, i64 b) {
    for (b--; a < b; a++, b--) {
        u64 x = list_get(l, a);
        list_set(l, a, list_get(l, b)), list_set(l, b, x);
    }
}

// The first n keys stand in the order opposite to the one that is wanted. Equal ones (ties: there are some) keep theirs: they are
// turned twice. kd is null for keys that are numbers.
static void turn_all(List *l, const u64 *k, i64 n, Desc *kd, bool ties) {
    for (i64 a = 0, b; ties && a < n; a = b) {
        for (b = a + 1; b < n && (kd ? rt_cmp(kd, k[b - 1], k[b]) == 0 : k[b - 1] == k[b]);) b++;
        turn(l, a, b);
    }
    turn(l, 0, n);
}

static void sort_by_int(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const i64 *kd = (const i64 *)keys->data;
    i64 mn = kd[0], mx = kd[0], rises = 0, falls = 0;
    for (i64 i = 1; i < n; i++) {
        i64 v = kd[i];
        rises += v > kd[i - 1], falls += v < kd[i - 1];
        if (v < mn) mn = v;
        if (v > mx) mx = v;
    }
    i64 down = rev ? rises : falls;
    if (down == 0) return;
    if (rises == 0 || falls == 0) return turn_all(l, (const u64 *)kd, n, 0, down < n - 1);
    u64 range = (u64)mx - (u64)mn;

    if (n <= 64) {
        KV64 a[64];
        if (l->esz == 8) {
            u64 *ld = (u64 *)l->data;
            for (i64 i = 0; i < n; i++) a[i].k = rev ? (u64)mx - (u64)kd[i] : (u64)kd[i] - (u64)mn, a[i].v = ld[i];
            for (i64 i = 1; i < n; i++) {
                KV64 x = a[i];
                i64 j = i;
                for (; j > 0 && x.k < a[j - 1].k; j--) a[j] = a[j - 1];
                a[j] = x;
            }
            for (i64 i = 0; i < n; i++) ld[i] = a[i].v;
        } else {
            u8 *ld = (u8 *)l->data;
            for (i64 i = 0; i < n; i++) a[i].k = rev ? (u64)mx - (u64)kd[i] : (u64)kd[i] - (u64)mn, a[i].v = ld[i];
            for (i64 i = 1; i < n; i++) {
                KV64 x = a[i];
                i64 j = i;
                for (; j > 0 && x.k < a[j - 1].k; j--) a[j] = a[j - 1];
                a[j] = x;
            }
            for (i64 i = 0; i < n; i++) ld[i] = (u8)a[i].v;
        }
        return;
    }

    // Single ATOMIC allocation: l and keys remain rooted for the entire function.
    SCRATCH(room, (u64)n * 2 * sizeof(KV64));
    KV64 *buf = room.p;
    KV64 *cur = buf, *alt = buf + n;

    if (n < 256 || n > 0x7fffffff || few_runs(down, range)) {
        if (l->esz == 8) {
            u64 *ld = (u64 *)l->data;
            for (i64 i = 0; i < n; i++) cur[i].k = rev ? (u64)mx - (u64)kd[i] : (u64)kd[i] - (u64)mn, cur[i].v = ld[i];
            memcpy(alt, cur, (size_t)n * sizeof(KV64));
            msort_kv64(cur, alt, n);
            for (i64 i = 0; i < n; i++) ld[i] = cur[i].v;
        } else {
            u8 *ld = (u8 *)l->data;
            for (i64 i = 0; i < n; i++) cur[i].k = rev ? (u64)mx - (u64)kd[i] : (u64)kd[i] - (u64)mn, cur[i].v = ld[i];
            memcpy(alt, cur, (size_t)n * sizeof(KV64));
            msort_kv64(cur, alt, n);
            for (i64 i = 0; i < n; i++) ld[i] = (u8)cur[i].v;
        }
        return;
    }

    int npass = 0;
    for (u64 r = range; r; r >>= 8) npass++;
    u32 cnt[8][256];
    memset(cnt, 0, (size_t)npass * 256 * sizeof(u32));

    if (l->esz == 8) {
        const u64 *ld = (const u64 *)l->data;
        if (!rev) {
            for (i64 i = 0; i < n; i++) {
                u64 u = (u64)kd[i] - (u64)mn;
                cur[i].k = u, cur[i].v = ld[i];
                for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
            }
        } else {
            for (i64 i = 0; i < n; i++) {
                u64 u = (u64)mx - (u64)kd[i];
                cur[i].k = u, cur[i].v = ld[i];
                for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
            }
        }
    } else {
        const u8 *ld = (const u8 *)l->data;
        for (i64 i = 0; i < n; i++) {
            u64 u = rev ? (u64)mx - (u64)kd[i] : (u64)kd[i] - (u64)mn;
            cur[i].k = u, cur[i].v = ld[i];
            for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
        }
    }

    for (int p = 0; p < npass; p++) {
        u32 *c = cnt[p];
        int shift = p * 8;
        if (c[(cur[0].k >> shift) & 255] == (u32)n) continue;
        u32 sum = 0;
        for (int b = 0; b < 256; b++) {
            u32 t = c[b];
            c[b] = sum;
            sum += t;
        }
        for (i64 i = 0; i < n; i++) {
            KV64 e = cur[i];
            alt[c[(e.k >> shift) & 255]++] = e;
        }
        KV64 *sw = cur;
        cur = alt, alt = sw;
    }

    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = cur[i].v;
    } else {
        u8 *ld = (u8 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = (u8)cur[i].v;
    }
}

// --- K_STR sortByKeys ---

static inline u32 short_len(const Str *s) { // of what is behind the shared bytes; 9 for more than 8
    i64 n = s->len - sort_skip;
    return n <= 8 ? (u32)n : 9u;
}

static inline i64 cmp_str_tail(const Str *sa, const Str *sb) {
    i64 al = sa->len, bl = sb->len;
    i64 at = sort_skip + 8, m = (al < bl ? al : bl) - at;
    int c = memcmp(sa->p + at, sb->p + at, (size_t)m);
    if (c != 0) return c < 0 ? -1 : 1;
    return al < bl ? -1 : al > bl;
}

static inline bool lt_strkey(const StrKey *a, const StrKey *b, Str *const *kd, i64 rev) {
    if (a->pref != b->pref) return a->pref < b->pref; // pref is already inverted when rev != 0
    if (a->slen <= 8 || b->slen <= 8) return rev ? a->slen > b->slen : a->slen < b->slen;
    i64 c = cmp_str_tail(kd[a->idx], kd[b->idx]);
    return rev ? c > 0 : c < 0;
}

static void msort_strkey(StrKey *dst, StrKey *src, i64 n, Str *const *kd, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(StrKey));
        for (i64 i = 1; i < n; i++) {
            StrKey x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_strkey(&x, &dst[j - 1], kd, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_strkey(src, dst, m, kd, rev);
    msort_strkey(src + m, dst + m, n - m, kd, rev);
    if (!lt_strkey(&src[m], &src[m - 1], kd, rev)) {
        memcpy(dst, src, (size_t)n * sizeof(StrKey));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_strkey(&src[j], &src[i], kd, rev)) dst[k++] = src[j++];
        else dst[k++] = src[i++];
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(StrKey));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(StrKey));
}

static void permute_list_strkey(List *l, const StrKey *ord, void *scratch) {
    i64 n = l->len;
    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data, *sv = (u64 *)scratch;
        memcpy(sv, ld, (size_t)n * 8);
        for (i64 i = 0; i < n; i++) ld[i] = sv[ord[i].idx];
    } else {
        u8 *ld = (u8 *)l->data, *sv = (u8 *)scratch;
        memcpy(sv, ld, (size_t)n);
        for (i64 i = 0; i < n; i++) ld[i] = sv[ord[i].idx];
    }
}

static void sort_by_str(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    Str *const *kd = (Str *const *)keys->data;
    sort_skip = texts_shared((const u64 *)kd, 0, n, -1, 0, INT64_MAX);
    if (n <= 64) {
        StrKey a[64];
        u64 sv[64];
        for (i64 i = 0; i < n; i++) {
            Str *s = kd[i];
            u64 p = str_prefix8(s);
            a[i].pref = rev ? ~p : p;
            a[i].idx = (u32)i;
            a[i].slen = short_len(s);
        }
        for (i64 i = 1; i < n; i++) {
            StrKey x = a[i];
            i64 j = i;
            for (; j > 0 && lt_strkey(&x, &a[j - 1], kd, rev); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        permute_list_strkey(l, a, sv);
        return;
    }

    SCRATCH(room, (u64)n * 2 * sizeof(StrKey));
    StrKey *buf = room.p;
    StrKey *cur = buf, *alt = buf + n;

    if (n < 512) {
        for (i64 i = 0; i < n; i++) {
            Str *s = kd[i];
            u64 p = str_prefix8(s);
            cur[i].pref = rev ? ~p : p;
            cur[i].idx = (u32)i;
            cur[i].slen = short_len(s);
        }
        memcpy(alt, cur, (size_t)n * sizeof(StrKey));
        msort_strkey(cur, alt, n, kd, rev);
        permute_list_strkey(l, cur, alt);
        return;
    }

    u32 cnt[8][256];
    memset(cnt, 0, sizeof cnt);
    for (i64 i = 0; i < n; i++) {
        Str *s = kd[i];
        u64 p = str_prefix8(s);
        if (rev) p = ~p;
        cur[i].pref = p;
        cur[i].idx = (u32)i;
        cur[i].slen = short_len(s);
        for (int k = 0; k < 8; k++) cnt[k][(p >> (k * 8)) & 255]++;
    }
    for (int k = 0; k < 8; k++) {
        u32 *c = cnt[k];
        int shift = k * 8;
        if (c[(cur[0].pref >> shift) & 255] == (u32)n) continue;
        u32 sum = 0;
        for (int b = 0; b < 256; b++) {
            u32 t = c[b];
            c[b] = sum;
            sum += t;
        }
        for (i64 i = 0; i < n; i++) {
            StrKey e = cur[i];
            alt[c[(e.pref >> shift) & 255]++] = e;
        }
        StrKey *sw = cur;
        cur = alt, alt = sw;
    }
    // Resolve any tie-groups with identical 8-byte prefix where lengths differ or > 8.
    for (i64 lo = 0; lo < n;) {
        u64 p = cur[lo].pref;
        u32 sl0 = cur[lo].slen;
        bool need = (sl0 > 8);
        i64 hi = lo + 1;
        while (hi < n && cur[hi].pref == p) {
            if (cur[hi].slen != sl0) need = true;
            hi++;
        }
        if (need && hi - lo > 1) {
            i64 g = hi - lo;
            if (g <= 24) {
                for (i64 i = lo + 1; i < hi; i++) {
                    StrKey x = cur[i];
                    i64 j = i;
                    for (; j > lo && lt_strkey(&x, &cur[j - 1], kd, rev); j--) cur[j] = cur[j - 1];
                    cur[j] = x;
                }
            } else {
                memcpy(alt + lo, cur + lo, (size_t)g * sizeof(StrKey));
                msort_strkey(cur + lo, alt + lo, g, kd, rev);
            }
        }
        lo = hi;
    }
    permute_list_strkey(l, cur, alt);
}

// --- K_TUPLE (int, str) sortByKeys ---

static inline bool lt_intstr_pref(const IntStrKey *a, const IntStrKey *b, const u64 *kd, i64 rev) {
    if (a->pref != b->pref) return a->pref < b->pref; // pref is already inverted when rev != 0
    if (a->slen <= 8 || b->slen <= 8) return rev ? a->slen > b->slen : a->slen < b->slen;
    Str *sa = (Str *)((const u64 *)kd[a->idx])[1];
    Str *sb = (Str *)((const u64 *)kd[b->idx])[1];
    i64 c = cmp_str_tail(sa, sb);
    return rev ? c > 0 : c < 0;
}

static inline bool lt_intstr_full(const IntStrKey *a, const IntStrKey *b, const u64 *kd, i64 rev) {
    if (a->u0 != b->u0) return a->u0 < b->u0; // u0 is already order-adjusted for rev
    return lt_intstr_pref(a, b, kd, rev);
}

static void msort_intstr_full(IntStrKey *dst, IntStrKey *src, i64 n, const u64 *kd, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(IntStrKey));
        for (i64 i = 1; i < n; i++) {
            IntStrKey x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_intstr_full(&x, &dst[j - 1], kd, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_intstr_full(src, dst, m, kd, rev);
    msort_intstr_full(src + m, dst + m, n - m, kd, rev);
    if (!lt_intstr_full(&src[m], &src[m - 1], kd, rev)) {
        memcpy(dst, src, (size_t)n * sizeof(IntStrKey));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_intstr_full(&src[j], &src[i], kd, rev)) dst[k++] = src[j++];
        else dst[k++] = src[i++];
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(IntStrKey));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(IntStrKey));
}

static void msort_intstr_pref(IntStrKey *dst, IntStrKey *src, i64 n, const u64 *kd, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(IntStrKey));
        for (i64 i = 1; i < n; i++) {
            IntStrKey x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_intstr_pref(&x, &dst[j - 1], kd, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_intstr_pref(src, dst, m, kd, rev);
    msort_intstr_pref(src + m, dst + m, n - m, kd, rev);
    if (!lt_intstr_pref(&src[m], &src[m - 1], kd, rev)) {
        memcpy(dst, src, (size_t)n * sizeof(IntStrKey));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_intstr_pref(&src[j], &src[i], kd, rev)) dst[k++] = src[j++];
        else dst[k++] = src[i++];
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(IntStrKey));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(IntStrKey));
}

static void sort_intstr_group(IntStrKey *cur, IntStrKey *alt, i64 n, const u64 *kd, i64 rev) {
    if (n <= 24) {
        for (i64 i = 1; i < n; i++) {
            IntStrKey x = cur[i];
            i64 j = i;
            for (; j > 0 && lt_intstr_pref(&x, &cur[j - 1], kd, rev); j--) cur[j] = cur[j - 1];
            cur[j] = x;
        }
        return;
    }
    if (n < 256) {
        memcpy(alt, cur, (size_t)n * sizeof(IntStrKey));
        msort_intstr_pref(cur, alt, n, kd, rev);
        return;
    }
    u32 cnt[8][256];
    memset(cnt, 0, sizeof cnt);
    for (i64 i = 0; i < n; i++) {
        u64 p = cur[i].pref;
        for (int k = 0; k < 8; k++) cnt[k][(p >> (k * 8)) & 255]++;
    }
    IntStrKey *src = cur, *dst = alt;
    for (int k = 0; k < 8; k++) {
        u32 *c = cnt[k];
        int shift = k * 8;
        if (c[(src[0].pref >> shift) & 255] == (u32)n) continue;
        u32 sum = 0;
        for (int b = 0; b < 256; b++) {
            u32 t = c[b];
            c[b] = sum;
            sum += t;
        }
        for (i64 i = 0; i < n; i++) {
            IntStrKey e = src[i];
            dst[c[(e.pref >> shift) & 255]++] = e;
        }
        IntStrKey *sw = src;
        src = dst, dst = sw;
    }
    if (src != cur) memcpy(cur, src, (size_t)n * sizeof(IntStrKey));
    for (i64 lo = 0; lo < n;) {
        u64 p = cur[lo].pref;
        u32 sl0 = cur[lo].slen;
        bool need = (sl0 > 8);
        i64 hi = lo + 1;
        while (hi < n && cur[hi].pref == p) {
            if (cur[hi].slen != sl0) need = true;
            hi++;
        }
        if (need && hi - lo > 1) {
            i64 g = hi - lo;
            if (g <= 24) {
                for (i64 i = lo + 1; i < hi; i++) {
                    IntStrKey x = cur[i];
                    i64 j = i;
                    for (; j > lo && lt_intstr_pref(&x, &cur[j - 1], kd, rev); j--) cur[j] = cur[j - 1];
                    cur[j] = x;
                }
            } else {
                memcpy(alt + lo, cur + lo, (size_t)g * sizeof(IntStrKey));
                msort_intstr_pref(cur + lo, alt + lo, g, kd, rev);
            }
        }
        lo = hi;
    }
}

static void permute_list_intstr(List *l, const IntStrKey *ord, void *scratch) {
    i64 n = l->len;
    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data, *sv = (u64 *)scratch;
        memcpy(sv, ld, (size_t)n * 8);
        for (i64 i = 0; i < n; i++) ld[i] = sv[ord[i].idx];
    } else {
        u8 *ld = (u8 *)l->data, *sv = (u8 *)scratch;
        memcpy(sv, ld, (size_t)n);
        for (i64 i = 0; i < n; i++) ld[i] = sv[ord[i].idx];
    }
}

static void sort_by_intstr(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const u64 *kd = (const u64 *)keys->data;
    sort_skip = texts_shared(kd, 0, n, 1, 0, INT64_MAX);
    if (n <= 48) {
        IntStrKey a[48];
        u64 sv[48];
        for (i64 i = 0; i < n; i++) {
            const u64 *t = (const u64 *)kd[i];
            u64 k0 = t[0] ^ ((u64)1 << 63);
            Str *s = (Str *)t[1];
            u64 p = str_prefix8(s);
            a[i].u0 = rev ? ~k0 : k0;
            a[i].pref = rev ? ~p : p;
            a[i].idx = (u32)i;
            a[i].slen = short_len(s);
        }
        for (i64 i = 1; i < n; i++) {
            IntStrKey x = a[i];
            i64 j = i;
            for (; j > 0 && lt_intstr_full(&x, &a[j - 1], kd, rev); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        permute_list_intstr(l, a, sv);
        return;
    }

    SCRATCH(room, (u64)n * 2 * sizeof(IntStrKey));
    IntStrKey *buf = room.p;
    IntStrKey *cur = buf, *alt = buf + n;

    if (n < 256) {
        for (i64 i = 0; i < n; i++) {
            const u64 *t = (const u64 *)kd[i];
            u64 k0 = t[0] ^ ((u64)1 << 63);
            Str *s = (Str *)t[1];
            u64 p = str_prefix8(s);
            cur[i].u0 = rev ? ~k0 : k0;
            cur[i].pref = rev ? ~p : p;
            cur[i].idx = (u32)i;
            cur[i].slen = short_len(s);
        }
        memcpy(alt, cur, (size_t)n * sizeof(IntStrKey));
        msort_intstr_full(cur, alt, n, kd, rev);
        permute_list_intstr(l, cur, alt);
        return;
    }

    // Unpack once, computing min/max of k0 to skip constant high bytes.
    i64 mn = (i64)((const u64 *)kd[0])[0], mx = mn;
    for (i64 i = 0; i < n; i++) {
        const u64 *t = (const u64 *)kd[i];
        i64 k0 = (i64)t[0];
        if (k0 < mn) mn = k0;
        if (k0 > mx) mx = k0;
        Str *s = (Str *)t[1];
        u64 p = str_prefix8(s);
        cur[i].u0 = (u64)k0;
        cur[i].pref = rev ? ~p : p;
        cur[i].idx = (u32)i;
        cur[i].slen = short_len(s);
    }

    u64 range = (u64)mx - (u64)mn;
    if (range != 0) {
        int npass = 0;
        for (u64 r = range; r; r >>= 8) npass++;
        u32 cnt[8][256];
        memset(cnt, 0, (size_t)npass * 256 * sizeof(u32));
        if (!rev) {
            for (i64 i = 0; i < n; i++) {
                u64 u = cur[i].u0 - (u64)mn;
                cur[i].u0 = u;
                for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
            }
        } else {
            for (i64 i = 0; i < n; i++) {
                u64 u = (u64)mx - cur[i].u0;
                cur[i].u0 = u;
                for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
            }
        }
        for (int p = 0; p < npass; p++) {
            u32 *c = cnt[p];
            int shift = p * 8;
            if (c[(cur[0].u0 >> shift) & 255] == (u32)n) continue;
            u32 sum = 0;
            for (int b = 0; b < 256; b++) {
                u32 t = c[b];
                c[b] = sum;
                sum += t;
            }
            for (i64 i = 0; i < n; i++) {
                IntStrKey e = cur[i];
                alt[c[(e.u0 >> shift) & 255]++] = e;
            }
            IntStrKey *sw = cur;
            cur = alt, alt = sw;
        }
    }

    // Stably sort each equal-u0 group on the string field (fits in L2 cache for grouped keys!).
    for (i64 lo = 0; lo < n;) {
        u64 u = cur[lo].u0;
        i64 hi = lo + 1;
        while (hi < n && cur[hi].u0 == u) hi++;
        if (hi - lo > 1) sort_intstr_group(cur + lo, alt + lo, hi - lo, kd, rev);
        lo = hi;
    }

    permute_list_intstr(l, cur, alt);
}

// --- K_BOOL sortByKeys (1-pass O(n) stable partition) ---

static void sort_by_bool(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const u8 *kd = (const u8 *)keys->data;
    i64 zeros = 0;
    for (i64 i = 0; i < n; i++) zeros += (kd[i] == 0);
    if (zeros == 0 || zeros == n) return;
    i64 p0 = rev ? (n - zeros) : 0;
    i64 p1 = rev ? 0 : zeros;
    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data;
        SCRATCH(room, (u64)n * 8);
        u64 *tmp = room.p;
        for (i64 i = 0; i < n; i++) tmp[kd[i] ? p1++ : p0++] = ld[i];
        memcpy(ld, tmp, (size_t)n * 8);
    } else {
        u8 *ld = (u8 *)l->data;
        SCRATCH(room, (u64)n);
        u8 *tmp = room.p;
        for (i64 i = 0; i < n; i++) tmp[kd[i] ? p1++ : p0++] = ld[i];
        memcpy(ld, tmp, (size_t)n);
    }
}

// --- Generic sortByKeys ---

static inline bool lt_gen(u64 a, u64 b, Desc *kd, i64 rev) {
    i64 c = rev ? rt_cmp(kd, b, a) : rt_cmp(kd, a, b);
    return c < 0;
}

// few: so many are sorted by insertion, which needs more comparisons but fewer copies than a merge
static void msort_gen(KV64 *dst, KV64 *src, i64 n, Desc *kd, i64 rev, i64 few) {
    if (n <= few) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(KV64));
        for (i64 i = 1; i < n; i++) {
            KV64 x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_gen(x.k, dst[j - 1].k, kd, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_gen(src, dst, m, kd, rev, few);
    msort_gen(src + m, dst + m, n - m, kd, rev, few);
    if (!lt_gen(src[m].k, src[m - 1].k, kd, rev)) {
        memcpy(dst, src, (size_t)n * sizeof(KV64));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_gen(src[j].k, src[i].k, kd, rev)) {
            __asm__ volatile(""); // a jump, not a select: behind it the next two are loaded and compared before this answer is certain
            dst[k++] = src[j++];
        } else {
            dst[k++] = src[i++];
        }
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(KV64));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(KV64));
}

// --- tuples of int, bool, float and str ---
//
// Such a key is read as a row of numbers that keep its order: an int gives one (with its sign turned), a float one, a text
// one for every 7 bytes, with how many bytes were left there in its last byte (8 for 8 or more, so the next number belongs to
// the same text; fewer: to the next column). Every element carries the next number of its key, the 32 upper bits of the one
// after it, and its place, which decides between equal ones: so every step is stable. The elements are sorted by these, and
// groups that are still equal go on behind them. For reverse=true the numbers are turned around.
// A group that is not told apart after a few rounds is left to msort_gen.

typedef struct Cols {
    const u64 *keys;
    Desc *kd;
    u64 turn;     // all ones for reverse=true
    i64 begin[2]; // of the first two columns, if they are texts: so many bytes all of them share, of the second 64 at most
} Cols;

typedef struct ColPos { i64 col, from; } ColPos; // where in the key a number is read

static inline u64 col_text(const Str *s, i64 from) {
    i64 left = s->len - from;
    const u8 *p = s->p + from;
    if (left >= 8) {
        u64 w;
        memcpy(&w, p, 8);
        return (__builtin_bswap64(w) & ~(u64)255) | 8;
    }
    u64 w = 0;
    if (left >= 4) {
        u32 a, b;
        memcpy(&a, p, 4), memcpy(&b, p + left - 4, 4);
        w = (u64)__builtin_bswap32(a) << 32 | (u64)__builtin_bswap32(b) << (8 * (8 - left));
    } else if (left > 0) {
        w = (u64)p[0] << 56 | (u64)p[left >> 1] << (56 - 8 * (left >> 1)) | (u64)p[left - 1] << (56 - 8 * (left - 1));
    }
    return w | (u64)left;
}

static inline u64 col_number(const Cols *c, u64 at, ColPos p) {
    if (p.col >= c->kd->n) return 0;
    u64 w = ((const u64 *)c->keys[at])[p.col];
    i64 kind = c->kd->args[p.col]->kind;
    return kind == K_STR ? col_text((const Str *)w, p.from) : (u64)(kind == K_FLOAT ? float_order(w) : (i64)w) ^ (u64)1 << 63;
}

static inline ColPos col_after(const Cols *c, ColPos p, u64 k) { // k: the number there, not turned
    if (p.col < c->kd->n && c->kd->args[p.col]->kind == K_STR && (k & 255) == 8) return (ColPos){p.col, p.from + 7};
    return (ColPos){p.col + 1, p.col == 0 ? c->begin[1] : 0};
}

static inline bool col_less(const ColKey *a, const ColKey *b) {
    return ((unsigned __int128)a->k << 64 | a->low) < ((unsigned __int128)b->k << 64 | b->low);
}

static void cols_merge(ColKey *dst, ColKey *src, i64 n) { // the same elements stand in both
    if (n <= 16) {
        for (i64 i = 1; i < n; i++) {
            ColKey x = dst[i];
            i64 j = i;
            for (; j > 0 && col_less(&x, &dst[j - 1]); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    cols_merge(src, dst, m);
    cols_merge(src + m, dst + m, n - m);
    if (!col_less(&src[m], &src[m - 1])) {
        memcpy(dst, src, (u64)n * sizeof(ColKey));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        bool r = col_less(&src[j], &src[i]);
        dst[k++] = src[r ? j : i];
        j += r, i += !r;
    }
    if (i < m) memcpy(dst + k, src + i, (u64)(m - i) * sizeof(ColKey));
    else memcpy(dst + k, src + j, (u64)(n - j) * sizeof(ColKey));
}

// ColSpan says how the numbers of a group differ: base is subtracted first, bytes are those that differ then.
typedef struct ColSpan { u64 base, bytes; int n; } ColSpan;

static ColSpan col_span(u64 low, u64 high, u64 diff) {
    ColSpan r = {0, 0, 0}, s = {low, 0, 0};
    for (int i = 0; i < 64; i += 8) {
        if (diff >> i & 255) r.bytes |= (u64)1 << i, r.n++;
        if ((high - low) >> i) s.bytes |= (u64)1 << i, s.n++;
    }
    return s.n < r.n ? s : r; // -2, -1, 0 and 1 differ in every byte, but not when -2 is subtracted
}

static ColKey *cols_radix(ColKey *from, ColKey *to, i64 n, ColSpan d, bool upper) { // the last byte first
    u32 count[8][256];
    int at[8], m = 0;
    for (int s = 0; s < 64; s += 8)
        if (d.bytes >> s & 1) memset(count[m], 0, sizeof count[m]), at[m++] = s;
#define NUMBER(e) ((upper ? (e).k : (e).low >> 32) - d.base)
    for (i64 i = 0; i < n; i++) {
        u64 x = NUMBER(from[i]);
        for (int p = 0; p < m; p++) count[p][x >> at[p] & 255]++;
    }
    for (int p = 0; p < m; p++) {
        u32 *c = count[p], sum = 0;
        for (int b = 0; b < 256; b++) {
            u32 x = c[b];
            c[b] = sum, sum += x;
        }
        for (i64 i = 0; i < n; i++) to[c[NUMBER(from[i]) >> at[p] & 255]++] = from[i];
        ColKey *x = from;
        from = to, to = x;
    }
#undef NUMBER
    return from;
}

// cols_order sorts a[0..n).
static void cols_order(ColKey *a, ColKey *room, i64 n) {
    if (n < 64) {
        if (n > 16) memcpy(room, a, (u64)n * sizeof(ColKey));
        cols_merge(a, room, n);
        return;
    }
    u64 k0 = a[0].k, n0 = a[0].low >> 32, kd = 0, nd = 0, kl = k0, kh = k0, nl = n0, nh = n0;
    i64 down = 0;
    for (i64 i = 1; i < n; i++) {
        u64 k = a[i].k, next = a[i].low >> 32;
        kd |= k ^ k0, nd |= next ^ n0;
        kl = k < kl ? k : kl, kh = k > kh ? k : kh, nl = next < nl ? next : nl, nh = next > nh ? next : nh;
        down += col_less(&a[i], &a[i - 1]);
    }
    if (down == 0) return;
    ColSpan first = col_span(kl, kh, kd), second = col_span(nl, nh, nd);
    bool both = first.n == 0 || first.n + second.n <= 5;
    if (n < 24 * (first.n ? first.n : second.n) || (64 - __builtin_clzll(down)) * 2 <= first.n + second.n) { // as in few_runs
        memcpy(room, a, (u64)n * sizeof(ColKey));
        cols_merge(a, room, n);
        return;
    }
    ColKey *r = both ? cols_radix(a, room, n, second, false) : a;
    r = cols_radix(r, r == a ? room : a, n, first, true);
    if (r != a) memcpy(a, r, (u64)n * sizeof(ColKey));
    if (both || second.n == 0) return;
    for (i64 lo = 0, hi; lo < n; lo = hi) {
        for (hi = lo + 1; hi < n && a[hi].k == a[lo].k;) hi++;
        if (hi - lo > 1) cols_order(a + lo, room, hi - lo);
    }
}

// cols_sort sorts a[0..n), whose keys are equal before p.
static void cols_sort(const Cols *c, ColKey *a, ColKey *room, i64 n, ColPos p, i64 rounds) {
    if (rounds == 0 || n <= 4) {
        KV64 *kv = (KV64 *)a, *tmp = (KV64 *)room;
        for (i64 i = 0; i < n; i++) {
            u64 at = (u32)a[i].low;
            kv[i] = tmp[i] = (KV64){c->keys[at], at};
        }
        msort_gen(kv, tmp, n, c->kd, c->turn != 0, 3); // to compare is dear here: the texts are the same for long
        for (i64 i = 0; i < n; i++) a[i] = (ColKey){kv[i].v, 0};
        return;
    }
    u64 *next = (u64 *)room, low = ~(u64)0, high = 0;
    for (i64 i = 0; i < n; i++) {
        u64 at = (u32)a[i].low, k = col_number(c, at, p), x = col_number(c, at, col_after(c, p, k));
        a[i].k = k ^ c->turn, next[i] = x;
        low = x < low ? x : low, high = x > high ? x : high;
    }
    int shift = (high - low) >> 32 ? 32 - __builtin_clzll(high - low) : 0;
    for (i64 i = 0; i < n; i++) a[i].low = (u64)(u32)((next[i] - low) >> shift ^ c->turn) << 32 | (u32)a[i].low;
    cols_order(a, room, n);
    for (i64 lo = 0, hi; lo < n; lo = hi) {
        for (hi = lo + 1; hi < n && a[hi].k == a[lo].k && a[hi].low >> 32 == a[lo].low >> 32;) hi++;
        if (hi - lo < 2) continue;
        ColPos q = col_after(c, p, a[lo].k ^ c->turn);
        if (shift == 0) q = col_after(c, q, (u64)(u32)(a[lo].low >> 32 ^ c->turn) + low); // else it goes on with the whole of that number
        if (q.col >= c->kd->n) continue;
        i64 left = rounds - 1;
        if (c->kd->args[q.col]->kind == K_STR && hi - lo > 4) { // only here, where the text is needed: it may be long
            i64 from = q.from;
            q.from = texts_shared(c->keys, a + lo, hi - lo, q.col, from, INT64_MAX);
            if (q.col == p.col && q.from < from + 8 && hi - lo > n / 4) left = 0; // so it would go on for every few bytes
        }
        cols_sort(c, a + lo, room, hi - lo, q, left);
    }
}

typedef struct Int2Key { u64 b, a, v; } Int2Key;

static void sort_few_int2(List *l, const u64 *keys, i64 rev) { // short lists of two ints
    i64 n = l->len;
    Int2Key a[48];
    u64 turn = rev ? ~((u64)1 << 63) : (u64)1 << 63;
    for (i64 i = 0; i < n; i++) {
        const u64 *t = (const u64 *)keys[i];
        Int2Key x = {t[1] ^ turn, t[0] ^ turn, list_get(l, i)};
        i64 j = i;
        for (; j > 0 && ((unsigned __int128)x.a << 64 | x.b) < ((unsigned __int128)a[j - 1].a << 64 | a[j - 1].b); j--) a[j] = a[j - 1];
        a[j] = x;
    }
    for (i64 i = 0; i < n; i++) list_set(l, i, a[i].v);
}

// sort_by_cols sorts l by such keys, or returns false: the keys are others, or the list is short.
bool sort_by_cols(List *l, List *keys, Desc *kd, i64 rev) {
    i64 n = l->len;
    if (kd->kind != K_TUPLE || n <= 16 || n > 0x7fffffff) return false;
    for (i64 i = 0; i < kd->n; i++) {
        i64 k = kd->args[i]->kind;
        if (k != K_INT && k != K_BOOL && k != K_FLOAT && k != K_STR) return false;
    }
    Cols c = {(const u64 *)keys->data, kd, rev ? ~(u64)0 : 0, {0}};
    ColKey few[128];
    Scratch mem __attribute__((cleanup(scratch_end))) = {0, 0};
    ColKey *a = few;
    if (n > 64) mem.size = (u64)n * 2 * sizeof(ColKey), a = mem.p = rt_alloc(mem.size, ATOMIC);
    ColKey *room = a + n;
    for (i64 i = 0; i < n; i++) a[i].low = (u64)i;
    if (kd->args[0]->kind == K_STR) c.begin[0] = texts_shared(c.keys, 0, n, 0, 0, INT64_MAX);
    if (kd->n > 1 && kd->args[1]->kind == K_STR) c.begin[1] = texts_shared(c.keys, 0, n, 1, 0, 64);
    cols_sort(&c, a, room, n, (ColPos){0, c.begin[0]}, kd->n + 3);
    if (l->esz == 8) {
        u64 *d = (u64 *)l->data, *old = (u64 *)room;
        memcpy(old, d, (u64)n * 8);
        for (i64 i = 0; i < n; i++) d[i] = old[(u32)a[i].low];
    } else {
        u8 *d = (u8 *)l->data, *old = (u8 *)room;
        memcpy(old, d, (u64)n);
        for (i64 i = 0; i < n; i++) d[i] = old[(u32)a[i].low];
    }
    return true;
}

// Moves the element at j down to p, those between them up.
static void put_in(List *l, i64 p, i64 j) {
    u64 x = list_get(l, j), size = (u64)l->esz;
    memmove((u8 *)l->data + (u64)(p + 1) * size, (u8 *)l->data + (u64)p * size, (u64)(j - p) * size);
    list_set(l, p, x);
}

// Whether the keys go one way from the first to the last, but for a few at the end: then l is sorted now, and the keys may have
// moved with it. Rows lie in the order in which they came, and what most programs ask for is that order or the newest first; others
// append to a sorted list and sort it again. n > 16. Keys in no order are found out after a few of them.
static bool one_way(List *l, List *keys, Desc *kd, i64 rev) {
    enum { FEW = 8 };
    u64 *k = (u64 *)keys->data;
    i64 n = l->len, way = 0, i, step = n / 8;
    bool ties = false;
    for (i = step; n >= 64 && i < n - FEW; i += step) { // two sorted lists behind each other, or a long rest: not all are looked at for nothing
        i64 c = rt_cmp(kd, k[i - step], k[i]);
        if (c == 0) continue;
        c = c > 0 ? 1 : -1;
        if (way == 0) way = c;
        else if (way != c) return false;
    }
    // From the end of it to the beginning: a long rest that was appended is found out at once.
    for (i = n - FEW - 1; i > 0; i--) {
        i64 c = rt_cmp(kd, k[i - 1], k[i]);
        if (c == 0) {
            ties = true;
            continue;
        }
        c = c > 0 ? 1 : -1;
        if (way == 0) way = c;
        else if (way != c) return false;
    }
    for (i = n - FEW; i < n; i++) {
        i64 c = rt_cmp(kd, k[i - 1], k[i]);
        if (c == 0) {
            ties = true;
            continue;
        }
        c = c > 0 ? 1 : -1;
        if (way == 0) way = c;
        else if (way != c) break;
    }
    if (way == (rev ? -1 : 1)) {
        turn_all(l, k, i, kd, ties);
        if (i < n && keys != l) turn_all(keys, k, i, kd, false); // equal ones need no order among the keys
    }
    for (; i < n; i++) { // behind those that are equal to it
        i64 lo = 0, hi = i;
        while (lo < hi) {
            i64 m = (lo + hi) / 2;
            if (lt_gen(k[i], k[m], kd, rev)) hi = m;
            else lo = m + 1;
        }
        put_in(l, lo, i);
        if (keys != l) put_in(keys, lo, i);
    }
    return true;
}

void sortByKeys(List *l, List *keys, Desc *kd, i64 rev) {
    i64 n = l->len;
    if (n != keys->len) failc("the list was changed while the keys to sort it were calculated");
    if (n < 2) return;
    if (l->esz > 8 || keys->esz > 8) {
        flat_sort(l, keys, kd, rev);
        return;
    }
    if (kd->kind == K_INT || kd->kind == K_FLOAT) {
        u64 *k = (u64 *)keys->data; // never the list itself: sortList has its own way for these
        for (i64 i = 0; kd->kind == K_FLOAT && i < n; i++) k[i] = (u64)float_order(k[i]);
        sort_by_int(l, keys, rev);
    } else if (n > 16 && keys->esz == 8 && one_way(l, keys, kd, rev)) {
        // done
    } else if (kd->kind == K_STR && n <= 0x7fffffff) {
        sort_by_str(l, keys, rev);
    } else if (kd->kind == K_BOOL && keys->esz == 1) {
        sort_by_bool(l, keys, rev);
    } else if (kd->kind == K_TUPLE && kd->n == 2 && kd->args[0]->kind == K_INT && kd->args[1]->kind == K_STR && n <= 0x7fffffff) {
        sort_by_intstr(l, keys, rev); // a little faster than sort_by_cols: a count and a name are the most frequent key
    } else if (kd->kind == K_TUPLE && kd->n == 2 && kd->args[0]->kind == K_INT && kd->args[1]->kind == K_INT && n <= 48) {
        sort_few_int2(l, (const u64 *)keys->data, rev);
    } else if (sort_by_cols(l, keys, kd, rev)) {
        // done
    } else if (n <= 64) {
        KV64 a[64];
        for (i64 i = 0; i < n; i++) a[i].k = list_get(keys, i), a[i].v = list_get(l, i);
        for (i64 i = 1; i < n; i++) {
            KV64 x = a[i];
            i64 j = i;
            for (; j > 0 && lt_gen(x.k, a[j - 1].k, kd, rev); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        for (i64 i = 0; i < n; i++) list_set(l, i, a[i].v);
    } else {
        SCRATCH(room, (u64)n * 2 * sizeof(KV64));
        KV64 *buf = room.p;
        KV64 *a = buf, *tmp = buf + n;
        for (i64 i = 0; i < n; i++) a[i].k = list_get(keys, i), a[i].v = list_get(l, i);
        memcpy(tmp, a, (size_t)n * sizeof(KV64));
        msort_gen(a, tmp, n, kd, rev, 24);
        if (l->esz == 8) {
            u64 *ld = (u64 *)l->data;
            for (i64 i = 0; i < n; i++) ld[i] = a[i].v;
        } else {
            u8 *ld = (u8 *)l->data;
            for (i64 i = 0; i < n; i++) ld[i] = (u8)a[i].v;
        }
    }
    // Keep l and keys rooted on stack/registers across ATOMIC scratch allocations.
    __asm__ volatile("" :: "r"(l), "r"(keys));
    if (keys != l && keys->cap) { // the list of the keys was made for this sort only
        rt_free(keys->data, (u64)keys->cap * (u64)keys->esz);
        keys->data = 0, keys->len = keys->cap = 0;
    }
}

// bestByKeys returns the index of the first smallest (sign -1) or largest (sign 1) key, or -1 for no keys.
i64 bestByKeys(List *keys, i64 sign, Desc *kd) {
    i64 n = keys->len;
    if (n == 0) return -1;
    i64 best = 0;
    if (kd->kind == K_INT) {
        const i64 *a = (const i64 *)keys->data;
        i64 bv = a[0];
        if (sign > 0) {
            for (i64 i = 1; i < n; i++)
                if (a[i] > bv) bv = a[i], best = i;
        } else {
            for (i64 i = 1; i < n; i++)
                if (a[i] < bv) bv = a[i], best = i;
        }
        return best;
    }
    if (kd->kind == K_FLOAT) {
        const f64 *a = (const f64 *)keys->data;
        f64 bv = a[0];
        for (i64 i = 1; i < n; i++)
            if (cmp_float(a[i], bv) * sign > 0) bv = a[i], best = i;
        return best;
    }
    u64 bv = list_get(keys, 0);
    for (i64 i = 1; i < n; i++) {
        u64 v = list_get(keys, i);
        if (rt_cmp(kd, v, bv) * sign > 0) bv = v, best = i;
    }
    return best;
}
