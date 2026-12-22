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

// assertFail is a failed assert: the text of the statement, the message and both sides (runtime/test.go).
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

// Strings are sorted by the first 8 bytes in which they can differ: those behind sort_skip, the bytes that all of them
// share ("order-00017" and "order-00018"). Set by skip_shared at the start of a sort.
static i64 sort_skip;

static void skip_shared(const u64 *kd, i64 n, bool in_tuple) {
#define KEY_STR(i) ((const Str *)(in_tuple ? ((const u64 *)kd[i])[1] : kd[i]))
    const Str *f = KEY_STR(0);
    i64 k = f->len;
    for (i64 i = 1; i < n && k > 0; i++) {
        const Str *s = KEY_STR(i);
        if (s->len < k) k = s->len;
        i64 j = 0;
        while (j + 8 <= k && memcmp(s->p + j, f->p + j, 8) == 0) j += 8;
        while (j < k && s->p[j] == f->p[j]) j++;
        k = j;
    }
    sort_skip = k;
}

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
typedef struct { f64 k; u64 v; } KVF64;
typedef struct { u64 pref; u32 idx; u32 slen; } StrKey;
typedef struct { u64 u0; u64 pref; u32 idx; u32 slen; } IntStrKey;
typedef struct { u64 u0; u64 u1; u64 v; } Int2Key;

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

static void sort_by_int(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const i64 *kd = (const i64 *)keys->data;
    i64 mn = kd[0], mx = kd[0];
    bool ok = true;
    if (!rev) {
        for (i64 i = 1; i < n; i++) {
            i64 v = kd[i];
            if (v < kd[i - 1]) ok = false;
            if (v < mn) mn = v;
            if (v > mx) mx = v;
        }
    } else {
        for (i64 i = 1; i < n; i++) {
            i64 v = kd[i];
            if (v > kd[i - 1]) ok = false;
            if (v < mn) mn = v;
            if (v > mx) mx = v;
        }
    }
    if (ok || mn == mx) return;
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

    if (n < 256 || n > 0x7fffffff) {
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

// --- K_FLOAT sortByKeys ---

static inline bool lt_kvf64(f64 a, f64 b, i64 rev) {
    i64 c = cmp_float(a, b);
    return rev ? c > 0 : c < 0;
}

static void msort_kvf64(KVF64 *dst, KVF64 *src, i64 n, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(KVF64));
        for (i64 i = 1; i < n; i++) {
            KVF64 x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_kvf64(x.k, dst[j - 1].k, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_kvf64(src, dst, m, rev);
    msort_kvf64(src + m, dst + m, n - m, rev);
    if (!lt_kvf64(src[m].k, src[m - 1].k, rev)) {
        memcpy(dst, src, (size_t)n * sizeof(KVF64));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_kvf64(src[j].k, src[i].k, rev)) dst[k++] = src[j++];
        else dst[k++] = src[i++];
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(KVF64));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(KVF64));
}

static void sort_by_float(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const f64 *kd = (const f64 *)keys->data;
    if (n <= 64) {
        KVF64 a[64];
        for (i64 i = 0; i < n; i++) a[i].k = kd[i], a[i].v = list_get(l, i);
        for (i64 i = 1; i < n; i++) {
            KVF64 x = a[i];
            i64 j = i;
            for (; j > 0 && lt_kvf64(x.k, a[j - 1].k, rev); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        for (i64 i = 0; i < n; i++) list_set(l, i, a[i].v);
        return;
    }
    SCRATCH(room, (u64)n * 2 * sizeof(KVF64));
    KVF64 *buf = room.p;
    KVF64 *a = buf, *tmp = buf + n;
    for (i64 i = 0; i < n; i++) a[i].k = kd[i], a[i].v = list_get(l, i);
    memcpy(tmp, a, (size_t)n * sizeof(KVF64));
    msort_kvf64(a, tmp, n, rev);
    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = a[i].v;
    } else {
        u8 *ld = (u8 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = (u8)a[i].v;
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
    skip_shared((const u64 *)kd, n, false);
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
    skip_shared(kd, n, true);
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

// --- K_TUPLE (int, int) sortByKeys ---

static inline bool lt_int2(const Int2Key *a, const Int2Key *b) {
    return a->u0 != b->u0 ? a->u0 < b->u0 : a->u1 < b->u1;
}

static void msort_int2(Int2Key *dst, Int2Key *src, i64 n) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * sizeof(Int2Key));
        for (i64 i = 1; i < n; i++) {
            Int2Key x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_int2(&x, &dst[j - 1]); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_int2(src, dst, m);
    msort_int2(src + m, dst + m, n - m);
    if (!lt_int2(&src[m], &src[m - 1])) {
        memcpy(dst, src, (size_t)n * sizeof(Int2Key));
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        bool r = lt_int2(&src[j], &src[i]);
        dst[k++] = r ? src[j] : src[i];
        j += r;
        i += !r;
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * sizeof(Int2Key));
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * sizeof(Int2Key));
}

static void sort_by_int2(List *l, List *keys, i64 rev) {
    i64 n = l->len;
    const u64 *kd = (const u64 *)keys->data;
    if (n <= 48) {
        Int2Key a[48];
        for (i64 i = 0; i < n; i++) {
            const u64 *t = (const u64 *)kd[i];
            u64 u0 = t[0] ^ ((u64)1 << 63), u1 = t[1] ^ ((u64)1 << 63);
            a[i].u0 = rev ? ~u0 : u0;
            a[i].u1 = rev ? ~u1 : u1;
            a[i].v = list_get(l, i);
        }
        for (i64 i = 1; i < n; i++) {
            Int2Key x = a[i];
            i64 j = i;
            for (; j > 0 && lt_int2(&x, &a[j - 1]); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        for (i64 i = 0; i < n; i++) list_set(l, i, a[i].v);
        return;
    }
    SCRATCH(room, (u64)n * 2 * sizeof(Int2Key));
    Int2Key *buf = room.p;
    Int2Key *a = buf, *tmp = buf + n;
    for (i64 i = 0; i < n; i++) {
        const u64 *t = (const u64 *)kd[i];
        u64 u0 = t[0] ^ ((u64)1 << 63), u1 = t[1] ^ ((u64)1 << 63);
        a[i].u0 = rev ? ~u0 : u0;
        a[i].u1 = rev ? ~u1 : u1;
        a[i].v = list_get(l, i);
    }
    memcpy(tmp, a, (size_t)n * sizeof(Int2Key));
    msort_int2(a, tmp, n);
    if (l->esz == 8) {
        u64 *ld = (u64 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = a[i].v;
    } else {
        u8 *ld = (u8 *)l->data;
        for (i64 i = 0; i < n; i++) ld[i] = (u8)a[i].v;
    }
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

static void msort_gen(KV64 *dst, KV64 *src, i64 n, Desc *kd, i64 rev) {
    if (n <= 24) {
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
    msort_gen(src, dst, m, kd, rev);
    msort_gen(src + m, dst + m, n - m, kd, rev);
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

void sortByKeys(List *l, List *keys, Desc *kd, i64 rev) {
    i64 n = l->len;
    if (n != keys->len) failc("the list was changed while the keys to sort it were calculated");
    if (n < 2) return;
    if (kd->kind == K_INT) {
        sort_by_int(l, keys, rev);
    } else if (kd->kind == K_STR && n <= 0x7fffffff) {
        sort_by_str(l, keys, rev);
    } else if (kd->kind == K_FLOAT) {
        sort_by_float(l, keys, rev);
    } else if (kd->kind == K_BOOL && keys->esz == 1) {
        sort_by_bool(l, keys, rev);
    } else if (kd->kind == K_TUPLE && kd->n == 2 && kd->args[0]->kind == K_INT && kd->args[1]->kind == K_STR && n <= 0x7fffffff) {
        sort_by_intstr(l, keys, rev);
    } else if (kd->kind == K_TUPLE && kd->n == 2 && kd->args[0]->kind == K_INT && kd->args[1]->kind == K_INT) {
        sort_by_int2(l, keys, rev);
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
        msort_gen(a, tmp, n, kd, rev);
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
