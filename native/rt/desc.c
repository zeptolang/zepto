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

void buf_add(Buf *b, const u8 *p, i64 n) {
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

i64 rt_eq(Desc *d, u64 a, u64 b) {
    switch (d->kind) {
    case K_FLOAT:
        return bits_float(a) == bits_float(b);
    case K_STR:
        return strEq((Str *)a, (Str *)b);
    case K_BIG:
        return cmpBig((Big *)a, (Big *)b) == 0;
    case K_LIST: {
        List *x = (List *)a, *y = (List *)b;
        if (x->len != y->len) return 0;
        for (i64 i = 0; i < x->len; i++)
            if (!rt_eq(d->args[0], list_get(x, i), list_get(y, i))) return 0;
        return 1;
    }
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (!rt_eq(d->args[i], ((u64 *)a)[i], ((u64 *)b)[i])) return 0;
        return 1;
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
        u64 *x = (u64 *)a, *y = (u64 *)b;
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

static i64 cmp_float(f64 a, f64 b) { // as Go's cmp.Compare: NaN is below everything and equal to itself
    bool an = a != a, bn = b != b;
    if (an) return bn ? 0 : -1;
    if (bn) return 1;
    return a < b ? -1 : a > b;
}

i64 rt_cmp(Desc *d, u64 a, u64 b) {
    switch (d->kind) {
    case K_FLOAT:
        return cmp_float(bits_float(a), bits_float(b));
    case K_STR:
        return strCmp((Str *)a, (Str *)b);
    case K_BIG:
        return cmpBig((Big *)a, (Big *)b);
    case K_LIST: {
        List *x = (List *)a, *y = (List *)b;
        for (i64 i = 0; i < x->len && i < y->len; i++) {
            i64 c = rt_cmp(d->args[0], list_get(x, i), list_get(y, i));
            if (c != 0) return c;
        }
        return x->len < y->len ? -1 : x->len > y->len;
    }
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++) {
            i64 c = rt_cmp(d->args[i], ((u64 *)a)[i], ((u64 *)b)[i]);
            if (c != 0) return c;
        }
        return 0;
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
        u64 *x = (u64 *)v;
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
void sortList(List *l, Desc *d, i64 rev);

void sortByKeys(List *l, List *keys, Desc *kd, i64 rev) {
    // Sort the numbers 0..n-1 by key, stably, then put the elements in that order.
    i64 n = l->len;
    if (n < 2) return;
    u64 *pair = rt_alloc(n * 16, SCAN);
    for (i64 i = 0; i < n; i++) pair[2 * i] = list_get(keys, i), pair[2 * i + 1] = list_get(l, i);
    // insertion into a merge of pairs: reuse the comparison of rt_cmp on the keys
    u64 *tmp = rt_alloc(n * 16, SCAN);
    for (i64 width = 1; width < n; width *= 2) {
        for (i64 lo = 0; lo < n; lo += 2 * width) {
            i64 mid = lo + width < n ? lo + width : n, hi = lo + 2 * width < n ? lo + 2 * width : n;
            i64 i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                i64 c = rev ? rt_cmp(kd, pair[2 * i], pair[2 * j]) : rt_cmp(kd, pair[2 * j], pair[2 * i]);
                if (c < 0) tmp[2 * k] = pair[2 * j], tmp[2 * k + 1] = pair[2 * j + 1], j++, k++;
                else tmp[2 * k] = pair[2 * i], tmp[2 * k + 1] = pair[2 * i + 1], i++, k++;
            }
            for (; i < mid; i++, k++) tmp[2 * k] = pair[2 * i], tmp[2 * k + 1] = pair[2 * i + 1];
            for (; j < hi; j++, k++) tmp[2 * k] = pair[2 * j], tmp[2 * k + 1] = pair[2 * j + 1];
        }
        u64 *t = pair;
        pair = tmp, tmp = t;
    }
    for (i64 i = 0; i < n; i++) list_set(l, i, pair[2 * i + 1]);
}

// bestByKeys returns the index of the first smallest (sign -1) or largest (sign 1) key, or -1 for no keys.
i64 bestByKeys(List *keys, i64 sign, Desc *kd) {
    if (keys->len == 0) return -1;
    i64 best = 0;
    for (i64 i = 1; i < keys->len; i++)
        if (rt_cmp(kd, list_get(keys, i), list_get(keys, best)) * sign > 0) best = i;
    return best;
}
