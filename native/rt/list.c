// Lists, as in runtime/rt.go. Elements are 8-byte words, or single bytes in a list of bool.
#include "desc.h"
#include "strings.h"

_Noreturn void badIndex(i64 i, i64 n);
i64 iadd(i64 a, i64 b);

void *rt_box(u64 word) {
    u64 *p = rt_alloc(8, SCAN);
    *p = word;
    return p;
}

List *list_new(i64 len, i64 esz, int kind) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->len = l->cap = len, l->esz = esz, l->kind = kind;
    if (len > 0) l->data = rt_alloc(len * esz, kind);
    return l;
}

static void grow(List *l, i64 need) {
    if (need <= l->cap) return;
    i64 cap = l->cap < 8 ? 8 : l->cap * 2;
    if (cap < need) cap = need;
    void *d = rt_alloc(cap * l->esz, l->kind);
    if (l->len > 0) memcpy(d, l->data, l->len * l->esz);
    l->data = d, l->cap = cap;
}

void list_push(List *l, u64 w) {
    if (l->len == l->cap) grow(l, l->len + 1);
    list_set(l, l->len++, w);
}

void list_extend(List *l, List *m) {
    i64 n = m->len; // m may be l itself
    grow(l, l->len + n);
    memmove((u8 *)l->data + l->len * l->esz, m->data, n * l->esz);
    l->len += n;
}

List *list_copy(List *l) {
    List *r = list_new(l->len, l->esz, l->kind);
    if (l->len > 0) memcpy(r->data, l->data, l->len * l->esz);
    return r;
}

void list_reverse(List *l) {
    for (i64 i = 0, j = l->len - 1; i < j; i++, j--) {
        u64 t = list_get(l, i);
        list_set(l, i, list_get(l, j));
        list_set(l, j, t);
    }
}

void list_clear(List *l) { l->len = l->cap = 0, l->data = 0; }

void list_insert(List *l, i64 i, u64 x) {
    if (i < 0) {
        i += l->len;
        if (i < 0) i = 0;
    }
    if (i > l->len) i = l->len;
    grow(l, l->len + 1);
    u8 *d = l->data;
    memmove(d + (i + 1) * l->esz, d + i * l->esz, (l->len - i) * l->esz);
    l->len++;
    list_set(l, i, x);
}

u64 list_pop(List *l) {
    if (l->len == 0) failc("pop from an empty list");
    u64 x = list_get(l, l->len - 1);
    list_set(l, l->len - 1, 0);
    l->len--;
    return x;
}

u64 list_popFront(List *l) {
    if (l->len == 0) failc("pop from an empty list");
    u64 x = list_get(l, 0);
    list_set(l, 0, 0);
    l->data = (u8 *)l->data + l->esz, l->len--, l->cap--;
    return x;
}

static void delete_at(List *l, i64 i) {
    u8 *d = l->data;
    memmove(d + i * l->esz, d + (i + 1) * l->esz, (l->len - i - 1) * l->esz);
    list_set(l, l->len - 1, 0);
    l->len--;
}

u64 list_popAt(List *l, i64 i) {
    if (i < 0 || i >= l->len) failf("pop position %d out of range for a list of %d", i, l->len);
    u64 x = list_get(l, i);
    delete_at(l, i);
    return x;
}

i64 listFind(List *l, u64 x, Desc *d) {
    for (i64 i = 0; i < l->len; i++)
        if (rt_eq(d, list_get(l, i), x)) return i;
    return -1;
}

i64 listHas(List *l, u64 x, Desc *d) { return listFind(l, x, d) >= 0; }

i64 listIndex(List *l, u64 x, Desc *d) {
    i64 i = listFind(l, x, d);
    if (i < 0) failc("the value is not in the list");
    return i;
}

void listRemove(List *l, u64 x, Desc *d) { delete_at(l, listIndex(l, x, d)); }

i64 listCount(List *l, u64 x, Desc *d) {
    i64 n = 0;
    for (i64 i = 0; i < l->len; i++) n += rt_eq(d, list_get(l, i), x) != 0;
    return n;
}

List *listConcat(List *a, List *b) {
    List *r = list_new(a->len + b->len, a->esz, a->kind);
    if (a->len > 0) memcpy(r->data, a->data, a->len * a->esz);
    if (b->len > 0) memcpy((u8 *)r->data + a->len * a->esz, b->data, b->len * a->esz);
    return r;
}

List *listRepeat(List *a, i64 n) {
    if (n < 0) n = 0;
    if (a->len != 0 && n > ((i64)1 << 40) / a->len) failc("out of memory");
    List *r = list_new(a->len * n, a->esz, a->kind);
    if (a->len == 1) {
        u64 x = list_get(a, 0);
        if (a->esz == 1) memset(r->data, (int)x, n);
        else if (x != 0)
            for (i64 i = 0; i < n; i++) ((u64 *)r->data)[i] = x;
        return r;
    }
    for (i64 i = 0; i < n; i++) memcpy((u8 *)r->data + i * a->len * a->esz, a->data, a->len * a->esz);
    return r;
}

List *listSlice(List *l, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    i64 lo, hi;
    rt_bounds(l->len, a, ka, b, kb, step, &lo, &hi);
    if (step == 1) {
        if (hi <= lo) return list_new(0, l->esz, l->kind);
        List *r = list_new(hi - lo, l->esz, l->kind);
        memcpy(r->data, (u8 *)l->data + lo * l->esz, (hi - lo) * l->esz);
        return r;
    }
    List *r = list_new(0, l->esz, l->kind);
    for (i64 i = lo; (step > 0 && i < hi) || (step < 0 && i > hi); i += step) list_push(r, list_get(l, i));
    return r;
}

// rangeCount is how many numbers range(lo, hi, step) has (rt.go's rangeOf): counting them ends it also
// next to the largest and the smallest int.
u64 rangeCount(i64 lo, i64 hi, i64 step) {
    if (step > 0 && lo < hi) return ((u64)hi - (u64)lo - 1) / (u64)step + 1;
    if (step < 0 && lo > hi) return ((u64)lo - (u64)hi - 1) / (0 - (u64)step) + 1;
    if (step == 0) failc("the step of range cannot be 0");
    return 0;
}

List *rangeList(i64 lo, i64 hi, i64 step) {
    u64 n = rangeCount(lo, hi, step);
    List *l = list_new(0, 8, ATOMIC);
    for (i64 v = lo; n > 0; v = (i64)((u64)v + (u64)step), n--) list_push(l, (u64)v);
    return l;
}

static u64 *tuple(i64 n, int kind) { return rt_alloc(8 * n, kind); }

List *enumerate(List *l, i64 start) {
    List *r = list_new(l->len, 8, SCAN);
    for (i64 i = 0; i < l->len; i++) {
        u64 *t = tuple(2, l->kind);
        t[0] = (u64)i + (u64)start, t[1] = list_get(l, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *zip2(List *a, List *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    List *r = list_new(n, 8, SCAN);
    for (i64 i = 0; i < n; i++) {
        u64 *t = tuple(2, a->kind && b->kind);
        t[0] = list_get(a, i), t[1] = list_get(b, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *zip3(List *a, List *b, List *c) {
    i64 n = a->len < b->len ? a->len : b->len;
    if (c->len < n) n = c->len;
    List *r = list_new(n, 8, SCAN);
    for (i64 i = 0; i < n; i++) {
        u64 *t = tuple(3, a->kind && b->kind && c->kind);
        t[0] = list_get(a, i), t[1] = list_get(b, i), t[2] = list_get(c, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *reversed(List *l) {
    List *r = list_copy(l);
    list_reverse(r);
    return r;
}

// A stable merge sort. With a consistent order every stable sort gives the same result as Go's.
static void merge_sort(u64 *a, u64 *tmp, i64 n, Desc *d, i64 rev) {
    if (n < 2) return;
    if (n <= 8) {
        for (i64 i = 1; i < n; i++) {
            u64 x = a[i];
            i64 j = i;
            for (; j > 0 && (rev ? rt_cmp(d, x, a[j - 1]) > 0 : rt_cmp(d, x, a[j - 1]) < 0); j--) a[j] = a[j - 1];
            a[j] = x;
        }
        return;
    }
    i64 m = n / 2;
    merge_sort(a, tmp, m, d, rev);
    merge_sort(a + m, tmp, n - m, d, rev);
    memcpy(tmp, a, m * 8);
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        i64 c = rev ? rt_cmp(d, tmp[i], a[j]) : rt_cmp(d, a[j], tmp[i]);
        if (rev ? c < 0 : c < 0) a[k++] = a[j++]; // the right one goes first only if it is strictly ahead
        else a[k++] = tmp[i++];
    }
    while (i < m) a[k++] = tmp[i++];
}

void sortList(List *l, Desc *d, i64 rev) {
    if (l->len < 2) return;
    if (l->esz == 1) { // bools: false first
        i64 t = 0;
        for (i64 i = 0; i < l->len; i++) t += ((u8 *)l->data)[i] != 0;
        i64 f = l->len - t;
        memset(l->data, rev ? 1 : 0, rev ? t : f);
        memset((u8 *)l->data + (rev ? t : f), rev ? 0 : 1, rev ? f : t);
        return;
    }
    merge_sort(l->data, rt_alloc(l->len * 4 + 8, l->kind), l->len, d, rev);
}

List *sorted(List *l, Desc *d, i64 rev) {
    List *r = list_copy(l);
    sortList(r, d, rev);
    return r;
}

// best returns the first smallest (sign -1) or largest (sign 1) element.
u64 best(List *l, i64 sign, Desc *d) {
    if (l->len == 0) failc("min or max of an empty list");
    u64 x = list_get(l, 0);
    for (i64 i = 1; i < l->len; i++) {
        u64 y = list_get(l, i);
        if (rt_cmp(d, y, x) * sign > 0) x = y;
    }
    return x;
}

u64 bestOr(List *l, i64 sign, Desc *d, u64 def) { return l->len == 0 ? def : best(l, sign, d); }

i64 sumInt(List *l) {
    i64 s = 0;
    for (i64 i = 0; i < l->len; i++) s = iadd(s, ((i64 *)l->data)[i]);
    return s;
}

// sumFloatFrom adds floats as Python's sum does: what each addition loses is collected and added at the end.
f64 sumFloatFrom(List *l, f64 s) {
    f64 lost = 0;
    for (i64 i = 0; i < l->len; i++) {
        f64 x = ((f64 *)l->data)[i], t = s + x;
        if (__builtin_fabs(s) >= __builtin_fabs(x)) lost += (s - t) + x;
        else lost += (x - t) + s;
        s = t;
    }
    if (lost != 0 && lost - lost == 0) s += lost; // not inf, not NaN
    return s;
}

f64 sumFloat(List *l) { return sumFloatFrom(l, 0); }

Big *sumBig(List *l) {
    Big *s = bigOf(0);
    for (i64 i = 0; i < l->len; i++) s = bigAdd(s, ((Big **)l->data)[i]);
    return s;
}

i64 anyOf(List *l) {
    for (i64 i = 0; i < l->len; i++)
        if (list_get(l, i)) return 1;
    return 0;
}

i64 allOf(List *l) {
    for (i64 i = 0; i < l->len; i++)
        if (!list_get(l, i)) return 0;
    return 1;
}

// --- priority queue ---

static void swap(List *l, i64 i, i64 j) {
    u64 t = list_get(l, i);
    list_set(l, i, list_get(l, j));
    list_set(l, j, t);
}

void heappush(List *h, u64 x, Desc *d) {
    list_push(h, x);
    for (i64 i = h->len - 1; i > 0;) {
        i64 p = (i - 1) / 2;
        if (rt_cmp(d, list_get(h, i), list_get(h, p)) >= 0) return;
        swap(h, i, p);
        i = p;
    }
}

static void sift_down(List *h, i64 i, Desc *d) {
    for (;;) {
        i64 k = 2 * i + 1;
        if (k >= h->len) return;
        if (k + 1 < h->len && rt_cmp(d, list_get(h, k + 1), list_get(h, k)) < 0) k++;
        if (rt_cmp(d, list_get(h, k), list_get(h, i)) >= 0) return;
        swap(h, i, k);
        i = k;
    }
}

u64 heappop(List *h, Desc *d) {
    if (h->len == 0) failc("heappop from an empty list");
    u64 x = list_get(h, 0);
    u64 last = list_pop(h);
    if (h->len > 0) {
        list_set(h, 0, last);
        sift_down(h, 0, d);
    }
    return x;
}

void heapify(List *h, Desc *d) {
    for (i64 i = h->len / 2 - 1; i >= 0; i--) sift_down(h, i, d);
}

void splitCheck(i64 have, i64 want) {
    if (have != want) failf("expected %d values, got %d", want, have);
}

_Noreturn void rt_bad_index(List *l, i64 i) { badIndex(i, l->len); }

i64 idiv(i64 a, i64 b);
i64 imod(i64 a, i64 b);

u64 *iDivMod(i64 a, i64 b) { // divmod: a tuple
    u64 *t = tuple(2, ATOMIC);
    t[0] = (u64)idiv(a, b), t[1] = (u64)imod(a, b);
    return t;
}

u64 *bigDivMod(Big *a, Big *b) {
    u64 *t = tuple(2, SCAN);
    t[0] = (u64)bigDiv(a, b), t[1] = (u64)bigMod(a, b);
    return t;
}
