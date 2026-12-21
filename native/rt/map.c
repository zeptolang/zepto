// Maps and sets, as in runtime/rt.go: they keep the order of insertion. The entries are an array in
// that order; a table of indices into it, found by hash, makes lookups fast. A set is a map without values.
#include "desc.h"
#include "strings.h"

Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);

typedef struct Entry {
    u64 k, v;
    u64 h; // the hash with the top bit set, or 0 for a removed entry
} Entry;

typedef struct Map {
    i64 count; // entries that are not removed
    i64 n, cap;
    Entry *es;
    i64 *idx; // entry number + 1, 0 for empty, -1 for removed
    i64 isize, used;
    Desc *kd;
    i64 kkind, vkind; // SCAN or ATOMIC, for the lists that keys() and values() make
} Map;

#define LIVE ((u64)1 << 63)

static u64 mix(u64 x) {
    x ^= x >> 33, x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33, x *= 0xc4ceb9fe1a85ec53ull;
    return x ^ x >> 33;
}

u64 rt_hash(Desc *d, u64 v) {
    switch (d->kind) {
    case K_FLOAT:
        return bits_float(v) == 0 ? mix(0) : mix(v); // 0.0 and -0.0 are one key
    case K_STR: {
        Str *s = (Str *)v;
        u64 h = 0xcbf29ce484222325ull;
        for (i64 i = 0; i < s->len; i++) h = (h ^ s->p[i]) * 0x100000001b3ull;
        return mix(h);
    }
    case K_TUPLE: {
        u64 h = 0x9e3779b97f4a7c15ull;
        for (i64 i = 0; i < d->n; i++) h = mix(h ^ rt_hash(d->args[i], ((u64 *)v)[i]));
        return h;
    }
    case K_ENUM:
        return mix(*(u64 *)v); // the number of the variant
    }
    return mix(v);
}

Map *map_new(Desc *kd, i64 kkind, i64 vkind) {
    Map *m = rt_alloc(sizeof(Map), SCAN);
    m->kd = kd, m->kkind = kkind, m->vkind = vkind;
    return m;
}

static void reindex(Map *m, i64 size) {
    m->idx = rt_alloc(size * 8, ATOMIC);
    m->isize = size, m->used = 0;
    for (i64 i = 0; i < m->n; i++) {
        if (!m->es[i].h) continue;
        u64 p = m->es[i].h & (size - 1);
        while (m->idx[p]) p = (p + 1) & (size - 1);
        m->idx[p] = i + 1, m->used++;
    }
}

// find returns the entry number of the key, or -1; *slot is where it is, or would go, in the index table.
static i64 find(Map *m, u64 k, u64 h, i64 *slot) {
    if (m->isize == 0) return -1;
    i64 free = -1;
    for (u64 p = h & (m->isize - 1);; p = (p + 1) & (m->isize - 1)) {
        i64 s = m->idx[p];
        if (s == 0) {
            *slot = free >= 0 ? free : (i64)p;
            return -1;
        }
        if (s < 0) {
            if (free < 0) free = p;
            continue;
        }
        Entry *e = &m->es[s - 1];
        i64 kind = m->kd->kind;
        if (e->h == h && (kind == K_INT || kind == K_BOOL || kind == K_ENUM ? e->k == k : rt_eq(m->kd, e->k, k))) {
            *slot = p; // (a NaN equals nothing, so it is never found, as in Go)
            return s - 1;
        }
    }
}

i64 map_has(Map *m, u64 k) {
    i64 slot;
    return find(m, k, rt_hash(m->kd, k) | LIVE, &slot) >= 0;
}

// map_find returns the address of the value of the key, or 0.
u64 *map_find(Map *m, u64 k) {
    i64 slot, i = find(m, k, rt_hash(m->kd, k) | LIVE, &slot);
    return i < 0 ? 0 : &m->es[i].v;
}

static Str *key_text(Desc *d, u64 k, bool top) { // as fmt.Sprint of the Go value, strings quoted at the top
    switch (d->kind) {
    case K_STR:
        return top ? quote((Str *)k) : (Str *)k;
    case K_FLOAT:
        return formatFloat(bits_float(k), 'g', -1);
    case K_BOOL:
        return k ? S("true") : S("false");
    case K_ENUM:
        return S("&{0}");
    case K_TUPLE: {
        Buf b = {0};
        buf_c(&b, "{");
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) buf_c(&b, " ");
            buf_str(&b, key_text(d->args[i], ((u64 *)k)[i], false));
        }
        buf_c(&b, "}");
        return buf_done(&b);
    }
    }
    return showInt((i64)k);
}

u64 map_at(Map *m, u64 k) {
    u64 *v = map_find(m, k);
    if (!v) failf("key %s is not in the map", key_text(m->kd, k, true));
    return *v;
}

void map_set(Map *m, u64 k, u64 v) {
    u64 h = rt_hash(m->kd, k) | LIVE;
    i64 slot = 0, i = find(m, k, h, &slot);
    if (i >= 0) {
        m->es[i].v = v;
        return;
    }
    if ((m->used + 1) * 2 > m->isize) {
        reindex(m, m->isize ? m->isize * 2 : 8);
        find(m, k, h, &slot);
    }
    if (m->n == m->cap) {
        i64 cap = m->cap ? m->cap * 2 : 4;
        Entry *es = rt_alloc(cap * sizeof(Entry), m->kkind && m->vkind);
        if (m->n) memcpy(es, m->es, m->n * sizeof(Entry));
        m->es = es, m->cap = cap;
    }
    m->es[m->n].k = k, m->es[m->n].v = v, m->es[m->n].h = h;
    if (m->idx[slot] == 0) m->used++;
    m->idx[slot] = ++m->n;
    m->count++;
}

u64 map_getOr(Map *m, u64 k, u64 d) {
    u64 *v = map_find(m, k);
    return v ? *v : d;
}

u64 map_setdefault(Map *m, u64 k, u64 d) {
    u64 *v = map_find(m, k);
    if (v) return *v;
    map_set(m, k, d);
    return d;
}

u64 map_pop(Map *m, u64 k) {
    i64 slot = 0, i = find(m, k, rt_hash(m->kd, k) | LIVE, &slot);
    if (i < 0) failf("key %s is not in the map", key_text(m->kd, k, true));
    u64 v = m->es[i].v;
    m->es[i].k = m->es[i].v = m->es[i].h = 0;
    m->idx[slot] = -1;
    m->count--;
    if (i == m->n - 1) {
        m->n--;
    } else if (m->n > 16 && m->count < m->n / 2) { // squeeze out removed entries, as rt.go does
        i64 cap = m->count + m->count / 2, n = 0;
        Entry *es = rt_alloc((cap ? cap : 1) * sizeof(Entry), m->kkind && m->vkind);
        for (i64 j = 0; j < m->n; j++)
            if (m->es[j].h) es[n++] = m->es[j];
        m->es = es, m->n = n, m->cap = cap;
        reindex(m, m->isize);
    }
    return v;
}

u64 map_popOr(Map *m, u64 k, u64 d) { return map_has(m, k) ? map_pop(m, k) : d; }

void map_clear(Map *m) {
    m->count = m->n = m->cap = m->isize = m->used = 0;
    m->es = 0, m->idx = 0;
}

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
i64 map_next(Map *m, i64 i, i64 n) {
    if (m->count != n) failc("the map or set changed size during the loop (loop over a copy: list(m))");
    for (; i < m->n; i++)
        if (m->es[i].h) return i;
    return -1;
}

u64 map_key(Map *m, i64 i) { return m->es[i].k; }
u64 map_val(Map *m, i64 i) { return m->es[i].v; }

List *map_keys(Map *m) {
    List *l = list_new(m->count, m->kd->kind == K_BOOL ? 1 : 8, m->kkind);
    i64 j = 0;
    for (i64 i = 0; i < m->n; i++)
        if (m->es[i].h) list_set(l, j++, m->es[i].k);
    return l;
}

List *map_values(Map *m, i64 esz) {
    List *l = list_new(m->count, esz, m->vkind);
    i64 j = 0;
    for (i64 i = 0; i < m->n; i++)
        if (m->es[i].h) list_set(l, j++, m->es[i].v);
    return l;
}

List *mapItems(Map *m) {
    List *l = list_new(0, 8, SCAN);
    for (i64 i = 0; i < m->n; i++) {
        if (!m->es[i].h) continue;
        u64 *t = rt_alloc(16, m->kkind && m->vkind);
        t[0] = m->es[i].k, t[1] = m->es[i].v;
        list_push(l, (u64)t);
    }
    return l;
}

void map_update(Map *m, Map *o) {
    i64 n = o->n; // o may be m: go over the entries it has now
    Entry *es = o->es;
    for (i64 i = 0; i < n; i++)
        if (es[i].h) map_set(m, es[i].k, es[i].v);
}

Map *map_copy(Map *m) {
    Map *r = map_new(m->kd, m->kkind, m->vkind);
    map_update(r, m);
    return r;
}

// rt_mutable is whether a value of the type can change: gen.clone of web.go gives a function for it.
// Enums are not copied there, so not here either.
i64 rt_mutable(Desc *d) {
    switch (d->kind) {
    case K_LIST:
    case K_SET:
    case K_MAP:
    case K_STRUCT:
        return 1;
    case K_OPT:
        return rt_mutable(d->args[0]);
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (rt_mutable(d->args[i])) return 1;
    }
    return 0;
}

List *list_copy(List *l);

// rt_clone copies a value deeply where it can change, as gen.clone (web.go): the default of a field that
// parse_json fills in is a value of its own, also when the default is a global (Zepto 0.2.4).
u64 rt_clone(Desc *d, u64 v) {
    if (!rt_mutable(d) || v == 0) return v; // an optional that is none
    switch (d->kind) {
    case K_LIST: {
        List *r = list_copy((List *)v);
        if (rt_mutable(d->args[0]))
            for (i64 i = 0; i < r->len; i++) ((u64 *)r->data)[i] = rt_clone(d->args[0], ((u64 *)r->data)[i]);
        return (u64)r;
    }
    case K_SET:
        return (u64)map_copy((Map *)v);
    case K_MAP: {
        Map *r = map_copy((Map *)v);
        if (rt_mutable(d->args[1]))
            for (i64 i = 0; i < r->n; i++)
                if (r->es[i].h) r->es[i].v = rt_clone(d->args[1], r->es[i].v);
        return (u64)r;
    }
    case K_OPT: // what can change is a pointer: the optional is that pointer or 0
        return rt_clone(d->args[0], v);
    case K_TUPLE: {
        u64 *t = rt_alloc(8 * d->n, SCAN), *x = (u64 *)v;
        for (i64 i = 0; i < d->n; i++) t[i] = rt_clone(d->args[i], x[i]);
        return (u64)t;
    }
    case K_STRUCT: {
        i64 n = d->n > 0 ? d->n : 1;
        u64 *c = rt_alloc(8 * n, SCAN), *x = (u64 *)v;
        for (i64 i = 0; i < d->n; i++) c[i] = rt_clone(d->args[2 + 2 * i], x[i]);
        return (u64)c;
    }
    }
    return v;
}

i64 eqMap(Map *a, Map *b, Desc *vd) {
    if (a->count != b->count) return 0;
    for (i64 i = 0; i < a->n; i++) {
        if (!a->es[i].h) continue;
        u64 *v = map_find(b, a->es[i].k);
        if (!v || !rt_eq(vd, a->es[i].v, *v)) return 0;
    }
    return 1;
}

// --- sets ---

void set_add(Map *s, u64 x) { map_set(s, x, 0); }
void set_remove(Map *s, u64 x) {
    if (!map_find(s, x)) failf("%s is not in the set", key_text(s->kd, x, true));
    map_pop(s, x);
}
void set_discard(Map *s, u64 x) { map_popOr(s, x, 0); }

void set_update(Map *s, List *l) {
    for (i64 i = 0; i < l->len; i++) map_set(s, list_get(l, i), 0);
}

Map *setFrom(List *l, Desc *kd, i64 kkind) {
    Map *s = map_new(kd, kkind, ATOMIC);
    set_update(s, l);
    return s;
}

Map *set_copy(Map *s) { return map_copy(s); }

u64 set_pop(Map *s) {
    if (s->count == 0) failc("pop from an empty set");
    i64 i = map_next(s, 0, s->count);
    u64 k = s->es[i].k;
    map_pop(s, k);
    return k;
}

static Map *pick(Map *s, Map *o, bool want) { // the elements of s that are (or are not) in o
    Map *r = map_new(s->kd, s->kkind, ATOMIC);
    for (i64 i = 0; i < s->n; i++)
        if (s->es[i].h && (map_has(o, s->es[i].k) != 0) == want) map_set(r, s->es[i].k, 0);
    return r;
}

Map *set_union(Map *s, Map *o) {
    Map *r = map_copy(s);
    map_update(r, o);
    return r;
}

Map *set_intersection(Map *s, Map *o) { return pick(s, o, true); }
Map *set_difference(Map *s, Map *o) { return pick(s, o, false); }
Map *set_symmetric(Map *s, Map *o) { return set_union(pick(s, o, false), pick(o, s, false)); }
i64 set_issubset(Map *s, Map *o) { return pick(s, o, true)->count == s->count; }
i64 set_issuperset(Map *s, Map *o) { return set_issubset(o, s); }
i64 eqSet(Map *a, Map *b) { return a->count == b->count && set_issubset(a, b); }

// --- printing, used by desc.c ---

void rt_show_map(Buf *b, Desc *d, u64 v, void (*show)(Buf *, Desc *, u64)) {
    Map *m = (Map *)v;
    if (d->kind == K_SET && m->count == 0) {
        buf_c(b, "set()");
        return;
    }
    buf_c(b, "{");
    bool first = true;
    for (i64 i = 0; i < m->n; i++) {
        if (!m->es[i].h) continue;
        if (!first) buf_c(b, ", ");
        first = false;
        show(b, d->args[0], m->es[i].k);
        if (d->kind == K_MAP) {
            buf_c(b, ": ");
            show(b, d->args[1], m->es[i].v);
        }
    }
    buf_c(b, "}");
}
