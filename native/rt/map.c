// Maps and sets, as in runtime/rt.go: they keep the order of insertion. A set is a map without values.
//
// The entries are an array in that order: key, value, key, value, ... or only keys in a set. Up to SMALL
// entries are found by a byte of the hash of each, all compared at once in one word. More entries
// have an index: an open table of 4-byte slots, at most half full, searched from the place the hash gives
// to the first empty slot. A slot holds the number of an entry and, in the bits that number does not need,
// a part of the hash (the tag), so that a search reads an entry only if it is almost surely the right one.
//
// Nothing here may show in what a program does: the order is that of the entries, whatever the hash.
#include "desc.h"
#include "strings.h"
#include "sys.h"

Str *showInt(i64 v);

typedef struct Map { // table.c reads the fields up to vkind
    i64 count;       // entries that are not removed
    i64 n, cap;      // entries with the removed ones, and the room for them
    u64 *es;
    u32 *idx;        // 0 for an empty slot, 1 for a removed entry, else the tag and the number of the entry + 2
    i64 isize, used; // slots (0 for a small map, always a power of 2), and those not empty; in a small map `used` is its tags
    Desc *kd;
    i64 kkind, vkind; // SCAN or ATOMIC, for the lists that keys() and values() make
    u64 *dead;        // a bit for every removed entry, or 0 while there are none between the others
    u32 last;         // the entry that get found last, or NONE: for m[k] = m.get(k, 0) + 1
    u8 how;           // how keys are hashed and compared
    u8 pair;          // 1 if entries have values (decided by the first one)
} Map;

enum { WORD, STR, WORDS, OTHER }; // how: an int, bool or enum by its word, a str, a tuple of such words, all others by their description
enum { SMALL = 8 };
#define NONE 0xffffffffu

// --- hashing ---
// The hash multiplies 64 by 64 bits and folds the product (as wyhash, and Go where it has no AES), with two random
// numbers made once per process. Keys often come from requests; who does not know the numbers cannot
// choose keys that all land in one place.

static u64 seed[2];

static void make_seed(void) {
    u64 s[2] = {0, 0};
    if (rt_os == 0) sys_call(278, 0, (i64)s, 16, 0, 0, 0, 0); // getrandom
    else sys_call(0, 500, (i64)s, 16, 0, 0, 0, 0);            // getentropy
    seed[0] = s[0] ^ 0x9e3779b97f4a7c15ull, seed[1] = s[1] ^ 0xbf58476d1ce4e5b9ull; // without random numbers: still a good hash
    seed[1] |= 1;
}

static inline u64 mum(u64 a, u64 b) {
    u128 r = (u128)a * b;
    return (u64)r ^ (u64)(r >> 64);
}

static inline u64 hash_word(u64 x) { return mum(mum(x ^ seed[0], seed[1]), seed[1]); } // (once is bad for keys in steps of 2^n)

static inline u64 load8(const u8 *p) {
    u64 w;
    __builtin_memcpy(&w, p, 8);
    return w;
}
static inline u64 load4(const u8 *p) {
    u32 w;
    __builtin_memcpy(&w, p, 4);
    return w;
}

static inline u64 hash_str(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    u64 a, b, h = seed[0];
    if (n > 16) {
        for (; n > 16; p += 16, n -= 16) h = mum(load8(p) ^ seed[1], load8(p + 8) ^ h);
        a = load8(p + n - 16), b = load8(p + n - 8); // the last 16 bytes, some of them again
    } else if (n >= 8) {
        a = load8(p), b = load8(p + n - 8);
    } else if (n >= 4) {
        a = load4(p), b = load4(p + n - 4);
    } else {
        a = n > 0 ? (u64)p[0] << 16 | (u64)p[n >> 1] << 8 | p[n - 1] : 0, b = 0;
    }
    return mum(mum(a ^ seed[1], b ^ h) ^ (u64)s->len, seed[1]);
}

// rt_hash is the same for values that are equal by rt_eq.
static u64 nans; // a NaN is never found again, so each gets a place of its own instead of all the same

static u64 hash_value(Desc *d, u64 v) {
    switch (d->kind) {
    case K_FLOAT:
        if (bits_float(v) != bits_float(v)) return hash_word(++nans);
        return hash_word(bits_float(v) == 0 ? 0 : v); // 0.0 and -0.0 are one key
    case K_STR:
        return hash_str((Str *)v);
    case K_TUPLE: {
        u64 h = 0;
        for (i64 i = 0; i < d->n; i++) {
            u64 x = ((u64 *)v)[i];
            i64 k = d->args[i]->kind;
            h = mum(h ^ (k == K_INT ? x : k == K_STR ? hash_str((Str *)x) : hash_value(d->args[i], x)) ^ seed[0], seed[1]);
        }
        return mum(h, seed[1]);
    }
    case K_ENUM:
        return hash_word(*(u64 *)v); // the number of the variant
    }
    return hash_word(v);
}

u64 rt_hash(Desc *d, u64 v) {
    if (!seed[1]) make_seed();
    return hash_value(d, v);
}

static inline u64 hash_words(u64 *p, i64 n) {
    u64 h = seed[0];
    for (i64 i = 0; i < n; i++) h = mum(p[i] ^ h, seed[1]);
    return mum(h, seed[1]);
}

static inline u64 hash_key(Map *m, u64 k, int how) {
    return how == WORD ? hash_word(k) : how == STR ? hash_str((Str *)k) : how == WORDS ? hash_words((u64 *)k, m->kd->n) : hash_value(m->kd, k);
}

static inline bool same_words(u64 *a, u64 *b, i64 n) {
    while (n > 0 && a[n - 1] == b[n - 1]) n--;
    return n == 0;
}

static inline bool same_str(Str *a, Str *b) {
    if (a == b) return true;
    i64 n = a->len;
    if (n != b->len) return false;
    const u8 *p = a->p, *q = b->p;
    if (n >= 8) {
        for (i64 i = 0; i < n - 8; i += 8)
            if (load8(p + i) != load8(q + i)) return false;
        return load8(p + n - 8) == load8(q + n - 8);
    }
    if (n >= 4) return load4(p) == load4(q) && load4(p + n - 4) == load4(q + n - 4);
    for (i64 i = 0; i < n; i++)
        if (p[i] != q[i]) return false;
    return true;
}

static bool same_value(Desc *d, u64 a, u64 b) { // rt_eq, quicker for tuples
    if (d->kind != K_TUPLE) return rt_eq(d, a, b);
    for (i64 i = 0; i < d->n; i++) {
        u64 x = ((u64 *)a)[i], y = ((u64 *)b)[i];
        i64 k = d->args[i]->kind;
        if (!(k == K_INT ? x == y : k == K_STR ? same_str((Str *)x, (Str *)y) : same_value(d->args[i], x, y))) return false;
    }
    return true;
}

// --- entries ---

static inline u64 *entry(Map *m, i64 i) { return m->es + (i << m->pair); }

static inline bool same_key(Map *m, i64 i, u64 k, int how) {
    u64 e = *entry(m, i);
    if (how == WORD) return e == k;
    if (how == STR) return same_str((Str *)e, (Str *)k);
    if (how == WORDS) return same_words((u64 *)e, (u64 *)k, m->kd->n);
    return same_value(m->kd, e, k); // a NaN equals nothing, as in Go
}

// live returns the number of the first entry from i on that is not removed, or n or more at the end.
static inline i64 live(Map *m, i64 i) {
    if (!m->dead) return i;
    while (i < m->n) {
        u64 w = ~m->dead[i >> 6] >> (i & 63);
        if (w) return i + __builtin_ctzll(w);
        i = (i | 63) + 1;
    }
    return i;
}
#define EACH(m, i) for (i64 i = live(m, 0); i < (m)->n; i = live(m, i + 1))

static int how_of(Desc *d) {
    i64 k = d->kind;
    if (k == K_STR) return STR;
    if (k != K_TUPLE) return k == K_INT || k == K_BOOL || k == K_ENUM ? WORD : OTHER; // (an enum key is one object per variant)
    for (i64 i = 0; i < d->n; i++)
        if (how_of(d->args[i]) != WORD) return OTHER;
    return WORDS;
}

Map *map_new(Desc *kd, i64 kkind, i64 vkind) {
    if (!seed[1]) make_seed();
    Map *m = rt_alloc(sizeof(Map), SCAN);
    m->kd = kd, m->kkind = kkind, m->vkind = vkind, m->last = NONE;
    m->how = how_of(kd);
    return m;
}

// --- finding ---

#define BYTES 0x0101010101010101ull
static inline u64 small_tag(u64 h) { return h >> 57 | 0x80; } // never 0, which is a removed entry or none

// find returns the number of the entry of k, or -1. *slot becomes its slot, or the empty one that ended the search.
static inline i64 find(Map *m, u64 k, u64 h, int how, u64 *slot) {
    if (m->isize == 0) {
        u64 x = (u64)m->used ^ BYTES * small_tag(h); // a byte of 0 where the tag is the same (a few others are found too)
        for (x = (x - BYTES) & ~x & BYTES << 7; x; x &= x - 1) {
            i64 i = __builtin_ctzll(x) >> 3;
            if (i < m->n && same_key(m, i, k, how)) return i;
        }
        return -1;
    }
    u32 mask = (u32)(m->isize - 1), tag = (u32)(h >> 32) & ~mask;
    for (u64 p = h & mask;; p = (p + 1) & mask) {
        u32 s = m->idx[p], i = (s ^ tag) - 2; // the number of the entry, if the tag is the same
        if (i < mask - 1 && same_key(m, i, k, how)) {
            *slot = p;
            return i;
        }
        if (s == 0) {
            *slot = p;
            return -1;
        }
    }
}

static __attribute__((noinline)) i64 lookup_other(Map *m, u64 k) {
    u64 slot;
    if (m->how == WORDS) return find(m, k, hash_key(m, k, WORDS), WORDS, &slot);
    return find(m, k, hash_value(m->kd, k), OTHER, &slot);
}

static inline i64 lookup(Map *m, u64 k) {
    u64 slot;
    if (m->how == WORD) return find(m, k, hash_word(k), WORD, &slot);
    if (m->how == STR) return find(m, k, hash_str((Str *)k), STR, &slot);
    return lookup_other(m, k);
}

i64 map_has(Map *m, u64 k) { return lookup(m, k) >= 0; }

// map_find returns the address of the value of the key, or 0.
u64 *map_find(Map *m, u64 k) {
    i64 i = lookup(m, k);
    m->last = (u32)i; // NONE if there is none
    return i < 0 ? 0 : entry(m, i) + m->pair;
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

// --- adding ---

static inline void put_slot(Map *m, u64 h, i64 i) { // the first slot without an entry gets entry i
    u32 mask = (u32)(m->isize - 1);
    u64 p = h & mask;
    while (m->idx[p] > 1) p = (p + 1) & mask;
    m->used += m->idx[p] == 0;
    m->idx[p] = ((u32)(h >> 32) & ~mask) | (u32)(i + 2);
}

// reindex makes the tags or the index anew for the entries there are and at least one more.
static void reindex(Map *m) {
    i64 size = 0;
    u32 *idx = 0;
    if (m->n >= SMALL) {
        for (size = 4 * SMALL; size < m->n * 2 + m->n / 4 + 2;) size *= 2; // so that some can come before the next time
        if (size > (i64)1 << 32) failc("out of memory"); // two thousand million entries
        if (size == m->isize) memset(idx = m->idx, 0, size * 4);
        else idx = rt_alloc(size * 4, ATOMIC);
    }
    m->idx = idx, m->isize = size, m->used = 0;
    EACH(m, i) {
        u64 h = hash_key(m, *entry(m, i), m->how);
        if (size) put_slot(m, h, i);
        else m->used |= (i64)(small_tag(h) << 8 * i);
    }
}

static void grow(Map *m) {
    i64 cap = m->cap ? m->cap * 2 : 4;
    u64 *es = rt_alloc(cap * 8 << m->pair, m->kkind && (!m->pair || m->vkind)), *dead = 0;
    if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);
    if (m->n) memcpy(es, m->es, m->n * 8 << m->pair);
    if (m->dead) memcpy(dead, m->dead, (m->n + 63) / 64 * 8);
    m->es = es, m->cap = cap, m->dead = dead;
}

// add appends an entry for a key that is not there, whose search ended at slot, and returns its address.
static __attribute__((noinline)) u64 *add(Map *m, u64 k, u64 h, u64 slot) {
    if (m->n == m->cap) grow(m);
    i64 i = m->n;
    if (m->isize == 0 && i < SMALL) {
        m->used |= (i64)(small_tag(h) << 8 * i);
    } else if (m->isize == 0 || ((m->used > i ? m->used : i) + 1) * 2 > m->isize) {
        reindex(m);
        if (m->isize) put_slot(m, h, i);
        else m->used |= (i64)(small_tag(h) << 8 * i);
    } else if (m->used > m->count) { // there are slots of removed entries: take the first
        put_slot(m, h, i);
    } else {
        m->idx[slot] = ((u32)(h >> 32) & ~(u32)(m->isize - 1)) | (u32)(i + 2);
        m->used++;
    }
    m->n++, m->count++;
    u64 *e = entry(m, i);
    *e = k;
    return e;
}

static inline void set(Map *m, u64 k, u64 v, int how) {
    u64 slot = 0, h = hash_key(m, k, how);
    i64 i = find(m, k, h, how, &slot);
    u64 *e = i < 0 ? add(m, k, h, slot) : entry(m, i);
    if (m->pair) e[1] = v;
}

static __attribute__((noinline)) void set_other(Map *m, u64 k, u64 v) {
    if (m->how == WORDS) set(m, k, v, WORDS);
    else set(m, k, v, OTHER);
}

static inline void set_any(Map *m, u64 k, u64 v) {
    if (m->how == WORD) set(m, k, v, WORD);
    else if (m->how == STR) set(m, k, v, STR);
    else set_other(m, k, v);
}

void map_set(Map *m, u64 k, u64 v) {
    if (m->last < m->n) { // the entry of the same key, as a rule; if not, it is not tried again
        if (m->pair && same_key(m, m->last, k, m->how)) {
            entry(m, m->last)[1] = v;
            return;
        }
        m->last = NONE;
    }
    if (m->cap == 0) m->pair = 1;
    set_any(m, k, v);
}

u64 map_getOr(Map *m, u64 k, u64 d) {
    i64 i = lookup(m, k);
    m->last = (u32)i;
    return i < 0 ? d : entry(m, i)[m->pair];
}

u64 map_setdefault(Map *m, u64 k, u64 d) {
    u64 *v = map_find(m, k);
    if (v) return *v;
    map_set(m, k, d);
    return d;
}

// --- removing ---

static void squeeze(Map *m) { // the same entries without the removed ones
    i64 cap = m->count + m->count / 2 + 1, n = 0;
    u64 *es = m->es;
    if (cap < m->cap / 4) es = rt_alloc(cap * 8 << m->pair, m->kkind && (!m->pair || m->vkind));
    else cap = m->cap;
    EACH(m, i) {
        u64 *e = entry(m, i);
        es[n << m->pair] = e[0];
        if (m->pair) es[2 * n + 1] = e[1];
        n++;
    }
    if (es == m->es) memset(es + (n << m->pair), 0, (m->n - n) * 8 << m->pair);
    m->es = es, m->n = n, m->cap = cap, m->dead = 0;
    reindex(m);
}

// cut removes the entry of k and puts its value in *v; it returns false if there is none.
static bool cut(Map *m, u64 k, u64 *v) {
    u64 slot = 0;
    i64 i = find(m, k, hash_key(m, k, m->how), m->how, &slot);
    if (i < 0) return false;
    u64 *e = entry(m, i);
    *v = e[m->pair];
    if (i < m->n - 1 && !m->dead) m->dead = rt_alloc((m->cap + 63) / 64 * 8, ATOMIC);
    e[0] = e[m->pair] = 0;
    if (m->isize) m->idx[slot] = 1;
    else m->used &= ~(i64)((u64)0xff << 8 * i);
    m->count--, m->last = NONE;
    if (i == m->n - 1) {
        m->n--;
    } else {
        m->dead[i >> 6] |= (u64)1 << (i & 63);
        if (m->n > 16 && m->count < m->n / 2) squeeze(m); // when rt.go does it
    }
    return true;
}

u64 map_pop(Map *m, u64 k) {
    u64 v;
    if (!cut(m, k, &v)) failf("key %s is not in the map", key_text(m->kd, k, true));
    return v;
}

u64 map_popOr(Map *m, u64 k, u64 d) {
    u64 v;
    return cut(m, k, &v) ? v : d;
}

void map_clear(Map *m) {
    m->count = m->n = m->cap = m->isize = m->used = 0;
    m->es = 0, m->idx = 0, m->dead = 0, m->last = NONE;
}

// --- going over all entries ---

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
i64 map_next(Map *m, i64 i, i64 n) {
    if (m->count != n) failc("the map or set changed size during the loop (loop over a copy: list(m))");
    i = live(m, i);
    return i < m->n ? i : -1;
}

u64 map_key(Map *m, i64 i) { return *entry(m, i); }
u64 map_val(Map *m, i64 i) { return entry(m, i)[m->pair]; }

List *map_keys(Map *m) {
    if (m->kd->kind == K_BOOL) {
        List *l = list_new(m->count, 1, m->kkind);
        u8 *d = l->data;
        EACH(m, i) *d++ = (u8)*entry(m, i);
        return l;
    }
    List *l = list_new(m->count, 8, m->kkind);
    u64 *d = l->data;
    EACH(m, i) *d++ = *entry(m, i);
    return l;
}

// When merged with big/native (26b1b09), map_values(Map *m, i64 esz) will take esz and handle esz == 1 like map_keys.
List *map_values(Map *m) {
    List *l = list_new(m->count, 8, m->vkind);
    u64 *d = l->data;
    EACH(m, i) *d++ = entry(m, i)[m->pair];
    return l;
}

List *mapItems(Map *m) {
    List *l = list_new(m->count, 8, SCAN);
    i64 j = 0;
    EACH(m, i) {
        u64 *t = rt_alloc(16, m->kkind && m->vkind), *e = entry(m, i);
        t[0] = e[0], t[1] = e[1];
        ((u64 **)l->data)[j++] = t;
    }
    return l;
}

void map_update(Map *m, Map *o) {
    i64 n = o->n; // o may be m, and a nan in it is added once more: go over the entries it has now
    for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {
        u64 *e = entry(o, i);
        map_set(m, e[0], e[o->pair]);
    }
}

Map *map_copy(Map *m) {
    Map *r = map_new(m->kd, m->kkind, m->vkind);
    r->pair = m->pair;
    if (m->dead) {
        EACH(m, i) set_any(r, *entry(m, i), entry(m, i)[m->pair]);
    } else if (m->n) {
        r->es = rt_alloc(m->n * 8 << m->pair, m->kkind && (!m->pair || m->vkind));
        memcpy(r->es, m->es, m->n * 8 << m->pair);
        if (m->isize) {
            r->idx = rt_alloc(m->isize * 4, ATOMIC);
            memcpy(r->idx, m->idx, m->isize * 4);
        }
        r->count = r->n = r->cap = m->n, r->isize = m->isize, r->used = m->used;
    }
    return r;
}

i64 eqMap(Map *a, Map *b, Desc *vd) {
    if (a->count != b->count) return 0;
    EACH(a, i) {
        u64 *e = entry(a, i), *v = map_find(b, e[0]);
        if (!v || !rt_eq(vd, e[a->pair], *v)) return 0;
    }
    return 1;
}

// --- sets ---

void set_add(Map *s, u64 x) {
    if (s->cap == 0) s->pair = 0;
    set_any(s, x, 0);
}
void set_remove(Map *s, u64 x) {
    u64 v;
    if (!cut(s, x, &v)) failf("%s is not in the set", key_text(s->kd, x, true));
}
void set_discard(Map *s, u64 x) { map_popOr(s, x, 0); }

void set_update(Map *s, List *l) {
    for (i64 i = 0; i < l->len; i++) set_add(s, list_get(l, i));
}

Map *setFrom(List *l, Desc *kd, i64 kkind) {
    Map *s = map_new(kd, kkind, ATOMIC);
    set_update(s, l);
    return s;
}

Map *set_copy(Map *s) { return map_copy(s); }

u64 set_pop(Map *s) {
    if (s->count == 0) failc("pop from an empty set");
    u64 k = *entry(s, live(s, 0)), v;
    if (!cut(s, k, &v)) failf("%s is not in the set", key_text(s->kd, k, true)); // a NaN
    return k;
}

static Map *pick(Map *s, Map *o, bool want) { // the elements of s that are (or are not) in o
    Map *r = map_new(s->kd, s->kkind, ATOMIC);
    EACH(s, i) if (map_has(o, *entry(s, i)) == want) set_add(r, *entry(s, i));
    return r;
}

Map *set_union(Map *s, Map *o) {
    Map *r = map_copy(s);
    EACH(o, i) set_add(r, *entry(o, i));
    return r;
}

Map *set_intersection(Map *s, Map *o) { return pick(s, o, true); }
Map *set_difference(Map *s, Map *o) { return pick(s, o, false); }
Map *set_symmetric(Map *s, Map *o) { return set_union(pick(s, o, false), pick(o, s, false)); }
i64 set_issubset(Map *s, Map *o) {
    EACH(s, i) if (!map_has(o, *entry(s, i))) return 0;
    return 1;
}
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
    EACH(m, i) {
        if (!first) buf_c(b, ", ");
        first = false;
        show(b, d->args[0], *entry(m, i));
        if (d->kind == K_MAP) {
            buf_c(b, ": ");
            show(b, d->args[1], entry(m, i)[1]);
        }
    }
    buf_c(b, "}");
}
