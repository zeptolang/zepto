// map.c against a model, with random operations.   usage: test [operations of each kind of key=1000000] [seed=1]
//
// The model is a list of entries without a hash table: the keys of a test are numbered, and pos says
// where the entry of each number is. So it also knows the number of every entry, which a loop that removes
// and adds keys can see. Every key and every string value is a new object each time it is used, and every answer
// is compared: values, order, entry numbers, errors, texts.
#include "host.h"
#include "../escape.h"
typedef struct MapPlace MapPlace;
Map *map_empty_at(MapPlace *to, Desc *kd, u64 bits);
Map *map_empty(Desc *kd, u64 bits);
u64 map_bits(Desc *kd, i64 kkind, i64 vkind);
void map_drop(Map *m);
void map_empty_in(Map *at, Desc *kd, u64 bits);
void map_put(Map *at, Map *from);
void map_room(Map *m, i64 n);
enum { PLACES = 40000 };
static u8 *places; static i64 nplaces, dropped;
static Map *new_in_frame(Desc *kd, i64 kkind, i64 vkind) {
    if (!places || nplaces == PLACES) return map_new(kd, kkind, vkind);
    u64 *w = (u64 *)(places + 128 * nplaces++);
    for (int i = 0; i < 16; i++) w[i] = 0x1111111111111111ull * (u64)(i + 1); // what lay there before
    return map_empty_at((MapPlace *)w, kd, map_bits(kd, kkind, vkind));
}
#define map_new new_in_frame
#include <math.h>

static u64 rnd_s;
static u64 rnd(void) {
    u64 z = (rnd_s += 0x9e3779b97f4a7c15ull);
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull, z = (z ^ z >> 27) * 0x94d049bb133111ebull;
    return z ^ z >> 31;
}
static i64 below(i64 n) { return (i64)(rnd() % (u64)n); }

static const char *what = "";
void map_weak(void);
static bool weak; // every key has the same hash: only comparing tells them apart
static i64 step;
static _Noreturn void wrong(int line, const char *cond) {
    printf("WRONG at line %d: %s (keys: %s, step %lld)\n", line, cond, what, (long long)step);
    exit(1);
}
#define CHECK(x) ((x) ? (void)0 : wrong(__LINE__, #x))

// clear empties a map; if its entries lie in the frame, nothing of them may stay there: the collector would find it.
static void clear(Map *m) {
    u64 *w = (u64 *)m + 4;
    bool here = places && (u8 *)m >= places && (u8 *)m < places + 128 * PLACES && m->es >= w && m->es < w + 12 && m->rest >> 59 && !(m->rest & MAP_ONE); // (else nobody has written there yet)
    map_clear(m);
    CHECK(map_len(m) == 0 && !m->both && !m->es && !m->tags);
    for (int i = 0; here && i < 12; i++) CHECK(!w[i]);
}

// --- keys ---
enum { INT, NEAR, BOOL, FLOAT, ENUM, STRING, TUPLE, NESTED, WORDS3, WORDS2, FLOAT2, TEXTS2, MIXED7, MIXED8, KINDS };
static const char *kind_name[] = {"int", "int in steps", "bool", "float", "enum", "str", "tuple", "nested tuple", "tuple of words", "tuple of two words", "tuple of an int and a float", "tuple of two texts", "tuple of 7", "tuple of 8"};
#define POOL 17000
#define NAN_ID 7 // of the kinds with floats: not equal to itself
static Desc D_int = {K_INT, 0}, D_bool = {K_BOOL, 0}, D_float = {K_FLOAT, 0}, D_str = {K_STR, 0}, D_enum = {K_ENUM, 0};
static struct { i64 kind, n; Desc *a[2]; } D_is, D_tf, D_ii;
static struct { i64 kind, n; Desc *a[3]; } D_ibe;
static struct { i64 kind, n; Desc *a[8]; } D_if, D_iii, D_ss, D_7, D_8;
static const char mixed[] = "sissbisi"; // the fields of the two long ones: str, int, bool
static struct { i64 kind, n; Desc *a[1]; } D_set;
static struct { i64 kind, n; Desc *a[2]; } D_map;
static u64 variant[64];

static i64 pool(int t) { return t == BOOL ? 2 : t == ENUM ? 60 : POOL; }
static bool has_nan(int t, i64 id) { return (t == FLOAT || t == NESTED || t == FLOAT2) && id == NAN_ID; }
static bool scalar(int t) { return t < ENUM; }

static Str *text_of(i64 id) { // texts of 0 to 70 bytes; many differ in one byte only, at any place
    u8 b[80];
    i64 n = id % 71;
    memset(b, 'a', sizeof b);
    i64 v = id / 71; // 0 to 239: which byte is another one
    if (n > 0 && v > 0) b[v % n] = (u8)('b' + v / n);
    else if (v > 0) n = 71 + v % 9, b[v % n] = (u8)('b' + v / 9);
    u8 room[96];
    i64 off = below(8); // at any alignment, with other bytes around it
    memset(room, (int)below(256), sizeof room);
    memcpy(room + off, b, (size_t)n);
    Str *whole = str_new(room, 96), *s = rt_alloc(sizeof(Str), SCAN);
    s->len = n, s->p = whole->p + off;
    return s;
}

static f64 float_of(i64 id) {
    if (id == 0) return below(2) ? 0.0 : -0.0;
    if (id == NAN_ID) return (f64)NAN;
    if (id == 8) return (f64)INFINITY;
    if (id == 9) return -(f64)INFINITY;
    return id == 100 ? 1e300 : (f64)(id - 100) / 4;
}

static u64 int_of(i64 id) {
    if (id == 1) return (u64)INT64_MIN;
    if (id == 2) return INT64_MAX;
    return (u64)(id - 1000);
}

static u64 key(int t, i64 id) {
    switch (t) {
    case INT: return int_of(id);
    case NEAR: return (u64)id << 32; // the lower half is the same
    case BOOL: return (u64)id;
    case FLOAT: return float_bits(float_of(id));
    case ENUM: return (u64)&variant[id];
    case STRING: return (u64)text_of(id);
    }
    u64 *p = rt_alloc(t >= MIXED7 ? 64 : 16, SCAN);
    if (t >= MIXED7) { // a few bits of the id in every field, so that ids differ in one field only, in each of them
        i64 rest = id;
        for (i64 i = 0; i < (t == MIXED7 ? 7 : 8); i++) {
            i64 many = mixed[i] == 'b' ? 2 : i == 6 ? 71 : 4, x = i == 7 ? id % 3 : rest % many;
            p[i] = mixed[i] == 's' ? (u64)text_of(i == 6 ? x + 71 : x * 40 + i) : (u64)x;
            rest /= many;
        }
        CHECK(rest == 0);
    } else if (t == FLOAT2) p[0] = (u64)id & 1, p[1] = float_bits(float_of(id));
    else if (t == TEXTS2) p[0] = (u64)text_of(id % 131), p[1] = (u64)text_of(id / 131);
    else if (t == WORDS3) p = rt_alloc(24, SCAN), p[0] = int_of(id / 8), p[1] = (u64)id & 1, p[2] = (u64)&variant[id >> 1 & 3];
    else if (t == WORDS2) p[0] = int_of(id / 64), p[1] = (u64)id & 63; // many have the same first or second word
    else if (t == TUPLE) p[0] = int_of(id % 100), p[1] = (u64)text_of(id / 100);
    else p[0] = key(TUPLE, id == NAN_ID ? 0 : id / 10), p[1] = float_bits(id == NAN_ID ? (f64)NAN : (f64)(id % 10)); // ids that differ
    return (u64)p;
}

static Desc *desc(int t) {
    return t <= NEAR ? &D_int : t == BOOL ? &D_bool : t == FLOAT ? &D_float : t == ENUM ? &D_enum : t == STRING ? &D_str : t == TUPLE ? (Desc *)&D_is : t == NESTED ? (Desc *)&D_tf : t == WORDS3 ? (Desc *)&D_ibe : t == WORDS2 ? (Desc *)&D_ii : t == FLOAT2 ? (Desc *)&D_if : t == TEXTS2 ? (Desc *)&D_ss : t == MIXED7 ? (Desc *)&D_7 : (Desc *)&D_8;
}

// id 0..9 of NESTED without the nan is {tuple 0, id}; NAN_ID must not be found as {tuple 0, 7.0}, which no other id is.

// --- values: ints, or strings that the collector has to find through the map ---
static bool strs;
static u64 value(i64 v) { return strs ? (u64)rt_sprintf("v%d", v) : (u64)v; }
static bool is_value(u64 w, i64 v) {
    if (!strs) return w == (u64)v;
    char b[32];
    int n = snprintf(b, sizeof b, "v%lld", (long long)v);
    Str *s = (Str *)w;
    return s->len == n && memcmp(s->p, b, (size_t)n) == 0;
}

// --- the model ---
typedef struct Ent { i64 id, v; bool dead; } Ent;
typedef struct Model {
    Ent *es;
    i64 n, cap, count;
    i64 pos[POOL]; // entry + 1
} Model;

static void m_clear(Model *m) { m->n = m->count = 0, memset(m->pos, 0, sizeof m->pos); }
static void m_set(int t, Model *m, i64 id, i64 v) {
    if (m->pos[id]) {
        m->es[m->pos[id] - 1].v = v;
        return;
    }
    if (m->n == m->cap) m->cap = m->cap ? 2 * m->cap : 8, m->es = realloc(m->es, (size_t)m->cap * sizeof(Ent));
    m->es[m->n++] = (Ent){id, v, false}, m->count++;
    if (!has_nan(t, id)) m->pos[id] = m->n;
}
static void m_pop(Model *m, i64 id) {
    i64 i = m->pos[id] - 1;
    m->pos[id] = 0, m->count--, m->es[i].dead = true;
    if (i == m->n - 1) {
        m->n--;
    } else if (m->n > 16 && m->count < m->n / 2) {
        i64 n = 0;
        for (i64 j = 0; j < m->n; j++)
            if (!m->es[j].dead) {
                m->es[n] = m->es[j];
                if (m->pos[m->es[n].id]) m->pos[m->es[n].id] = n + 1; // (not a nan)
                n++;
            }
        m->n = n;
    }
}
static void m_update(int t, Model *m, Model *o) {
    for (i64 i = 0, n = o->n; i < n; i++)
        if (!o->es[i].dead) m_set(t, m, o->es[i].id, o->es[i].v);
}
static void m_copy(int t, Model *to, Model *from) { m_clear(to), m_update(t, to, from); }
static i64 m_next(Model *m, i64 i) {
    while (i < m->n && m->es[i].dead) i++;
    return i < m->n ? i : -1;
}

// --- comparing ---
static bool same(int t, u64 a, i64 id) {
    u64 b = key(t, id);
    if (t == FLOAT) return id == 0 ? bits_float(a) == 0 : a == b || (id == NAN_ID && isnan(bits_float(a)));
    if (has_nan(t, id)) return isnan(bits_float(((u64 *)a)[1]));
    return rt_eq(desc(t), a, b) != 0;
}

static void compare(int t, Map *m, Model *w, bool set) {
    CHECK(map_len(m) == w->count);
    i64 i = map_next(m, 0, w->count), j = m_next(w, 0);
    for (; j >= 0; i = map_next(m, i + 1, w->count), j = m_next(w, j + 1)) {
        CHECK(i == j);
        CHECK(same(t, map_key(m, i), w->es[j].id));
        CHECK(set || is_value(map_val(m, i), w->es[j].v));
    }
    CHECK(i < 0);
}

static void lists(int t, Map *m, Model *w, bool set) {
    List *k = map_keys(m), *v = set ? 0 : map_values(m, 8), *it = set ? 0 : mapItems(m);
    CHECK(k->len == w->count && (set || (v->len == w->count && it->len == w->count)));
    CHECK(k->esz == (t == BOOL ? 1 : 8));
    CHECK(k->kind == (scalar(t) ? ATOMIC : SCAN) && (set || v->kind == (strs ? SCAN : ATOMIC)));
    i64 n = 0;
    for (i64 j = m_next(w, 0); j >= 0; j = m_next(w, j + 1), n++) {
        CHECK(same(t, list_get(k, n), w->es[j].id));
        if (set) continue;
        CHECK(is_value(list_get(v, n), w->es[j].v));
        u64 *p = (u64 *)list_get(it, n);
        CHECK(same(t, p[0], w->es[j].id) && is_value(p[1], w->es[j].v));
    }
    Buf b = {0}; // the text, put together from the parts
    buf_c(&b, set && w->count == 0 ? "set()" : "{");
    for (i64 j = m_next(w, 0), first = 1; j >= 0; j = m_next(w, j + 1), first = 0) {
        if (!first) buf_c(&b, ", ");
        // 0.0 and -0.0 are one key but two texts: the first one stays in the map
        u64 shown = key(t, w->es[j].id);
        if ((t == FLOAT || t == FLOAT2) && w->es[j].id == 0)
            for (i64 q = 0; q < k->len; q++)
                if (bits_float(t == FLOAT ? list_get(k, q) : ((u64 *)list_get(k, q))[1]) == 0) shown = list_get(k, q);
        if (t == ENUM) buf_c(&b, "V");
        else buf_str(&b, rt_show(desc(t), shown));
        if (!set) buf_c(&b, ": "), buf_str(&b, rt_show(strs ? &D_str : &D_int, value(w->es[j].v)));
    }
    if (!(set && w->count == 0)) buf_c(&b, "}");
    Str *a = rt_show(set ? (Desc *)&D_set : (Desc *)&D_map, (u64)m), *c = buf_done(&b);
    CHECK(a->len == c->len && memcmp(a->p, c->p, (size_t)a->len) == 0);
}

static void expect(int t, i64 id, const char *where) { // the error names the key
    if (t == FLOAT || t == ENUM || t >= NESTED) return;
    Str *k = t == TUPLE ? rt_sprintf("{%d %s}", int_of(id % 100), text_of(id / 100)) : rt_show(desc(t), key(t, id));
    Str *s = rt_sprintf(strcmp(where, "map") == 0 ? "key %s is not in the map" : "%s is not in the set", k);
    char b[4096];
    snprintf(b, sizeof b, "%.*s", (int)s->len, s->p);
    CHECK(strcmp(caught, b) == 0);
}

// --- one run ---
static Model MA, MB, MC;

static void maps(int t, i64 ops) {
    Map *a = map_new(desc(t), scalar(t), !strs), *b = map_new(desc(t), scalar(t), !strs);
    m_clear(&MA), m_clear(&MB);
    i64 range = pool(t), grow = 50;
    for (i64 s = 0; s < ops; s++, step++) {
        if (s % 5000 == 0) { // another size and another mix of adding and removing
            static const i64 r[] = {3, 6, 9, 12, 20, 40, 200, 2000, POOL};
            range = r[below(weak ? 7 : 9)];
            if (range > pool(t)) range = pool(t);
            grow = 10 + below(81);
        }
        i64 id = below(range), v = below(1000000);
        bool there = MA.pos[id] != 0;
        i64 old = there ? MA.es[MA.pos[id] - 1].v : 0;
        u64 k = key(t, id), x = value(v), *p;
        switch (below(100) < grow ? below(4) : 4 + below(5)) {
        case 0: case 1:
            map_set(a, k, x), m_set(t, &MA, id, v);
            break;
        case 2: // m[k] = m.get(k, 0) + 1 and the same with another key in between
            CHECK(there ? is_value(map_getOr(a, k, x), old) : map_getOr(a, k, x) == x);
            if (below(4) == 0) {
                i64 id2 = below(range);
                map_set(a, key(t, id2), x), m_set(t, &MA, id2, v);
            }
            map_set(a, k, x), m_set(t, &MA, id, v);
            break;
        case 3:
            CHECK(there ? is_value(map_setdefault(a, k, x), old) : map_setdefault(a, k, x) == x);
            if (!there) m_set(t, &MA, id, v);
            break;
        case 4:
            if (!there) {
                CHECK(TRY(map_pop(a, k)));
                expect(t, id, "map");
                break;
            }
            if (below(2)) map_find(a, k); // the entry found last is the one that goes
            CHECK(is_value(map_pop(a, k), old)), m_pop(&MA, id);
            CHECK(!map_has(a, k));
            break;
        case 5:
            if (below(3) == 0 && m_next(&MA, 0) >= 0 && !has_nan(t, MA.es[m_next(&MA, 0)].id)) { // the oldest, as in a queue
                id = MA.es[m_next(&MA, 0)].id, k = key(t, id), old = MA.es[MA.pos[id] - 1].v, there = true;
            }
            CHECK(there ? is_value(map_popOr(a, k, x), old) : map_popOr(a, k, x) == x);
            if (there) m_pop(&MA, id);
            break;
        case 6:
            p = map_find(a, k);
            CHECK(there == (p != 0) && (!p || is_value(*p, old)));
            CHECK(map_has(a, k) == there);
            break;
        case 7:
            if (there) CHECK(is_value(map_at(a, k), old));
            else {
                CHECK(TRY(map_at(a, k)));
                expect(t, id, "map");
            }
            break;
        case 8: // the word 0, which a removed entry has as its key
            if (scalar(t)) CHECK(map_has(a, 0) == (MA.pos[t == INT ? 1000 : 0] != 0));
            break;
        }
        if (s % 97 == 0 && below(1 + MA.n / 50) == 0) compare(t, a, &MA, false);
        if (MA.count > 2 * POOL) clear(a), m_clear(&MA); // many nans
        if (s % 4999 == 0) rt_gc();
        if (s % 211 == 0) { // a loop that overwrites, and removes the key and adds it again: the size is the same
            i64 n = MA.count, i = 0, j = 0, turns = 0;
            while (turns++ < 30 && (j = m_next(&MA, j)) >= 0) {
                i = map_next(a, i, n);
                CHECK(i == j);
                i64 e = MA.es[j].id;
                CHECK(same(t, map_key(a, i), e) && is_value(map_val(a, i), MA.es[j].v));
                if (!has_nan(t, e)) {
                    u64 y = value(turns);
                    if (below(3) == 0) map_pop(a, key(t, e)), m_pop(&MA, e);
                    map_set(a, key(t, e), y), m_set(t, &MA, e, turns);
                }
                i++, j++;
            }
            CHECK(TRY(map_next(a, 0, map_len(a) - 1)));
            CHECK(TRY(map_next(a, 0, map_len(a) + 1)));
            CHECK(strcmp(caught, "the map or set changed size during the loop (loop over a copy: list(m))") == 0);
        }
        if (s % 1009 == 0 && below(1 + MA.n / 500) == 0) lists(t, a, &MA, false);
        if (s % 1511 == 0) { // copies: both go on by themselves
            i64 how = below(6);
            if (how == 0) b = map_copy(a), m_copy(t, &MB, &MA);
            if (how == 1) a = map_copy(b), m_copy(t, &MA, &MB);
            if (how == 2) map_update(a, b), m_update(t, &MA, &MB);
            if (how == 3) map_update(a, a), m_update(t, &MA, &MA);
            if (how == 4) clear(a), m_clear(&MA);
            if (how == 5) b = map_copy(a), m_copy(t, &MB, &MA), map_set(b, k, x), m_set(t, &MB, id, v);
            compare(t, a, &MA, false), compare(t, b, &MB, false);
            bool nan = false, equal = MA.count == MB.count;
            for (i64 i = 0; i < MA.n; i++) {
                Ent *e = &MA.es[i];
                if (e->dead) continue;
                nan |= has_nan(t, e->id);
                if (equal && (!MB.pos[e->id] || MB.es[MB.pos[e->id] - 1].v != e->v)) equal = false;
            }
            CHECK(eqMap(a, b, strs ? &D_str : &D_int) == (equal && !nan));
            CHECK(eqMap(a, a, strs ? &D_str : &D_int) == !nan);
        }
    }
    compare(t, a, &MA, false);
}

// A map that was made in a frame or in the heap becomes part of a struct (map_put), or is made there (map_empty_in): it goes on as
// before, what was there is empty, and the frame has nothing of it any more.
static Map *moved(Map *from) {
    u64 *box = rt_alloc(56, SCAN);
    box[0] = 7, box[1] = (u64)&box[2], box[2] = 9;
    Map *to = (Map *)&box[2 + 1];
    map_put(to, from);
    CHECK(box[0] == 7 && box[2] == 9);
    CHECK(map_len(from) == 0 && map_next(from, 0, 0) == -1 && from->rest >> 59 == 0 && !from->tags);
    return to;
}
static void moves(int t, i64 ops) {
    what = "maps that move into a struct";
    MapPlace *place = (MapPlace *)(places + 128 * PLACES);
    for (step = 0; step < ops; step++) {
        bool set = below(3) == 0, frame = below(3) != 0, vk = set || !strs;
        u64 bits = map_bits(desc(t), scalar(t), vk);
        for (int i = 0; i < 16; i++) ((u64 *)place)[i] = 0x1111111111111111ull * (u64)(i + 1);
        Map *m = frame ? map_empty_at(place, desc(t), bits) : (map_new)(desc(t), scalar(t), vk);
        if (below(3) == 0) {
            u64 *box = rt_alloc(48, SCAN);
            m = (Map *)&box[1], frame = false;
            map_empty_in(m, desc(t), bits);
        }
        static const i64 sizes[] = {1, 2, 3, 5, 8, 9, 12, 16, 17, 20, 40};
        i64 n = below(sizes[below(11)] + 1), range = n * 2 < pool(t) ? n * 2 + 1 : pool(t);
        if (below(4) == 0) m->rest |= (u64)!set << 56, map_room(m, n); // (compiled programs say from the beginning whether there are values)
        m_clear(&MA);
        for (int turn = 0; turn < 2; turn++) {
            for (i64 i = 0; i < n; i++) {
                i64 id = below(range), v = below(1000);
                if (MA.pos[id] && below(3) == 0) { map_popOr(m, key(t, id), 0), m_pop(&MA, id); continue; }
                if (set) set_add(m, key(t, id));
                else map_set(m, key(t, id), value(v));
                m_set(t, &MA, id, v);
            }
            compare(t, m, &MA, set);
            if (below(30) == 0) rt_gc();
            bool was = frame && m == (Map *)place;
            m = moved(m);
            if (was) { // a value that the frame still had would never be collected
                for (int i = 4; i < 16; i++) { u64 w = ((u64 *)place)[i]; CHECK(w == 0 || w == 0x1111111111111111ull * (u64)(i + 1)); }
                map_drop((Map *)place);
                for (int i = 0; i < 16; i++) ((u64 *)place)[i] = 0x2222222222222222ull;
            }
            compare(t, m, &MA, set);
            for (i64 id = 0; id < range; id += 1 + below(3)) CHECK(has_nan(t, id) || map_has(m, key(t, id)) == (MA.pos[id] != 0));
            if (below(5) == 0) lists(t, m, &MA, set);
            if (below(4) == 0) m = map_copy(m), m_copy(t, &MB, &MA), m_copy(t, &MA, &MB);
        }
    }
}

static void m_pick(int t, Model *r, Model *s, Model *o, bool want) {
    m_clear(r);
    for (i64 i = 0; i < s->n; i++)
        if (!s->es[i].dead && (o->pos[s->es[i].id] != 0) == want) m_set(t, r, s->es[i].id, 0);
}

static void sets(int t, i64 ops) {
    static Model T;
    Map *a = map_new(desc(t), scalar(t), ATOMIC), *b = map_new(desc(t), scalar(t), ATOMIC), *c;
    m_clear(&MA), m_clear(&MB);
    i64 range = pool(t), grow = 50;
    for (i64 s = 0; s < ops; s++, step++) {
        if (s % 3000 == 0) {
            static const i64 r[] = {3, 6, 9, 12, 20, 40, 200, 2000, POOL};
            range = r[below(weak ? 7 : 9)];
            if (range > pool(t)) range = pool(t);
            grow = 10 + below(81);
            Map *m = a;
            a = b, b = m;
            T = MA, MA = MB, MB = T;
        }
        i64 id = below(range);
        bool there = MA.pos[id] != 0;
        u64 k = key(t, id);
        switch (below(100) < grow ? 0 : 1 + below(4)) {
        case 0:
            if (below(50) == 0) map_set(a, k, 0); // as json.c and table.c fill a set
            else set_add(a, k);
            m_set(t, &MA, id, 0);
            break;
        case 1:
            if (there) set_remove(a, k), m_pop(&MA, id);
            else {
                CHECK(TRY(set_remove(a, k)));
                expect(t, id, "set");
            }
            break;
        case 2:
            set_discard(a, k);
            if (there) m_pop(&MA, id);
            break;
        case 3:
            CHECK(map_has(a, k) == there);
            break;
        case 4: {
            i64 f = m_next(&MA, 0);
            if (f < 0) {
                CHECK(TRY(set_pop(a)));
                CHECK(strcmp(caught, "pop from an empty set") == 0);
            } else if (has_nan(t, MA.es[f].id)) {
                CHECK(TRY(set_pop(a)));
            } else {
                i64 e = MA.es[f].id;
                CHECK(same(t, set_pop(a), e)), m_pop(&MA, e);
            }
        }
        }
        if (s % 97 == 0 && below(1 + MA.n / 50) == 0) compare(t, a, &MA, true);
        if (MA.count > 2 * POOL) clear(a), m_clear(&MA);
        if (s % 4999 == 0) rt_gc();
        if (s % 1009 == 0 && below(1 + MA.n / 500) == 0) lists(t, a, &MA, true);
        if (s % 503 == 0) {
            switch (below(7)) {
            case 0: c = set_union(a, b), m_copy(t, &MC, &MA), m_update(t, &MC, &MB); break;
            case 1: c = set_intersection(a, b), m_pick(t, &MC, &MA, &MB, true); break;
            case 2: c = set_difference(a, b), m_pick(t, &MC, &MA, &MB, false); break;
            case 3: {
                static Model D;
                c = set_symmetric(a, b), m_pick(t, &MC, &MA, &MB, false), m_pick(t, &D, &MB, &MA, false), m_update(t, &MC, &D);
                break;
            }
            case 4: c = set_copy(a), m_copy(t, &MC, &MA); break;
            case 5: c = setFrom(map_keys(a), desc(t), scalar(t)), m_copy(t, &MC, &MA); break;
            default: c = set_copy(a), set_update(c, map_keys(b)), m_copy(t, &MC, &MA), m_update(t, &MC, &MB); break;
            }
            compare(t, c, &MC, true);
            for (int i = 0; i < 5; i++) { // the result goes on by itself
                i64 e = below(range);
                set_add(c, key(t, e)), m_set(t, &MC, e, 0);
            }
            compare(t, c, &MC, true), compare(t, a, &MA, true), compare(t, b, &MB, true);
            static Model D;
            m_pick(t, &D, &MA, &MB, true);
            CHECK(set_issubset(a, b) == (D.count == MA.count));
            CHECK(eqSet(a, b) == (D.count == MA.count && MA.count == MB.count));
            m_pick(t, &D, &MB, &MA, true);
            CHECK(set_issuperset(a, b) == (D.count == MB.count));
            c = set_copy(a), m_copy(t, &MC, &MA), m_pick(t, &D, &MC, &MA, true);
            CHECK(eqSet(c, a) == (D.count == MC.count)); // (not with a nan in it)
        }
    }
    compare(t, a, &MA, true);
}

// --- the hash ---
u64 rt_hash(Desc *d, u64 v);
static u64 pattern(int p, i64 i) {
    switch (p) {
    case 0: return (u64)i;
    case 1: return (u64)i << 20;
    case 2: return (u64)i << 44;
    case 3: return (u64)-i * 1000;
    case 4: return float_bits((f64)i);
    case 5: return float_bits((f64)i / 8);
    case 6: return (u64)i * 7919 % 500009;
    case 7: return (u64)rt_sprintf("%d", i);
    case 8: return (u64)rt_sprintf("/users/%d/orders?page=1&sort=name", i * 64);
    case 9: return (u64)rt_sprintf("client-%d", 100000 + i);
    case 10: return (u64)rt_sprintf("%d-client", 100000 + i);
    }
    u64 *t = rt_alloc(24, SCAN), x = (u64)i & 255, y = (u64)i >> 8;
    switch (p) { // two fields go into one multiplication
    case 11: t[0] = x, t[1] = y; break;
    case 12: t[0] = t[1] = (u64)i; break;
    case 13: t[0] = (u64)i << 32, t[1] = (u64)i; break;
    case 14: t[0] = (u64)i, t[1] = (u64)-i; break;
    case 15: t[0] = x << 56, t[1] = y << 48; break;
    case 16: t[0] = 0, t[1] = (u64)i * 4096; break;
    case 17: t[0] = x < y ? x : y, t[1] = x < y ? y + 1000 : x; break;
    case 18: t[0] = (u64)rt_sprintf("%d", x), t[1] = (u64)rt_sprintf("%d", y); break;
    case 19: t[0] = (u64)rt_sprintf("warehouse %d", x), t[1] = (u64)rt_sprintf("item number %d", y); break;
    case 20: t[0] = t[1] = (u64)rt_sprintf("%d", i); break;
    default: t[0] = t[1] = 5, t[2] = (u64)i;
    }
    return (u64)t;
}
static void hashes(void) {
    static u8 low[1 << 17], high[1 << 17], tag[1 << 16];
    what = "the hash";
    for (int p = 0; p < 22; p++) {
        Desc *d = p < 4 || p == 6 ? &D_int : p < 6 ? &D_float : p < 11 ? &D_str : p < 18 ? (Desc *)&D_ii : p < 21 ? (Desc *)&D_ss : (Desc *)&D_iii;
        i64 n = 1 << 16, a = 0, b = 0, c = 0;
        memset(low, 0, sizeof low), memset(high, 0, sizeof high), memset(tag, 0, sizeof tag);
        for (i64 i = 0; i < n; i++) {
            u64 h = rt_hash(d, pattern(p, i));
            a += !low[h & 0x1ffff], low[h & 0x1ffff] = 1;
            b += !high[h >> 47], high[h >> 47] = 1;
            c += !tag[(h & 0x1ff) << 7 | h >> 57], tag[(h & 0x1ff) << 7 | h >> 57] = 1;
        }
        step = p; // random numbers would take 51,573 of 131,072 places, and 41,427 of 65,536
        CHECK(a > 47000 && b > 47000 && c > 37000);
    }
}

// The index itself, for the same patterns: 57,000 entries in 131,072 slots. By chance 3 of 100 groups of 8 slots are empty and
// 5 are full; keys that went to the same places would leave far more empty.
static void slots(void) {
    what = "the index";
    for (int p = 0; p < 22; p++) {
        Desc *d = p < 4 || p == 6 ? &D_int : p < 6 ? &D_float : p < 11 ? &D_str : p < 18 ? (Desc *)&D_ii : p < 21 ? (Desc *)&D_ss : (Desc *)&D_iii;
        Map *m = map_new(d, SCAN, ATOMIC);
        for (i64 i = 0; i < 57000; i++) map_set(m, pattern(p, i), (u64)i);
        u32 isize = 1u << (m->rest >> 59), *idx = m->idx;
        i64 empty = 0, full = 0;
        step = p;
        CHECK(m->rest & MAP_LARGE && isize == 1 << 17);
        for (u32 g = 0; g < isize; g += 8) {
            int in_use = 0;
            for (u32 j = 0; j < 8; j++) in_use += idx[g + j] >> 31;
            empty += in_use == 0, full += in_use == 8;
        }
        CHECK(empty < isize / 8 * 6 / 100 && full < isize / 8 * 9 / 100);
    }
}

u64 map_packed(Map *m);
void map_pack(Map *m, u8 *out);
// A map packed into one block (the rows of tables: pack.c) has the same entries and nothing that points out of the block.
static void packs(void) {
    what = "packing";
    for (int t = 0; t < 2; t++)
        for (i64 n = 0; n < 50; n++)
            for (int how = 0; how < 6; how++) { // what is removed: nothing, all from the end, all from the beginning, all but one, every second, the first
                Map *m = map_new(t ? &D_str : &D_int, t ? SCAN : ATOMIC, ATOMIC);
                bool there[50] = {0};
#define KEY(i) (t ? (u64)rt_sprintf(i & 1 ? "a longer text %d" : "%d", (int)(i)) : (u64)(i) * 7)
                for (i64 i = 0; i < n; i++) map_set(m, KEY(i), (u64)i + 1), there[i] = true;
                for (i64 i = 0; i < n; i++) {
                    i64 j = how == 1 ? n - 1 - i : i;
                    if (how == 0 || (how == 3 && j == n / 2) || (how == 4 && j % 2) || (how == 5 && j)) continue;
                    CHECK(map_pop(m, KEY(j)) == (u64)j + 1), there[j] = false;
                }
                step = n * 100 + how * 10 + t;
                u64 size = map_packed(m), *b = malloc(size + 8);
                b[size / 8] = 0x1234567890abcdef;
                map_pack(m, (u8 *)b);
                Map *r = (Map *)b;
                CHECK(map_len(m) > 16 || size == map_packed(map_copy(m))); // no room for what is gone, nor for an index
                CHECK(size % 8 == 0 && b[size / 8] == 0x1234567890abcdef && map_len(r) == map_len(m));
                CHECK(map_len(m) ? !r->gone && !(r->rest & MAP_LARGE) == (map_len(m) <= 16) : !r->es && !r->tags && !(r->rest >> 59)); // pack.c looks for no pointers in an empty map
                for (i64 i = 0; i < n; i++) CHECK(map_has(r, KEY(i)) == there[i] && map_getOr(r, KEY(i), 0) == (there[i] ? (u64)i + 1 : 0));
                CHECK(map_len(m) == map_len(r)); // m is needed up to here: it holds the keys, the collector does not look into b
                free(b);
            }
#undef KEY
}

// --- what the collector reads ---
#ifdef PLAIN_ALLOC
static void kinds(void) {
    what = "the collector";
    for (int vals = 0; vals < 2; vals++) {
        Map *m = map_new(&D_int, ATOMIC, vals ? SCAN : ATOMIC);
        host_scan = 0, host_atomic = 0;
        for (i64 i = 0; i < 1000; i++) map_set(m, (u64)i, 0);
        for (i64 i = 0; i < 900; i++) map_pop(m, (u64)i);
        map_copy(m);
        CHECK(host_atomic > 0 && (vals ? host_scan >= 16000 : host_scan <= 200)); // only the copy itself
    }
    Map *s = map_new(&D_str, SCAN, ATOMIC);
    host_scan = 0;
    for (i64 i = 0; i < 1000; i++) set_add(s, (u64)rt_sprintf("%d", i));
    CHECK(host_scan >= 8000);
    s = map_new(&D_int, ATOMIC, ATOMIC);
    host_atomic = 0;
    for (i64 i = 0; i < 1000; i++) set_add(s, (u64)i);
    CHECK(host_atomic < 40000); // 8 bytes for an element, 4 for a slot, and what was thrown away while it grew
}
#endif

// A map with far more entries than the others, and one that lives long with few.
static void big(i64 n) {
    what = "many ints";
    Map *m = map_new(&D_int, ATOMIC, ATOMIC);
    for (step = 0; step < n; step++) map_set(m, (u64)step * 3, (u64)step);
    for (step = 0; step < n; step++) CHECK(map_getOr(m, (u64)step * 3, 1) == (u64)step && !map_has(m, (u64)step * 3 + 1));
    for (step = 0; step < n; step += 2) CHECK(map_pop(m, (u64)step * 3) == (u64)step);
    i64 e = 1;
    for (i64 i = 0; (i = map_next(m, i, n / 2)) >= 0; i++, e += 2) CHECK(map_key(m, i) == (u64)e * 3 && map_val(m, i) == (u64)e);
    CHECK(e == n + 1);
    what = "a stack and a queue";
    m = map_new(&D_int, ATOMIC, ATOMIC);
    for (i64 i = 0; i < 20; i++) map_set(m, (u64)i, 0);
    for (step = 0; step < n; step++) {
        map_set(m, (u64)step + 100, 1), map_pop(m, (u64)step + 100); // removed at the end
        map_set(m, (u64)-1 - (u64)step, 1), map_pop(m, step < 20 ? (u64)step : (u64)-1 - (u64)(step - 20)); // and at the beginning
    }
    CHECK(map_len(m) == 20);
    CHECK(map_places(m) <= 64 && ((u32 *)m->es)[-4] <= 128 && m->rest >> 59 <= 8); // (the room of a large map stands in front of its entries)
}

#ifdef PLAIN_ALLOC
// No memory for the entries or for the index: the error can be caught, and the map is as it was. A copy has room for as many
// entries as it holds, so that afterwards its index grows at other times than its entries.
static void no_room(void) {
    what = "no room";
    i64 failed = 0;
    for (i64 from = 0; from < 100; from++) {
        Map *m = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 i = 0; i < from; i++) map_set(m, (u64)i * 7, (u64)i);
        if (from) m = map_copy(m);
        for (i64 n = from; n < 500; n++)
            for (u64 most = 0;; most = most ? most * 2 : 64) {
                host_most = most;
                bool no = TRY(map_set(m, (u64)n * 7, (u64)n));
                host_most = ~0ull;
                CHECK(map_len(m) == n + !no);
                if (!no) break;
                failed++;
                for (i64 i = 0; i < n + 2; i++) CHECK(map_getOr(m, (u64)i * 7, 9999) == (i < n ? (u64)i : 9999));
            }
    }
    CHECK(failed > 1000);
    // While entries are removed: after a pop that fails the map is as it was, and the next one works.
    failed = 0;
    for (i64 from = 20; from < 2000; from = from * 5 / 4) {
        Map *m = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 i = 0; i < from; i++) map_set(m, (u64)i * 7, (u64)i);
        for (i64 i = 0; i < from; i++) {
            host_most = i ? 64 + below(4096) : 0; // (the first one needs memory to mark it)
            bool no = TRY(map_pop(m, (u64)i * 7));
            host_most = ~0ull;
            i64 seen = 0, len = map_len(m); // a loop sees just the entries there are
            for (i64 j = 0; (j = map_next(m, j, len)) >= 0; j++, seen++) CHECK(map_key(m, j) == (u64)(from - len + seen) * 7);
            CHECK(seen == len && ((List *)map_keys(m))->len == len);
            CHECK(len == from - i - !no && map_getOr(m, (u64)i * 7, 9999) == (no ? (u64)i : 9999));
            if (no) CHECK(map_pop(m, (u64)i * 7) == (u64)i);
            failed += no;
            CHECK(map_len(m) == from - i - 1 && !map_has(m, (u64)i * 7));
            for (i64 j = i + 1; j < from; j += 1 + j / 16) CHECK(map_getOr(m, (u64)j * 7, 9999) == (u64)j);
        }
    }
    CHECK(failed > 10);
}

// The same for keys that are pieces of a longer text or lie in the frame of a caller: the map copies them, and there is no
// memory for the copy. Each block that an insert asks for is refused in turn; then the same key comes again, or another one.
static bool no_room_for(int how, Map *m, Str *k, i64 v, i64 turn) { // (setjmp in the loops below: GCC reads their variables too early)
    host_fail = turn;
    bool no = how == 0 ? TRY(map_set(m, (u64)k, (u64)v)) : how == 1 ? TRY(map_setdefault(m, (u64)k, (u64)v)) : TRY(set_add(m, (u64)k));
    host_fail = 0;
    return no;
}
static void no_room_keys(void) {
    what = "no room for the copy of a key";
    static const i64 lens[] = {2, 7, 8, 48, 49};
    enum { MOST = 80 };
    u8 room[sizeof(TextPlace) + (u64)below(8)]; // of a size that the compiler does not know, as in frame_keys
    TextPlace *at = (TextPlace *)room;
    i64 failed = 0, done = 0;
    for (int how = 0; how < 3; how++) {
        for (int l = 0; l < 5; l++) {
            for (int again = 0; again < 2; again++) {
                i64 len = lens[l], n = 0, turn = 1, ids[MOST];
                Map *m = how == 2 ? map_new(&D_str, SCAN, ATOMIC) : map_new(&D_str, SCAN, SCAN);
                for (i64 id = 0; n < MOST; id += !again || turn == 1) {
                    step = id;
                    u8 *b;
                    Str *whole = str_buf(400, &b), *k = rt_alloc(sizeof(Str), SCAN);
                    memset(b, 'w', 400), memcpy(b + 100, &id, 2);
                    *k = (Str){len, whole->p + 100};
                    if (id % 3 == 2) {
                        memcpy(at->bytes, k->p, PLACE_TEXT);
                        at->s = (Str){len, len <= PLACE_TEXT ? at->bytes : k->p}, k = &at->s;
                    }
                    bool no = no_room_for(how, m, k, id, turn);
                    if (no) failed++, turn++;
                    else ids[n++] = id, turn = 1;
                    CHECK(map_len(m) == n && map_has(m, (u64)k) == !no);
                    i64 seen = 0;
                    for (i64 i = 0; (i = map_next(m, i, n)) >= 0; i++, seen++) {
                        Str *is = (Str *)map_key(m, i);
                        i64 x = 0;
                        CHECK(seen < n && is->len == len && !in_frame(is));
                        memcpy(&x, is->p, 2);
                        CHECK(x == ids[seen] && map_has(m, (u64)is) && (how == 2 || map_at(m, (u64)is) == (u64)x));
                    }
                    CHECK(seen == n);
                    if (!no && ++done % 4 == 0) { // it goes again, and nothing of it stays
                        if (how == 2) set_remove(m, (u64)k);
                        else CHECK(map_pop(m, (u64)k) == (u64)id);
                        CHECK(map_len(m) == --n && !map_has(m, (u64)k));
                    }
                }
            }
        }
    }
    CHECK(failed > 1000);
}
void map_spread(Map *m, const u64 *dead, i64 n);
// A row that gets its map back (parts.c) has it as before if there is no memory to give the entries their old places.
static void spread(void) {
    what = "spread";
    i64 failed = 0;
    for (int pair = 0; pair < 2; pair++)
        for (i64 n = 1; n < 200; n++)
            for (u64 most = 0;; most += 8 + most / 8) {
                step = n;
                Map *m = map_new(&D_int, ATOMIC, ATOMIC);
                u64 dead[4] = {0};
                for (i64 i = 0; i < n; i++) {
                    if (pair) map_set(m, (u64)i * 7, (u64)i);
                    else set_add(m, (u64)i * 7);
                    if (i % 7 == 3) dead[i >> 6] |= (u64)1 << (i & 63);
                }
                for (i64 i = 3; i < n; i += 7) set_discard(m, (u64)i * 7);
                u8 *b = malloc((u64)map_packed(m));
                map_pack(m, b);
                Map *c = (Map *)b;
                host_most = most;
                bool no = TRY(map_spread(c, dead, n));
                host_most = ~0ull;
                failed += no;
                i64 len = map_len(m), at = 0;
                for (int again = 0; again < 2; again++) { // and as before after every key was set once more
                    CHECK(map_len(c) == len);
                    for (i64 i = 0; i < n; i++) {
                        CHECK(map_has(c, (u64)i * 7) == (i % 7 != 3));
                        if (i % 7 == 3) continue;
                        if (!no) CHECK(map_key(c, i) == (u64)i * 7);
                        if (pair) CHECK(map_at(c, (u64)i * 7) == (u64)i), map_set(c, (u64)i * 7, (u64)i);
                        else set_add(c, (u64)i * 7);
                    }
                }
                for (i64 i = 0; (i = map_next(c, i, len)) >= 0; i++) at++;
                CHECK(at == len);
                free(b);
                if (!no) break;
            }
    CHECK(failed > 1000);
}
#endif

// Texts of 0 to 7 bytes are told apart by all their bytes and their length, wherever they lie: also at the end of the memory.
#include <sys/mman.h>
static void short_texts(void) {
    what = "short texts";
    static const u8 bytes[] = {0, 1, 'a', 0x80, 0xff};
    enum { MOST = 5 + 25 + 125 + 625 + 1 };
    static Str at_end[MOST + 40];
    u64 page = 16384;
    u8 *mem = mmap(0, (MOST + 40) * page * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    CHECK(mem != MAP_FAILED);
    Map *m = map_new(&D_str, SCAN, ATOMIC), *s = map_new(&D_str, SCAN, ATOMIC);
    i64 n = 0;
    for (i64 len = 0; len <= 7; len++) {
        i64 all = len == 0 ? 1 : len == 1 ? 5 : len == 2 ? 25 : len == 3 ? 125 : len == 4 ? 625 : 10;
        for (i64 i = 0; i < all; i++, n++) {
            u8 b[8];
            for (i64 j = 0, x = i; j < 7; j++, x /= 5) b[j] = len > 4 && j == i % 5 ? 'x' : bytes[(x + (len > 4 ? i / 5 : 0)) % 5];
            u8 *end = mem + (2 * n + 1) * page; // no page behind it can be read
            memcpy(end - len, b, (u64)len);
            mprotect(end, page, PROT_NONE);
            at_end[n] = (Str){len, end - len};
        }
    }
    for (i64 i = 0; i < n; i++) {
        step = i;
        Str *here = str_new(at_end[i].p, at_end[i].len), *there = &at_end[i];
        bool had = map_has(m, (u64)here);
        CHECK(map_has(m, (u64)there) == had && map_has(s, (u64)here) == had);
        map_set(m, (u64)(i & 1 ? here : there), (u64)i), set_add(s, (u64)(i & 1 ? there : here));
        CHECK(map_at(m, (u64)here) == (u64)i && map_at(m, (u64)there) == (u64)i && map_has(s, (u64)there));
        CHECK(rt_hash(&D_str, (u64)here) == rt_hash(&D_str, (u64)there));
        i64 same = 0;
        for (i64 j = 0; j < i; j++) same += at_end[j].len == here->len && !memcmp(at_end[j].p, here->p, (u64)here->len);
        CHECK(had == (same > 0));
    }
    CHECK(map_len(m) == map_len(s) && map_len(m) >= MOST);
    munmap(mem, (MOST + 40) * page * 2);
}

// A key that lies in the frame of a caller (escape.h) and is something else after the call: the map has a copy.
static void frame_keys(i64 most) {
    what = "keys in a frame";
    u8 room[(u64)most * 8]; // of a size that the compiler does not know: such a place is in the real stack also with the sanitizers
    CHECK(sizeof room >= sizeof(TextPlace));
    TextPlace *at = (TextPlace *)room;
    static const i64 lens[] = {1, 7, 8, 9, 16, 17, 48};
    for (int how = 0; how < 3; how++) {
        for (int l = 0; l < 7; l++) {
            Map *m = how == 2 ? map_new(&D_str, SCAN, ATOMIC) : map_new(&D_str, SCAN, SCAN);
            for (i64 i = 0; i < most && i < (l ? 1 << 30 : 200); i++) {
                step = i;
                i64 n = lens[l];
                memset(at->bytes, 'k', PLACE_TEXT), memcpy(at->bytes, &i, n < 8 ? (u64)n : 8);
                at->s = (Str){n, at->bytes};
                if (how == 0) map_set(m, (u64)&at->s, (u64)i);
                else if (how == 1) map_setdefault(m, (u64)&at->s, (u64)i);
                else set_add(m, (u64)&at->s);
                memset(room, 0xee, sizeof room);
                CHECK(map_len(m) == i + 1);
            }
            for (i64 i = 0; i < map_len(m); i++) {
                step = i;
                Str *k = (Str *)map_key(m, i);
                i64 n = lens[l], x = 0;
                CHECK(!in_frame(k) && k->len == n && !in_frame(k->p));
                memcpy(&x, k->p, n < 8 ? (u64)n : 8);
                CHECK(x == i && map_has(m, (u64)k) && (how == 2 || map_at(m, (u64)k) == (u64)i));
            }
        }
    }
}

// A key that is a short piece of a longer text gets its own bytes, so that the map does not keep the long text; one that has
// its bytes behind its head is kept as it is, and a long piece shares the bytes.
static void piece_keys(void) {
    what = "keys that are pieces";
    static const i64 lens[] = {0, 1, 2, 8, 9, 47, 48, 49, 200};
    for (int how = 0; how < 3; how++) {
        for (int l = 0; l < 9; l++) {
            i64 n = lens[l];
            Map *m = how == 2 ? map_new(&D_str, SCAN, ATOMIC) : map_new(&D_str, SCAN, SCAN);
            for (i64 i = 0; i < 40; i++) {
                step = i;
                u8 *b;
                Str *whole = str_buf(400, &b), *own = str_buf(n, &b), *piece = rt_alloc(sizeof(Str), SCAN);
                memset((u8 *)whole->p, 'w', 400), memset(b, 'w', (u64)n);
                if (n) ((u8 *)whole->p)[100] = b[0] = (u8)(i + 1);
                *piece = (Str){n, whole->p + 100};
                Str *k = i & 1 ? own : piece;
                i64 before = map_len(m);
                if (how == 0) map_set(m, (u64)k, (u64)i);
                else if (how == 1) map_setdefault(m, (u64)k, (u64)i);
                else set_add(m, (u64)k);
                if (map_len(m) == before) { // only the empty text comes again
                    CHECK(n == 0 && i > 0);
                    continue;
                }
                Str *is = (Str *)map_key(m, before);
                CHECK(is->len == n && !memcmp(is->p, own->p, (u64)n) && map_has(m, (u64)own) && map_has(m, (u64)piece));
                if (i & 1) CHECK(is == own);
                else if (n <= PLACE_TEXT) CHECK(n == 0 || (u64)(is->p - whole->p) >= 400);
                else CHECK(is == piece);
            }
        }
    }
}

// Maps with one entry, whose key is compared without any code or tag: with the same key and with keys that differ in little.
static void only(i64 turns) {
    for (int t = 0; t < KINDS; t++) {
        what = kind_name[t];
        for (step = 0; step < turns; step++) {
            i64 n = pool(t), i = below(step % 2 ? n : n < 300 ? n : 300), j = !below(4) ? i : below(4) ? (i + (below(2) ? 71 : below(2) ? 64 : 1) * below(9)) % n : below(n);
            i64 want = i == j && !has_nan(t, i);
            i64 kk = scalar(t) ? ATOMIC : SCAN;
            Map *m = below(4) ? map_empty(desc(t), map_bits(desc(t), kk, ATOMIC)) : map_new(desc(t), kk, ATOMIC); // in the heap, or in the frame, where it has room for 4
            map_set(m, key(t, i), 1);
            CHECK(map_len(m) == 1 && same(t, map_key(m, 0), i) && map_val(m, 0) == 1 && map_packed(m) == sizeof(Map));
            CHECK((map_has(m, key(t, j)) != 0) == want && map_getOr(m, key(t, j), 0) == (u64)want);
            switch (step % 4) {
            case 0:
                CHECK(map_popOr(m, key(t, j), 5) == (u64)(want ? 1 : 5) && map_len(m) == 1 - want);
                if (want) CHECK(m->rest & MAP_ONE ? !m->es && !m->tags : !m->es[0] && !m->es[1]); // the collector must not find it any more
                break;
            case 1: CHECK(map_setdefault(m, key(t, j), 2) == (u64)(want ? 1 : 2) && map_len(m) == 2 - want); break;
            case 2: map_set(m, key(t, j), 2), CHECK(map_len(m) == 2 - want && map_getOr(m, key(t, i), 0) == (u64)(want ? 2 : !has_nan(t, i))); break;
            case 3:
                m = map_empty(desc(t), map_bits(desc(t), kk, ATOMIC));
                set_add(m, key(t, i));
                CHECK((map_has(m, key(t, j)) != 0) == want);
                set_add(m, key(t, j)), CHECK(map_len(m) == 2 - want);
            }
            if (below(2)) clear(m);
        }
    }
}

static void corners(void) {
    what = "corners";
    Map *m = map_new(&D_float, ATOMIC, ATOMIC);
    u64 nan = float_bits((f64)NAN);
    map_set(m, float_bits(1), 1), map_find(m, float_bits(1)); // entry 0 is the one found last
    clear(m);
    map_set(m, nan, 1), map_set(m, nan, 2);
    CHECK(map_len(m) == 2 && map_val(m, 0) == 1 && map_val(m, 1) == 2);
    double a = now();
    i64 n = weak ? 100 : 100000;
    for (i64 i = 0; i < n; i++) map_set(m, nan, 3); // each has a place of its own, or this takes minutes
    CHECK(map_len(m) == n + 2 && now() - a < 10);
    // texts alike but for one byte, with the same hash; runs with random keys seldom compare such
    for (i64 n = 1; n < 40; n++)
        for (i64 i = 0; i < n; i++) {
            u8 x[40], y[40];
            memset(x, 'a', 40), memset(y, 'a', 40), y[i] = 'b';
            m = map_new(&D_str, SCAN, ATOMIC);
            map_set(m, (u64)str_new(x, n), 1);
            CHECK(map_has(m, (u64)str_new(x, n)) && !map_has(m, (u64)str_new(y, n)) && !map_has(m, (u64)str_new(x, n - 1)));
        }

    // LIFO shrink from indexed (>= 9) to < SMALL (0..7) then tombstone churn: maps and sets, without and with dead entries
    for (int is_set = 0; is_set < 2; is_set++) {
        for (i64 target = 0; target < 8; target++) {
            static const i64 starts[2] = {9, 20};
            for (int si = 0; si < 2; si++) {
                i64 start = starts[si];
                Map *x = map_new(&D_int, ATOMIC, ATOMIC);
                for (i64 i = 0; i < start; i++) {
                    if (is_set) set_add(x, (u64)i);
                    else map_set(x, (u64)i, (u64)(i * 10 + 1));
                }
                for (i64 i = start - 1; i >= target; i--) {
                    if (is_set) set_remove(x, (u64)i);
                    else CHECK(map_pop(x, (u64)i) == (u64)(i * 10 + 1));
                }
                // also test a copy taken while indexed with n < SMALL and tombstones
                Map *copies[2] = {x, map_copy(x)};
                for (int ci = 0; ci < 2; ci++) {
                    Map *c = copies[ci];
                    for (i64 k = 0; k < 100; k++) {
                        u64 ck = (u64)(1000 + k);
                        if (is_set) set_add(c, ck);
                        else map_set(c, ck, (u64)(k + 7));
                        CHECK(map_len(c) == target + 1 && map_has(c, ck));
                        if (!is_set) CHECK(map_at(c, ck) == (u64)(k + 7));
                        for (i64 j = 0; j < target; j++) {
                            CHECK(map_has(c, (u64)j));
                            if (!is_set) CHECK(map_at(c, (u64)j) == (u64)(j * 10 + 1));
                        }
                        if (is_set) set_remove(c, ck);
                        else CHECK(map_pop(c, ck) == (u64)(k + 7));
                        CHECK(!map_has(c, ck) && map_len(c) == target);
                    }
                    // grow back past SMALL after dropping to small mode
                    for (i64 k = 0; k < 12; k++) {
                        u64 ck = (u64)(2000 + k);
                        if (is_set) set_add(c, ck);
                        else map_set(c, ck, (u64)(k + 100));
                    }
                    CHECK(map_len(c) == target + 12);
                    for (i64 j = 0; j < target; j++) CHECK(map_has(c, (u64)j));
                    for (i64 k = 0; k < 12; k++) CHECK(map_has(c, (u64)(2000 + k)));
                }
            }
            // with dead entries in the middle (n == target, even indices < target removed so 0 is dead when target >= 1)
            if (target > 0) {
                Map *x = map_new(&D_int, ATOMIC, ATOMIC);
                for (i64 i = 0; i < 16; i++) {
                    if (is_set) set_add(x, (u64)i);
                    else map_set(x, (u64)i, (u64)(i * 10 + 3));
                }
                i64 live_n = target;
                for (i64 j = 0; j < target; j += 2) {
                    if (is_set) set_remove(x, (u64)j);
                    else CHECK(map_pop(x, (u64)j) == (u64)(j * 10 + 3));
                    live_n--;
                }
                for (i64 i = 15; i >= target; i--) {
                    if (is_set) set_remove(x, (u64)i);
                    else CHECK(map_pop(x, (u64)i) == (u64)(i * 10 + 3));
                }
                for (i64 k = 0; k < 100; k++) {
                    u64 ck = (u64)(1000 + k);
                    if (is_set) set_add(x, ck);
                    else map_set(x, ck, (u64)(k + 5));
                    CHECK(map_len(x) == live_n + 1 && map_has(x, ck) && !map_has(x, 0));
                    if (!is_set) CHECK(map_at(x, ck) == (u64)(k + 5));
                    for (i64 j = 0; j < target; j++) {
                        CHECK(map_has(x, (u64)j) == (j % 2 == 1));
                        if (!is_set && j % 2 == 1) CHECK(map_at(x, (u64)j) == (u64)(j * 10 + 3));
                    }
                    if (is_set) set_remove(x, ck);
                    else CHECK(map_pop(x, ck) == (u64)(k + 5));
                    CHECK(!map_has(x, ck) && !map_has(x, 0) && map_len(x) == live_n);
                }
                // verify iteration order in small mode with dead entries, then grow back to indexed
                i64 idx = 0, seen = 0;
                for (i64 j = 1; j < target; j += 2) {
                    idx = map_next(x, idx, live_n);
                    CHECK(idx == j && map_key(x, idx) == (u64)j);
                    idx++, seen++;
                }
                CHECK(seen == live_n && map_next(x, idx, live_n) == -1);
                for (i64 k = 0; k < 10; k++) {
                    u64 ck = (u64)(3000 + k);
                    if (is_set) set_add(x, ck);
                    else map_set(x, ck, (u64)k);
                }
                CHECK(map_len(x) == live_n + 10 && !map_has(x, 0));
                for (i64 j = 0; j < target; j++) CHECK(map_has(x, (u64)j) == (j % 2 == 1));
                for (i64 k = 0; k < 10; k++) CHECK(map_has(x, (u64)(3000 + k)));
            }
        }
    }
    // string keys: LIFO shrink with middle dead entries + churn (catches any false SWAR hit on NULL dead key)
    {
        Map *x = map_new(&D_str, SCAN, ATOMIC);
        for (i64 i = 0; i < 12; i++) map_set(x, (u64)rt_sprintf("k%d", i), (u64)i);
        map_pop(x, (u64)rt_sprintf("k%d", 0));
        map_pop(x, (u64)rt_sprintf("k%d", 2));
        for (i64 i = 11; i >= 4; i--) map_pop(x, (u64)rt_sprintf("k%d", i));
        for (i64 k = 0; k < 100; k++) {
            Str *sk = rt_sprintf("c%d", k);
            map_set(x, (u64)sk, (u64)k);
            CHECK(map_len(x) == 3 && map_at(x, (u64)sk) == (u64)k);
            CHECK(map_at(x, (u64)rt_sprintf("k%d", 1)) == 1 && map_at(x, (u64)rt_sprintf("k%d", 3)) == 3);
            CHECK(!map_has(x, (u64)rt_sprintf("k%d", 0)) && !map_has(x, (u64)rt_sprintf("k%d", 2)));
            CHECK(map_pop(x, (u64)sk) == (u64)k);
        }
    }

    // map_keys on K_BOOL: must allocate esz == 1 with exact byte contents
    {
        extern void list_extend(List *l, List *m);
        Map *bm = map_new(&D_bool, ATOMIC, ATOMIC);
        List *ks = map_keys(bm);
        CHECK(ks->esz == 1 && ks->len == 0 && ks->kind == ATOMIC);
        map_set(bm, 0, 45), map_set(bm, 1, 74);
        ks = map_keys(bm);
        CHECK(ks->esz == 1 && ks->len == 2 && ks->kind == ATOMIC);
        CHECK(((u8 *)ks->data)[0] == 0 && ((u8 *)ks->data)[1] == 1);
        List *extra = list_new(4, 1, ATOMIC);
        ((u8 *)extra->data)[0] = 1, ((u8 *)extra->data)[1] = 0, ((u8 *)extra->data)[2] = 1, ((u8 *)extra->data)[3] = 0;
        list_extend(ks, extra);
        CHECK(ks->len == 6 && ((u8 *)ks->data)[0] == 0 && ((u8 *)ks->data)[1] == 1 && ((u8 *)ks->data)[2] == 1 && ((u8 *)ks->data)[3] == 0 && ((u8 *)ks->data)[4] == 1 && ((u8 *)ks->data)[5] == 0);
        map_pop(bm, 0); // dead entry at 0, only true remains
        ks = map_keys(bm);
        CHECK(ks->esz == 1 && ks->len == 1 && ((u8 *)ks->data)[0] == 1);
        Map *bs = map_new(&D_bool, ATOMIC, ATOMIC);
        set_add(bs, 1), set_add(bs, 0);
        ks = map_keys(bs);
        CHECK(ks->esz == 1 && ks->len == 2 && ks->kind == ATOMIC);
        CHECK(((u8 *)ks->data)[0] == 1 && ((u8 *)ks->data)[1] == 0);
    }

    // s |= t with an empty s: it stays a set (its entries are keys alone: `pair`, offset 53 in Map, is 0)
    for (int strings = 0; strings < 2; strings++) {
        Desc *d = strings ? &D_str : &D_int;
        Map *t = map_new(d, strings ? SCAN : ATOMIC, ATOMIC), *u = map_new(d, strings ? SCAN : ATOMIC, ATOMIC);
        for (i64 i = 0; i < 40; i++) set_add(t, strings ? (u64)rt_sprintf("%d", i) : (u64)i);
        map_update(u, t);
        CHECK(map_len(u) == 40 && eqSet(u, t) && eqSet(t, u));
        CHECK(((u8 *)u)[53] == 0 && ((u8 *)t)[53] == 0);
        map_update(u, u);
        CHECK(map_len(u) == 40 && eqSet(u, t));
    }

    // a stack: what is removed at the end leaves marks in the index only, and they must not fill it
    {
        Map *x = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 i = 0; i < 20; i++) map_set(x, (u64)i, 1);
        for (i64 i = 100; i < 20000; i += 10) {
            for (i64 j = 0; j < 10; j++) map_set(x, (u64)(i + j), 1);
            for (i64 j = 9; j >= 0; j--) CHECK(map_pop(x, (u64)(i + j)) == 1 && !map_has(x, (u64)(i + j)));
            CHECK(map_len(x) == 20);
        }
    }
    // a set that was begun as a map (json.c, table.c) stays whole when it goes on as a set, and the other way round
    for (int strings = 0; strings < 2; strings++)
        for (int first = 0; first < 2; first++) {
            Map *x = map_new(strings ? &D_str : &D_int, strings ? SCAN : ATOMIC, ATOMIC);
            for (i64 i = 0; i < 60; i++) {
                u64 k = strings ? (u64)rt_sprintf("%d", (int)i) : (u64)i;
                if ((i / 5 % 2 == 0) == first) map_set(x, k, 0);
                else set_add(x, k);
                if (i > 10) set_add(x, k), map_set(x, k, 0);
                CHECK(map_len(x) == i + 1);
                for (i64 j = 0; j <= i; j++) CHECK(map_has(x, strings ? (u64)rt_sprintf("%d", (int)j) : (u64)j));
            }
            for (i64 i = 0; i < 60; i++) CHECK(set_pop(x) != 0 || (!strings && i == 0));
            CHECK(map_len(x) == 0);
        }
    // after map_clear nothing is found that was there before, whether the map was small or had an index
    for (int strings = 0; strings < 2; strings++)
        for (i64 size = 1; size <= 40; size++) {
#define KEY(i) (strings ? (u64)rt_sprintf("%d", (int)(i)) : (u64)(i))
            Map *cm = map_new(strings ? &D_str : &D_int, strings ? SCAN : ATOMIC, ATOMIC);
            for (i64 i = 0; i < size; i++) map_set(cm, KEY(i), (u64)i);
            CHECK(map_find(cm, KEY(size - 1)) != 0);
            clear(cm);
            CHECK(map_len(cm) == 0 && map_next(cm, 0, 0) == -1);
            for (i64 i = 0; i < size; i++) CHECK(!map_has(cm, KEY(i)) && map_find(cm, KEY(i)) == 0);
            map_set(cm, KEY(size), 301);
            CHECK(map_len(cm) == 1 && map_at(cm, KEY(size)) == 301 && !map_has(cm, KEY(0)) && map_getOr(cm, KEY(0), 5) == 5);
#undef KEY
        }
}

int main(int argc, char **argv) {
    host_init(__builtin_frame_address(0));
    volatile i64 np = PLACES + 1; u8 room_of_places[np * 128]; memset(room_of_places, 0, (u64)np * 128); places = room_of_places;
    i64 ops = argc > 1 ? atoll(argv[1]) : 1000000;
    rnd_s = argc > 2 ? (u64)atoll(argv[2]) : 1;
    if (ops == 0) { // a number that must be another one in every process
        printf("%llx\n", (unsigned long long)rt_hash(&D_int, 1));
        return 0;
    }
    D_is.kind = D_tf.kind = K_TUPLE, D_is.n = D_tf.n = 2;
    D_is.a[0] = &D_int, D_is.a[1] = &D_str, D_tf.a[0] = (Desc *)&D_is, D_tf.a[1] = &D_float;
    for (u64 i = 0; i < 64; i++) variant[i] = i;
    D_set.kind = K_SET, D_map.kind = K_MAP;
    D_ii.kind = K_TUPLE, D_ii.n = 2, D_ii.a[0] = D_ii.a[1] = &D_int;
    D_if.kind = D_iii.kind = K_TUPLE, D_if.n = 2, D_iii.n = 3, D_if.a[0] = D_iii.a[0] = D_iii.a[1] = D_iii.a[2] = &D_int, D_if.a[1] = &D_float;
    D_ss.kind = D_7.kind = D_8.kind = K_TUPLE, D_ss.n = 2, D_7.n = 7, D_8.n = 8, D_ss.a[0] = D_ss.a[1] = &D_str;
    for (int i = 0; i < 8; i++) D_7.a[i] = D_8.a[i] = mixed[i] == 's' ? &D_str : mixed[i] == 'i' ? &D_int : &D_bool;
    hashes(), slots(), short_texts(), packs(), frame_keys(300), piece_keys();
    if (argc > 3) map_weak(), weak = true; // a third argument
    corners();
#ifdef PLAIN_ALLOC
    kinds();
    if (!weak) big(20000);
    no_room(), no_room_keys();
    spread();
#else
    if (!weak) big(1000000);
#endif
    static struct { i64 n; Str *name; } one; // every variant of the enum is called V
    Desc *e = calloc(1, sizeof(Desc) + 70 * 8);
    one.name = calloc(1, sizeof(Str)), one.name->len = 1, one.name->p = (const u8 *)"V";
    e->kind = K_ENUM, e->n = 60;
    for (int i = 0; i < 60; i++) e->args[1 + i] = (Desc *)&one;
    D_ibe.kind = K_TUPLE, D_ibe.n = 3, D_ibe.a[0] = &D_int, D_ibe.a[1] = &D_bool, D_ibe.a[2] = e;
    only(ops < 6000 ? 300 : ops > 400000 ? 20000 : ops / 20);
    for (int t = 0; t < KINDS; t++) {
        what = kind_name[t], step = 0;
        if (t == ENUM) {
            D_set.a[0] = D_map.a[0] = e;
        } else D_set.a[0] = D_map.a[0] = desc(t);
        for (int s = 0; s < 2; s++) {
            strs = s, D_map.a[1] = strs ? &D_str : &D_int;
            maps(t, ops / 2);
            moves(t, ops / 100);
        }
        sets(t, ops);
        printf("%s: ok\n", what);
    }
    for (i64 i = 0; i < nplaces; i++) { Map *m = (Map *)(places + 128 * i); bool some = m->rest >> 59; map_drop(m), map_drop(m); dropped += some; CHECK(m->rest >> 59 == 0 && !m->tags && (!m->es || (!some && m->es == (u64 *)(m + 1)))); }
    printf("maps in the frame: %lld, with entries at the end %lld\n", (long long)nplaces, (long long)dropped);
    printf("MAP OK\n");
    return 0;
}
