// Tables in memory: rows ordered by id, an index from values to rows for every column that is searched, the checks of
// a change, and undoing. It behaves as runtime/table.go. What is written to the disk is in journal.c.
#include "table.h"
#include "journal.h"
#include "strings.h"
#include "sys.h"

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has;
extern bool rt_arena_on;
_Noreturn void failStatus(i64 status, Str *msg);
u64 rt_hash(Desc *d, u64 v);
i64 strEq(Str *a, Str *b);
List *list_copy(List *l);
void *map_copy(void *m);
typedef struct Map { // the beginning of the struct in map.c
    i64 count, n, cap;
    void *es;
    i64 *idx;
    i64 isize, used;
    Desc *kd;
    i64 kkind, vkind;
} Map;
void *map_new(Desc *kd, i64 kkind, i64 vkind);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 i);
u64 map_val(void *m, i64 i);
Str *showInt(i64 v);
void map_set(void *m, u64 k, u64 v);
void set_add(void *s, u64 x);

// Prototype (mc-proto): with mc_on the tables are in memory that several processes share (mc_store.h). The functions below
// stay the same; what finds, files and removes rows goes there.
bool mc_on;
struct Table;
static u64 *mc_by_id(struct Table *t, i64 id);
static void mc_put(struct Table *t, u64 *r);
static void mc_take(struct Table *t, u64 *r);
static void mc_move(struct Table *t, u64 *from, u64 *to);
static void mc_link(struct Table *t, u64 *r, bool add);
static void mc_own(struct Table *t, u64 *r, u64 *was);
static void mc_restore(struct Table *t, u64 *r, u64 *from);
static void mc_noting(struct Table *t, u64 *r);
static void mc_write(void);
#ifdef MC_CHECK
static void mc_check(const char *at);
#else
#define mc_check(at) ((void)0)
#endif
static void mc_need(void);
static i64 *mc_last_of(struct Table *t);
static u64 *mc_row_new(struct Table *t);
static void mc_unmade(u64 *r);
static void mc_undone(void);
i64 mc_commit(void);
static u64 *mc_find(struct Table *t, i64 n, const u64 *conds);
static List *mc_all(struct Table *t, i64 n, const u64 *conds);
static List *mc_list(struct Table *t);
static i64 mc_count(struct Table *t, i64 n, const u64 *conds);
static u64 *mc_next(struct Table *t, i64 *pos);
static Str *mc_conflict(struct Table *t, u64 *r);

static _Noreturn void refuse(i64 status, Str *m) {
    if (status < 0) fail(m);
    failStatus(status, m);
}

static void *reserve(void *p, i64 n, i64 *cap, i64 size, i64 need) {
    if (n + need <= *cap) return p;
    i64 c = *cap ? *cap * 2 : 8;
    while (c < n + need) c *= 2;
    void *b = rt_alloc(c * size, SCAN);
    if (n) memcpy(b, p, n * size);
    *cap = c;
    return b;
}

static void *grown(void *p, i64 n, i64 *cap, i64 size) { return reserve(p, n, cap, size, 1); }

typedef struct DescSet {
    Desc **p;
    i64 n, cap;
    Desc *init[64];
} DescSet;

static bool dset_add(DescSet *s, Desc *d) {
    for (i64 i = 0; i < s->n; i++)
        if (s->p[i] == d) return false;
    if (s->n == s->cap) {
        i64 c = s->cap * 2;
        Desc **b = rt_alloc(c * sizeof(Desc *), SCAN);
        memcpy(b, s->p, s->n * sizeof(Desc *));
        s->p = b, s->cap = c;
    }
    s->p[s->n++] = d;
    return true;
}

typedef struct DescCache {
    Desc *d;
    bool has;
} DescCache;

static DescCache *copy_cache;
static i64 ncopy_cache, capcopy_cache;

// --- values ---

static bool boxed(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_OPT; }

static bool needs_copy(Desc *d, DescSet *seen) {
    switch (d->kind) {
    case K_LIST: case K_SET: case K_MAP: case K_STRUCT:
        return true;
    case K_OPT:
        return needs_copy(d->args[0], seen);
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (needs_copy(d->args[i], seen)) return true;
        return false;
    case K_ENUM:
        if (!dset_add(seen, d)) return false;
        for (i64 v = 0; v < d->n; v++) {
            Variant *k = (Variant *)d->args[1 + v];
            for (i64 i = 0; i < k->n; i++)
                if (needs_copy(k->args[i], seen)) return true;
        }
        return false;
    }
    return false;
}

// copies reports whether a value holds anything that could be changed (including mutable payloads inside enums).
static bool copies(Desc *d) {
    switch (d->kind) {
    case K_LIST: case K_SET: case K_MAP: case K_STRUCT:
        return true;
    case K_OPT: case K_TUPLE: case K_ENUM:
        break;
    default:
        return false;
    }
    for (i64 i = 0; i < ncopy_cache; i++)
        if (copy_cache[i].d == d) return copy_cache[i].has;
    bool was = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = was;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    DescSet seen = {0, 0, 64, {0}};
    seen.p = seen.init;
    bool has = needs_copy(d, &seen);
    copy_cache = grown(copy_cache, ncopy_cache, &capcopy_cache, sizeof(DescCache));
    copy_cache[ncopy_cache++] = (DescCache){d, has};
    rt_try_leave(&f);
    rt_arena_on = was;
    return has;
}

static Desc *field_desc(Desc *d, i64 i) { return d->args[2 + 2 * i]; }

typedef struct CopyWork {
    Desc *d;  // 0 for a finish-map step
    u64 v;    // value to copy, or count for finish-map
    u64 *dst; // where to store the result, or (u64 *)to Map for finish-map
    u64 *ks, *vs;
} CopyWork;

typedef struct CopyStack {
    CopyWork *p;
    i64 n, cap;
    CopyWork init[16];
} CopyStack;

static void copy_push(CopyStack *s, CopyWork w) {
    if (s->n == s->cap) {
        i64 c = s->cap * 2;
        CopyWork *b = rt_alloc(c * sizeof(CopyWork), SCAN);
        memcpy(b, s->p, s->n * sizeof(CopyWork));
        s->p = b, s->cap = c;
    }
    s->p[s->n++] = w;
}

// Iterative deep copy: with keep=true (arena mode) copies everything out of the request arena, including strings, bigs
// and enums; with keep=false copies only mutable containers. Never overflows the C stack on arbitrarily nested values.
static u64 copy_val(Desc *root_d, u64 root_v, bool keep) {
    if (!keep) {
        if (!copies(root_d)) return root_v;
    } else {
        switch (root_d->kind) {
        case K_INT: case K_FLOAT: case K_BOOL: return root_v;
        case K_STR: return (u64)str_new(((Str *)root_v)->p, ((Str *)root_v)->len);
        case K_BIG: {
            Big *b = (Big *)root_v, *c = rt_alloc(sizeof(Big) + 8 * b->n, ATOMIC);
            memcpy(c, b, sizeof(Big) + 8 * b->n);
            return (u64)c;
        }
        }
    }
    u64 out = 0;
    CopyStack st = {0, 0, 16, {{0}}};
    st.p = st.init;
    copy_push(&st, (CopyWork){root_d, root_v, &out, 0, 0});
    while (st.n > 0) {
        CopyWork w = st.p[--st.n];
        if (!w.d) {
            void *m = (void *)w.dst;
            for (i64 i = 0; i < (i64)w.v; i++) {
                if (w.vs) map_set(m, w.ks[i], w.vs[i]);
                else set_add(m, w.ks[i]);
            }
            continue;
        }
        Desc *d = w.d;
        u64 v = w.v;
        if (!keep && !copies(d)) {
            *w.dst = v;
            continue;
        }
        switch (d->kind) {
        case K_STR:
            *w.dst = (u64)str_new(((Str *)v)->p, ((Str *)v)->len);
            break;
        case K_BIG: {
            Big *b = (Big *)v, *c = rt_alloc(sizeof(Big) + 8 * b->n, ATOMIC);
            memcpy(c, b, sizeof(Big) + 8 * b->n);
            *w.dst = (u64)c;
            break;
        }
        case K_LIST: {
            List *l = list_copy((List *)v);
            *w.dst = (u64)l;
            if (keep ? l->kind == SCAN : copies(d->args[0]))
                for (i64 i = l->len - 1; i >= 0; i--) copy_push(&st, (CopyWork){d->args[0], ((u64 *)l->data)[i], &((u64 *)l->data)[i], 0, 0});
            break;
        }
        case K_SET:
        case K_MAP: {
            Map *from = (Map *)v;
            if (!keep && !copies(d->args[0]) && (d->kind == K_SET || !copies(d->args[1]))) {
                *w.dst = (u64)map_copy(from);
                break;
            }
            Map *to = map_new(from->kd, from->kkind, from->vkind);
            *w.dst = (u64)to;
            if (from->count > 0) {
                u64 *ks = rt_alloc(8 * from->count, from->kkind);
                u64 *vs = d->kind == K_MAP ? rt_alloc(8 * from->count, from->vkind) : 0;
                copy_push(&st, (CopyWork){0, (u64)from->count, (u64 *)to, ks, vs});
                i64 k = 0;
                for (i64 i = map_next(from, 0, from->count); i >= 0; i = map_next(from, i + 1, from->count), k++) {
                    if (keep || copies(d->args[0])) copy_push(&st, (CopyWork){d->args[0], map_key(from, i), &ks[k], 0, 0});
                    else ks[k] = map_key(from, i);
                    if (vs) copy_push(&st, (CopyWork){d->args[1], map_val(from, i), &vs[k], 0, 0});
                }
            }
            break;
        }
        case K_OPT:
            if (v == 0) {
                *w.dst = 0;
            } else if (boxed(d->args[0])) {
                u64 *b = rt_box(0);
                *w.dst = (u64)b;
                copy_push(&st, (CopyWork){d->args[0], *(u64 *)v, b, 0, 0});
            } else {
                copy_push(&st, (CopyWork){d->args[0], v, w.dst, 0, 0});
            }
            break;
        case K_TUPLE: {
            u64 *t = rt_alloc(8 * (d->n ? d->n : 1), SCAN);
            *w.dst = (u64)t;
            for (i64 i = d->n - 1; i >= 0; i--) copy_push(&st, (CopyWork){d->args[i], ((u64 *)v)[i], &t[i], 0, 0});
            break;
        }
        case K_STRUCT: {
            u64 *s = rt_alloc(8 * (d->n ? d->n : 1), SCAN);
            *w.dst = (u64)s;
            for (i64 i = d->n - 1; i >= 0; i--) copy_push(&st, (CopyWork){field_desc(d, i), ((u64 *)v)[i], &s[i], 0, 0});
            break;
        }
        case K_ENUM: {
            u64 *e = (u64 *)v;
            Variant *k = (Variant *)d->args[1 + e[0]];
            if (k->n == 0) {
                *w.dst = v;
                break;
            }
            if (!keep) {
                bool mut = false;
                for (i64 i = 0; i < k->n && !mut; i++) mut = copies(k->args[i]);
                if (!mut) {
                    *w.dst = v;
                    break;
                }
            }
            u64 *c = rt_alloc(8 * (1 + k->n), SCAN);
            c[0] = e[0];
            *w.dst = (u64)c;
            for (i64 i = k->n - 1; i >= 0; i--) copy_push(&st, (CopyWork){k->args[i], e[1 + i], &c[1 + i], 0, 0});
            break;
        }
        default:
            *w.dst = v;
        }
    }
    return out;
}

u64 value_copy(Desc *d, u64 v) { return copy_val(d, v, false); }

// value_keep is value_copy for a value that comes from the memory of a request, which is gone after the answer: nothing of
// the copy lies there, texts and other values that cannot change included. rt_arena_on is off while it runs.
static u64 value_keep(Desc *d, u64 v) { return copy_val(d, v, true); }

// --- a row and what is kept about it ---

// A row is allocated with a few words in front of the columns.
enum { H_SAVED, H_NOTED, H_WAS, H_VER, HEAD }; // the transaction that has saved and noted it; what it was before the change that goes on
#define HEADER(r) ((r) - HEAD)

static Row row_new(i64 ncols) { return (u64 *)rt_alloc(8 * (HEAD + ncols), SCAN) + HEAD; }

// --- indexes ---

// The rows with one value in a column, in the order of ids.
typedef struct Slot {
    u64 h; // the hash with the top bit set, or 0 for a slot that was never used
    u64 key;
    Row *rows; // 0 while there is only one
    Row one;
    i64 n, cap;
} Slot;

typedef struct Index {
    Desc *d;
    Slot *s;
    i64 size, used;
} Index;

typedef struct Table {
    TableDecl *d;
    Row *rows;
    i64 n, cap;
    i64 last; // the highest id ever used
    Index **index; // per column, 0 until it is first searched
    bool deep;     // a column holds something that could be changed
    i64 no;        // its place among the tables (mc_store.h)
    i64 npointers; // columns of any table that refer to this one
    struct Pointer { struct Table *from; i64 col; bool cascade; } *pointers;
} Table;

static ProgramDecl *program;
static Table **all_tables; // keeps Table structs reachable for GC (TableDecl lives in program data, outside roots)
static bool data_is_open;
bool tables_migrating; // rules are not checked while migrates run (schema.c)
bool tables_in_test;

#define TOP ((u64)1 << 63)

static u64 hash_of(Desc *d, u64 v) {
    if (d->kind == K_OPT) {
        if (v == 0) return TOP | 1;
        return hash_of(d->args[0], boxed(d->args[0]) ? *(u64 *)v : v);
    }
    return rt_hash(d, v) | TOP;
}

// Reports whether v == v (false for NaN and any value holding NaN, or a function).
// Non-reflexive values can never match a lookup or unique check, so indexes never store slots for them.
static bool reflexive(Desc *d, u64 v) {
    switch (d->kind) {
    case K_INT: case K_BOOL: case K_STR: case K_BIG: case K_STRUCT:
        return true;
    case K_FLOAT: {
        f64 f = bits_float(v);
        return f == f;
    }
    case K_OPT:
        return v == 0 || reflexive(d->args[0], boxed(d->args[0]) ? *(u64 *)v : v);
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (!reflexive(d->args[i], ((u64 *)v)[i])) return false;
        return true;
    case K_ENUM: {
        u64 *e = (u64 *)v;
        Variant *k = (Variant *)d->args[1 + e[0]];
        for (i64 i = 0; i < k->n; i++)
            if (!reflexive(k->args[i], e[1 + i])) return false;
        return true;
    }
    case K_LIST: {
        List *l = (List *)v;
        for (i64 i = 0; i < l->len; i++)
            if (!reflexive(d->args[0], list_get(l, i))) return false;
        return true;
    }
    case K_FN:
        return false;
    default:
        return rt_eq(d, v, v) != 0;
    }
}

// A value that is there is found without allocating: undoing and moving a row that has room (index_room) never fail.
// Returns 0 (even when make is true) for non-reflexive values like NaN, which are never stored in indexes.
static Slot *index_find(Index *x, u64 v, bool make) {
    if (!reflexive(x->d, v)) return 0;
    u64 h = hash_of(x->d, v);
    for (i64 at = h & (x->size - 1); x->size; at = (at + 1) & (x->size - 1)) {
        Slot *s = &x->s[at];
        if (s->h == 0) break;
        if (s->h == h && rt_eq(x->d, s->key, v)) return s;
    }
    if (!make) return 0;
    if ((x->used + 1) * 2 > x->size) {
        Index big = {x->d, 0, 16, 0};
        i64 live = 0;
        for (i64 i = 0; i < x->size; i++) live += x->s[i].n > 0;
        while (big.size < live * 4) big.size *= 2;
        big.s = rt_alloc(big.size * sizeof(Slot), SCAN);
        for (i64 i = 0; i < x->size; i++) {
            if (x->s[i].n == 0) continue; // a value that no row has any more
            i64 at = x->s[i].h & (big.size - 1);
            while (big.s[at].h) at = (at + 1) & (big.size - 1);
            big.s[at] = x->s[i], big.used++;
        }
        *x = big;
    }
    for (i64 at = h & (x->size - 1);; at = (at + 1) & (x->size - 1)) {
        Slot *s = &x->s[at];
        if (s->h == 0) {
            s->h = h, s->key = v, x->used++;
            return s;
        }
    }
}

static Row *slot_rows(Slot *s) { return s->rows ? s->rows : &s->one; }

static i64 position(Row *rows, i64 n, i64 id) { // of the first row whose id is not below
    if (n > 0 && (i64)rows[n - 1][0] < id) return n;
    i64 lo = 0, hi = n;
    while (lo < hi) {
        i64 m = lo + (hi - lo) / 2;
        if ((i64)rows[m][0] < id) lo = m + 1;
        else hi = m;
    }
    return lo;
}

static void insert(Row **rows, i64 *n, i64 *cap, i64 at, Row r) {
    if (*n == *cap) {
        i64 c = *cap ? *cap * 2 : 4;
        Row *b = rt_alloc(c * 8, SCAN);
        if (*n) memcpy(b, *rows, *n * 8);
        *rows = b, *cap = c;
    }
    memmove(*rows + at + 1, *rows + at, (*n - at) * 8);
    (*rows)[at] = r;
    ++*n;
}

static void cut(Row *rows, i64 *n, i64 at) {
    memmove(rows + at, rows + at + 1, (*n - at - 1) * 8);
    rows[--*n] = 0;
}

static void index_add(Index *x, u64 v, Row r) {
    Slot *s = index_find(x, v, true);
    if (!s) return;
    if (s->n == 0) {
        s->key = v, s->one = r, s->rows = 0, s->n = 1, s->cap = 0; // the key is a value that a row holds now
        return;
    }
    if (!s->rows) {
        if (s->one == r) return;
        s->cap = 4, s->rows = rt_alloc(4 * 8, SCAN), s->rows[0] = s->one, s->one = 0;
    }
    i64 at = position(s->rows, s->n, (i64)r[0]);
    if (at < s->n && s->rows[at] == r) return;
    insert(&s->rows, &s->n, &s->cap, at, r);
}

// Like index_add, but never allocates: returns false if the index would need a new slot or a bigger list.
static bool index_try_add(Index *x, u64 v, Row r) {
    if (!reflexive(x->d, v)) return true; // non-reflexive keys are never stored in indexes
    Slot *s = index_find(x, v, false);
    if (!s) return false;
    if (s->n == 0) {
        s->key = v, s->one = r, s->rows = 0, s->n = 1, s->cap = 0;
        return true;
    }
    if (!s->rows) return s->one == r;
    i64 at = position(s->rows, s->n, (i64)r[0]);
    if (at < s->n && s->rows[at] == r) return true;
    if (s->n == s->cap) return false;
    memmove(s->rows + at + 1, s->rows + at, (s->n - at) * 8);
    s->rows[at] = r;
    s->n++;
    return true;
}

// Room for one more row with this value, so that index_add allocates nothing.
static void index_room(Index *x, u64 v) {
    Slot *s = index_find(x, v, true);
    if (!s || s->n == 0) return; // non-reflexive (not stored) or the row goes into one
    if (!s->rows) {
        Row *b = rt_alloc(4 * 8, SCAN);
        b[0] = s->one, s->rows = b, s->cap = 4, s->one = 0;
    } else if (s->n == s->cap) {
        Row *b = rt_alloc(2 * s->cap * 8, SCAN);
        memcpy(b, s->rows, s->n * 8);
        s->rows = b, s->cap *= 2;
    }
}

static void index_cut(Index *x, u64 v, Row r) {
    Slot *s = index_find(x, v, false);
    if (!s || s->n == 0) return;
    Row *rows = slot_rows(s);
    i64 at = position(rows, s->n, (i64)r[0]);
    if (at == s->n || rows[at] != r) return;
    cut(rows, &s->n, at); // the key stays: values are never changed in place
}

// index_of makes the index of a column when it is first searched.
static Index *index_of(Table *t, i64 col) {
    if (t->index[col]) return t->index[col];
    bool was = rt_arena_on;
    rt_arena_on = false; // it stays when the request that first needed it is over
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = was;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    Index *x = rt_alloc(sizeof(Index), SCAN);
    x->d = field_desc(t->d->row, col);
    for (i64 i = 0; i < t->n; i++) index_add(x, t->rows[i][col], t->rows[i]);
    t->index[col] = x;
    rt_try_leave(&f);
    rt_arena_on = was;
    return x;
}

static void link_row(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++)
        if (t->index[c]) index_add(t->index[c], r[c], r);
}

static void link_row_noalloc(Table *t, Row r) {
    if (mc_on) return mc_link(t, r, true);
    for (i64 c = 0; c < t->d->ncols; c++)
        if (t->index[c] && !index_try_add(t->index[c], r[c], r)) t->index[c] = 0; // rebuilds lazily on next search
}

static void unlink_row(Table *t, Row r) {
    if (mc_on) return mc_link(t, r, false);
    for (i64 c = 0; c < t->d->ncols; c++)
        if (t->index[c]) index_cut(t->index[c], r[c], r);
}

static Row by_id(Table *t, i64 id) {
    if (mc_on) return mc_by_id(t, id);
    if (id > t->last) return 0;
    if (id >= 1 && id <= t->n && (i64)t->rows[id - 1][0] == id) return t->rows[id - 1]; // nothing was deleted before it
    i64 at = position(t->rows, t->n, id);
    return at < t->n && (i64)t->rows[at][0] == id ? t->rows[at] : 0;
}

static void put(Table *t, Row r) {
    if (mc_on) return mc_put(t, r);
    i64 id = (i64)r[0];
    insert(&t->rows, &t->n, &t->cap, position(t->rows, t->n, id), r);
    if (id > t->last) t->last = id;
    link_row(t, r);
}

// Re-inserts a row during tx_undo without allocating: t->cap never shrinks during a transaction, so t->n < t->cap holds.
static void put_noalloc(Table *t, Row r) {
    if (mc_on) return mc_put(t, r);
    i64 id = (i64)r[0], at = position(t->rows, t->n, id);
    if (at == t->n || t->rows[at] != r) {
        memmove(t->rows + at + 1, t->rows + at, (t->n - at) * 8);
        t->rows[at] = r;
        t->n++;
    }
    if (id > t->last) t->last = id;
    link_row_noalloc(t, r);
}

static void take(Table *t, Row r) {
    if (mc_on) return mc_take(t, r);
    i64 at = position(t->rows, t->n, (i64)r[0]);
    if (at < t->n && t->rows[at] == r) cut(t->rows, &t->n, at);
    unlink_row(t, r);
}

// --- the transaction ---

enum { U_ADD, U_DELETE, U_CHANGE };

typedef struct Undo {
    i64 kind;
    Table *t;
    Row r, old;
    i64 last;
} Undo;

typedef struct Open {
    Table *t;
    Row r;
} Open;

typedef struct Change {
    Table *t;
    i64 id;
    Row r;
} Change;

static struct {
    u64 no; // the number of this transaction; rows remember the last one that touched them
    Undo *undo;
    i64 nundo, capundo;
    Change *changes; // the rows to store, once each, in the order in which they were first touched
    i64 nchanges, capchanges;
    Open *open; // rows whose change goes on
    i64 nopen, capopen;
} tx;

static void rows_room(Table *t, i64 need) {
    if (t->n + need <= t->cap) return;
    i64 c = t->cap ? t->cap * 2 : 4;
    while (c < t->n + need) c *= 2;
    Row *b = rt_alloc(c * 8, SCAN);
    if (t->n) memcpy(b, t->rows, t->n * 8);
    t->rows = b, t->cap = c;
}

static void undo_later(i64 kind, Table *t, Row r, Row old, i64 last) {
    tx.undo = grown(tx.undo, tx.nundo, &tx.capundo, sizeof(Undo));
    tx.undo[tx.nundo++] = (Undo){kind, t, r, old, last};
}

static void note(Table *t, Row r) {
    if (HEADER(r)[H_NOTED] == tx.no) return;
    tx.changes = grown(tx.changes, tx.nchanges, &tx.capchanges, sizeof(Change));
    HEADER(r)[H_NOTED] = tx.no;
    tx.changes[tx.nchanges++] = (Change){t, (i64)r[0], r};
}

static void clear_tx(void) {
    // the arrays are dropped, not reused: a large transaction would keep its rows otherwise
    if (tx.capundo > 64) tx.undo = 0, tx.capundo = 0;
    else if (tx.nundo) memset(tx.undo, 0, tx.nundo * sizeof(Undo));
    if (tx.capchanges > 64) tx.changes = 0, tx.capchanges = 0;
    else if (tx.nchanges) memset(tx.changes, 0, tx.nchanges * sizeof(Change));
    for (i64 i = 0; i < tx.nopen; i++) HEADER(tx.open[i].r)[H_WAS] = 0;
    tx.nundo = tx.nchanges = tx.nopen = 0;
    tx.no++;
}

bool tx_changed(void) { return tx.nundo > 0 || tx.nchanges > 0; }

// Every change notes how to undo it before it begins, and every step of it can be undone without allocating: a failure
// anywhere, also persistent out-of-memory, leaves nothing behind once tx_undo has run.
void tx_undo(void) {
    bool arena = rt_arena_on;
    rt_arena_on = false; // what it puts back stays
    for (i64 i = tx.nopen - 1; i >= 0; i--) { // rows mid-change still sit in indexes under H_WAS
        Open o = tx.open[i];
        Row was = (Row)HEADER(o.r)[H_WAS];
        if (was) {
            if (mc_on) mc_restore(o.t, o.r, was);
            else memcpy(o.r, was, 8 * o.t->d->ncols);
            HEADER(o.r)[H_WAS] = 0;
        }
    }
    for (i64 i = tx.nundo - 1; i >= 0; i--) {
        Undo *u = &tx.undo[i];
        switch (u->kind) {
        case U_ADD: // nobody has seen this id
            take(u->t, u->r);
            if (mc_on) *mc_last_of(u->t) = u->last, mc_unmade(u->r);
            else u->t->last = u->last;
            break;
        case U_DELETE:
            put_noalloc(u->t, u->r);
            break;
        case U_CHANGE:
            unlink_row(u->t, u->r);
            if (mc_on) mc_restore(u->t, u->r, u->old);
            else memcpy(u->r, u->old, 8 * u->t->d->ncols);
            link_row_noalloc(u->t, u->r);
        }
    }
    if (mc_on) mc_undone();
    clear_tx();
    rt_arena_on = arena;
}

i64 tables_changing(void) { return tx.nopen; }

static void own(Table *t, Row r, bool arena);
static void move(Table *t, Row from, Row to, Row r);

void table_give_up(i64 changing) {
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = arena;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    while (tx.nopen > changing) {
        Open o = tx.open[tx.nopen - 1];
        if (mc_on) mc_own(o.t, o.r, (Row)HEADER(o.r)[H_WAS]);
        else own(o.t, o.r, arena); // what the change has stored before it failed stays, as in the Go build
        move(o.t, (Row)HEADER(o.r)[H_WAS], o.r, o.r); // and the row is found under what it holds now
        HEADER(o.r)[H_WAS] = 0, tx.nopen--;
    }
    rt_try_leave(&f);
    rt_arena_on = arena;
}

i64 tx_commit(void) {
    if (mc_on) return mc_commit();
    if (tx.nchanges == 0 || !journal_open()) { // clear_tx allocates nothing
        clear_tx();
        return journal_last();
    }
    JournalLine l = {0};
    for (i64 i = 0; i < tx.nchanges; i++) {
        Change *c = &tx.changes[i];
        Row now = by_id(c->t, c->id);
        journal_row(&l, c->t->d, c->id, now == c->r ? now : 0);
    }
    i64 no = journal_write(&l); // fails with a status of its own
    if (no < 0) {
        tx_undo();
        if (no == -2) failStatus(503, S("the data cannot be stored at the moment"));
        fail(journal_why());
    }
    clear_tx();
    journal_compact();
    return no;
}

// --- what a row must be like ---

static Str *spaced(Str *name) {
    u8 *p;
    Str *s = str_buf(name->len, &p);
    for (i64 i = 0; i < name->len; i++) p[i] = name->p[i] == '_' ? ' ' : name->p[i];
    return s;
}

// The id that a column refers to, or 0 for none.
static i64 referred(Table *t, Row r, i64 c) {
    if (field_desc(t->d->row, c)->kind == K_OPT) return r[c] ? *(i64 *)r[c] : 0;
    return (i64)r[c];
}

Str *table_dangling(Table *t, Row r, i64 *col) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        TableDecl *to = t->d->cols[c].ref;
        if (!to || (field_desc(t->d->row, c)->kind == K_OPT && r[c] == 0)) continue;
        i64 id = referred(t, r, c);
        if (!by_id(to->table, id)) {
            *col = c;
            return rt_sprintf("%s: there is no %s %d", t->d->cols[c].name, to->name, id);
        }
    }
    return 0;
}

// The rules of the fields of structs inside a value (row.addr.floor = 99), which loading the row checks too.
// rules_in matches deepRules in web.go: each top-level type uses a fresh seen set so mutual recursion is never
// mis-cached, and only top-level results are cached in rule_cache.
static bool needs_rules(Desc *d, DescSet *seen) {
    switch (d->kind) {
    case K_STRUCT:
        if (!dset_add(seen, d)) return false;
        for (i64 i = 0; i < d->n; i++)
            if (d->args[1 + 3 * d->n + i] || needs_rules(d->args[2 + 2 * i], seen)) return true;
        return false;
    case K_ENUM:
        if (!dset_add(seen, d)) return false;
        for (i64 v = 0; v < d->n; v++) {
            Variant *k = (Variant *)d->args[1 + v];
            for (i64 i = 0; i < k->n; i++)
                if (needs_rules(k->args[i], seen)) return true;
        }
        return false;
    case K_LIST:
    case K_OPT:
        return needs_rules(d->args[0], seen);
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (needs_rules(d->args[i], seen)) return true;
        return false;
    case K_MAP:
        return needs_rules(d->args[1], seen);
    }
    return false;
}

static DescCache *rule_cache;
static i64 nrule_cache, caprule_cache;

static bool rules_in(Desc *d) {
    if (d->kind != K_STRUCT && d->kind != K_ENUM && d->kind != K_LIST && d->kind != K_OPT && d->kind != K_TUPLE && d->kind != K_MAP) return false;
    for (i64 i = 0; i < nrule_cache; i++)
        if (rule_cache[i].d == d) return rule_cache[i].has;
    bool was = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = was;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    DescSet seen = {0, 0, 64, {0}};
    seen.p = seen.init;
    bool has = needs_rules(d, &seen);
    rule_cache = grown(rule_cache, nrule_cache, &caprule_cache, sizeof(DescCache));
    rule_cache[nrule_cache++] = (DescCache){d, has};
    rt_try_leave(&f);
    rt_arena_on = was;
    return has;
}

static void warm_types(Desc *d, DescSet *seen) {
    if (d->kind != K_STRUCT && d->kind != K_ENUM && d->kind != K_LIST && d->kind != K_SET && d->kind != K_OPT && d->kind != K_TUPLE && d->kind != K_MAP) return;
    if (!dset_add(seen, d)) return;
    copies(d);
    rules_in(d);
    switch (d->kind) {
    case K_STRUCT:
        for (i64 i = 0; i < d->n; i++) warm_types(d->args[2 + 2 * i], seen);
        break;
    case K_ENUM:
        for (i64 v = 0; v < d->n; v++) {
            Variant *k = (Variant *)d->args[1 + v];
            for (i64 i = 0; i < k->n; i++) warm_types(k->args[i], seen);
        }
        break;
    case K_MAP:
        warm_types(d->args[0], seen);
        warm_types(d->args[1], seen);
        break;
    default:
        for (i64 i = 0; i < (d->kind == K_TUPLE ? d->n : 1); i++) warm_types(d->args[i], seen);
    }
}

typedef struct RuleFrame {
    Desc *d;
    u64 v;
    i64 i, cur, limit;
} RuleFrame;

typedef struct RuleStack {
    RuleFrame *p;
    i64 n, cap;
    RuleFrame init[32];
} RuleStack;

static void rule_push_val(RuleStack *s, Desc *d, u64 v) {
    while (d->kind == K_OPT) {
        if (!v) return;
        v = boxed(d->args[0]) ? *(u64 *)v : v;
        d = d->args[0];
    }
    if (!rules_in(d)) return;
    i64 limit = 0;
    switch (d->kind) {
    case K_STRUCT:
    case K_TUPLE:
        limit = d->n;
        break;
    case K_ENUM:
        limit = ((Variant *)d->args[1 + ((u64 *)v)[0]])->n;
        break;
    case K_LIST:
        limit = ((List *)v)->len;
        break;
    case K_MAP:
        limit = *(i64 *)v;
        break;
    default:
        return;
    }
    if (limit <= 0) return;
    if (s->n == s->cap) {
        i64 c = s->cap * 2;
        RuleFrame *b = rt_alloc(c * sizeof(RuleFrame), SCAN);
        memcpy(b, s->p, s->n * sizeof(RuleFrame));
        s->p = b, s->cap = c;
    }
    s->p[s->n++] = (RuleFrame){d, v, 0, 0, limit};
}

static Str *rule_path(RuleStack *st, Str *msg) {
    Buf b = {0};
    for (i64 k = 0; k < st->n; k++) {
        RuleFrame *p = &st->p[k];
        switch (p->d->kind) {
        case K_STRUCT:
            buf_c(&b, ".");
            buf_str(&b, (Str *)p->d->args[1 + 2 * p->cur]);
            break;
        case K_ENUM: {
            Variant *v = (Variant *)p->d->args[1 + ((u64 *)p->v)[0]];
            buf_c(&b, "(");
            buf_str(&b, v->name);
            buf_c(&b, ").");
            buf_str(&b, showInt(p->cur));
            break;
        }
        case K_LIST:
        case K_TUPLE:
            buf_c(&b, "[");
            buf_str(&b, showInt(p->cur));
            buf_c(&b, "]");
            break;
        case K_MAP: {
            Desc *kd = p->d->args[0];
            u64 key = map_key((void *)p->v, p->cur);
            buf_c(&b, "[");
            if (kd->kind == K_STR) buf_str(&b, (Str *)key);
            else if (kd->kind == K_INT) buf_str(&b, showInt((i64)key));
            else if (kd->kind == K_BOOL) buf_c(&b, key ? "true" : "false");
            else buf_str(&b, rt_show(kd, key));
            buf_c(&b, "]");
            break;
        }
        }
    }
    buf_c(&b, " ");
    buf_str(&b, msg);
    return buf_done(&b);
}

// The first broken rule inside v, as ".floor must be at most 50" or "[2].floor ...", or 0.
// Iterative so arbitrarily deep recursive values never overflow the C stack.
static Str *rules_inside(Desc *root_d, u64 root_v) {
    if (!rules_in(root_d)) return 0;
    RuleStack st = {0, 0, 32, {{0}}};
    st.p = st.init;
    rule_push_val(&st, root_d, root_v);
    while (st.n > 0) {
        RuleFrame *f = &st.p[st.n - 1];
        switch (f->d->kind) {
        case K_STRUCT: {
            if (f->i >= f->limit) {
                st.n--;
                continue;
            }
            i64 idx = f->i++;
            f->cur = idx;
            Str *(*check)(u64) = (Str * (*)(u64)) f->d->args[1 + 3 * f->d->n + idx];
            u64 x = ((u64 *)f->v)[idx];
            Str *m = check ? check(x) : 0;
            if (m) return rule_path(&st, m);
            rule_push_val(&st, f->d->args[2 + 2 * idx], x);
            break;
        }
        case K_ENUM: {
            if (f->i >= f->limit) {
                st.n--;
                continue;
            }
            i64 idx = f->i++;
            f->cur = idx;
            Variant *k = (Variant *)f->d->args[1 + ((u64 *)f->v)[0]];
            rule_push_val(&st, k->args[idx], ((u64 *)f->v)[1 + idx]);
            break;
        }
        case K_LIST: {
            if (f->i >= f->limit) {
                st.n--;
                continue;
            }
            i64 idx = f->i++;
            f->cur = idx;
            rule_push_val(&st, f->d->args[0], list_get((List *)f->v, idx));
            break;
        }
        case K_TUPLE: {
            if (f->i >= f->limit) {
                st.n--;
                continue;
            }
            i64 idx = f->i++;
            f->cur = idx;
            rule_push_val(&st, f->d->args[idx], ((u64 *)f->v)[idx]);
            break;
        }
        case K_MAP: {
            i64 j = map_next((void *)f->v, f->i, f->limit);
            if (j < 0) {
                st.n--;
                continue;
            }
            f->cur = j;
            f->i = j + 1;
            rule_push_val(&st, f->d->args[1], map_val((void *)f->v, j));
            break;
        }
        default:
            st.n--;
        }
    }
    return 0;
}

Str *table_rule(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        Str *m = t->d->cols[c].check ? t->d->cols[c].check(r[c]) : 0;
        if (m) return rt_sprintf("%s %s", t->d->cols[c].name, m);
        if ((m = rules_inside(field_desc(t->d->row, c), r[c]))) return rt_sprintf("%s%s", t->d->cols[c].name, m);
    }
    return 0;
}

static bool same_value(Table *t, Row a, Row b, i64 c) { return rt_eq(field_desc(t->d->row, c), a[c], b[c]); }

static Str *conflict(Table *t, Row r) {
    if (mc_on) return mc_conflict(t, r);
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!(t->d->cols[c].flags & COL_UNIQUE)) continue;
        Slot *s = index_find(index_of(t, c), r[c], false);
        for (i64 i = 0; s && i < s->n; i++)
            if (slot_rows(s)[i] != r) return rt_sprintf("this %s is already taken", spaced(t->d->cols[c].name));
    }
    i64 *set = t->d->sets;
    for (i64 k = 0; k < t->d->nsets; k++, set += 1 + set[0]) {
        Slot *few = 0; // the shortest list of rows that have one of the values
        bool none = false;
        for (i64 i = 1; i <= set[0] && !none; i++) {
            Slot *s = index_find(index_of(t, set[i]), r[set[i]], false);
            if (!s || s->n == 0) none = true;
            else if (!few || s->n < few->n) few = s;
        }
        for (i64 i = 0; !none && few && i < few->n; i++) {
            Row o = slot_rows(few)[i];
            bool same = o != r;
            for (i64 j = 1; j <= set[0] && same; j++) same = same_value(t, o, r, set[j]);
            if (!same) continue;
            Buf b = {0};
            buf_c(&b, "this ");
            for (i64 j = 1; j <= set[0]; j++) {
                if (j > 1) buf_c(&b, " and ");
                buf_str(&b, spaced(t->d->cols[set[j]].name));
            }
            buf_c(&b, " are already taken together");
            return buf_done(&b);
        }
    }
    return 0;
}

// --- what programs call ---

#ifdef MC_PROF
u64 mc_first, mc_last; // ticks of the first and of the last table operation of the route that runs
static inline void mc_touch(void) {
    u64 t;
    __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t));
    if (!mc_first) mc_first = t;
    mc_last = t;
}
#else
#define mc_touch() ((void)0)
#endif

static Table *ready(TableDecl *d) {
    mc_touch();
    if (program->serves && !data_is_open && !tables_in_test && !rt_in_test)
        failf("table `%s` is used before serve() has read the stored rows, so it would look empty: use tables in routes, and write a `migrate` to change stored rows at the start", d->name);
    return d->table;
}

static Table *alive(TableDecl *d, Row r) {
    mc_touch();
    Table *t = d->table;
    if (by_id(t, (i64)r[0]) != r) failf("this row of %s was deleted", d->name);
    return t;
}

// own makes everything in the row its own: nothing is shared with a variable, and if a request has its own memory
// (arena), nothing lies in it.
static void own(Table *t, Row r, bool arena) {
    if (arena) {
        for (i64 c = 1; c < t->d->ncols; c++) r[c] = value_keep(field_desc(t->d->row, c), r[c]);
        return;
    }
    if (!t->deep) return;
    for (i64 c = 0; c < t->d->ncols; c++) r[c] = value_copy(field_desc(t->d->row, c), r[c]);
}

Row table_add(TableDecl *d, Row fresh) {
    Table *t = ready(d);
    if (mc_on) mc_write();
    if (t->last == INT64_MAX) failf("`%s` has used every id up to %d", d->name, t->last);
    bool was = rt_arena_on;
    rt_arena_on = false;
    i64 last = mc_on ? *mc_last_of(t) : t->last;
    Str *m = 0;
    Row r = 0;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = was;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    r = mc_on ? mc_row_new(t) : row_new(d->ncols);
    memcpy(r, fresh, 8 * d->ncols);
    r[0] = (u64)(last + 1);
    if (mc_on) rt_arena_on = was, mc_own(t, r, 0); // from here on only what the request itself needs is allocated
    else own(t, r, was);
    if (!tables_migrating) {
        i64 col;
        m = table_dangling(t, r, &col);
        if (!m) m = table_rule(t, r);
        if (!m) m = conflict(t, r);
    }
    if (!m) {
        // Reserve all memory before mutating t->rows, t->last, indexes, tx.undo, or tx.changes.
        rt_arena_on = false;
        if (!mc_on) rows_room(t, 1);
        for (i64 c = 0; c < d->ncols; c++)
            if (t->index[c]) index_room(t->index[c], r[c]);
        tx.undo = reserve(tx.undo, tx.nundo, &tx.capundo, sizeof(Undo), 1);
        tx.changes = reserve(tx.changes, tx.nchanges, &tx.capchanges, sizeof(Change), 1);
    }
    rt_try_leave(&f);
    if (m) {
        rt_arena_on = was;
        if (mc_on) mc_unmade(r);
        refuse(409, m);
    }
    undo_later(U_ADD, t, r, 0, last);
    put(t, r);
    note(t, r);
    rt_arena_on = was;
    return r;
}

static Row copy_of(Table *t, Row r) {
    Row c = row_new(t->d->ncols);
    memcpy(c, r, 8 * t->d->ncols);
    own(t, c, false); // what stands in a row is kept already
    return c;
}

void table_before(TableDecl *d, Row r) {
    if (mc_on) mc_write();
    Table *t = alive(d, r);
    bool arena = rt_arena_on;
    rt_arena_on = false;
    u64 *h = HEADER(r);
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = arena;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    Row was, saved;
    if (mc_on) {
        rt_arena_on = arena; // copies for this request
        saved = was = copy_of(t, r);
        if (t->deep) mc_noting(t, r); // lists and maps in the row are changed in place from here on
    } else {
        was = copy_of(t, r);
        saved = (h[H_SAVED] != tx.no && t->deep) ? copy_of(t, r) : was; // separate when mutable, so table_after rollback needs 0 allocs
    }
    rt_arena_on = false;
    if (h[H_SAVED] != tx.no) tx.undo = reserve(tx.undo, tx.nundo, &tx.capundo, sizeof(Undo), 1);
    if (!h[H_WAS]) tx.open = reserve(tx.open, tx.nopen, &tx.capopen, sizeof(Open), 1);
    if (h[H_NOTED] != tx.no) tx.changes = reserve(tx.changes, tx.nchanges, &tx.capchanges, sizeof(Change), 1);
    rt_try_leave(&f);
    if (h[H_SAVED] != tx.no) {
        undo_later(U_CHANGE, t, r, saved, 0);
        h[H_SAVED] = tx.no;
    }
    if (!h[H_WAS]) tx.open[tx.nopen++] = (Open){t, r};
    h[H_WAS] = (u64)was;
    note(t, r); // whatever happens to it from here on is stored
    rt_arena_on = arena;
}

static void change_over(Row r) {
    HEADER(r)[H_WAS] = 0;
    for (i64 i = tx.nopen - 1; i >= 0; i--)
        if (tx.open[i].r == r) {
            memmove(tx.open + i, tx.open + i + 1, (tx.nopen - i - 1) * sizeof(Open));
            tx.nopen--;
            return;
        }
}

static void move(Table *t, Row from, Row to, Row r) { // in the indexes, from the values of one to those of the other
    if (mc_on) return mc_move(t, from, to);
    for (i64 c = 0; c < t->d->ncols; c++) // what may fail, before anything has moved
        if (t->index[c] && !same_value(t, from, to, c)) index_room(t->index[c], to[c]);
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!t->index[c] || same_value(t, from, to, c)) continue;
        index_cut(t->index[c], from[c], r);
        index_add(t->index[c], to[c], r);
    }
}

static void move_back_noalloc(Table *t, Row from, Row to, Row r) {
    if (mc_on) return mc_move(t, from, to);
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!t->index[c] || same_value(t, from, to, c)) continue;
        index_cut(t->index[c], from[c], r);
        if (!index_try_add(t->index[c], to[c], r)) t->index[c] = 0;
    }
}

void table_after(TableDecl *d, Row r) {
    Table *t = d->table;
    Row was = (Row)HEADER(r)[H_WAS];
    if (!was) return;
    bool arena = rt_arena_on;
    rt_arena_on = false;
    volatile bool moved = false;
    i64 status;
    Str *m;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        status = rt_caught_has ? rt_caught_status : -1;
        m = err;
    } else {
        status = 409;
        m = 0;
        if (mc_on) rt_arena_on = arena, mc_own(t, r, was);
        else own(t, r, arena); // may OOM; indexes still hold r under `was`
        move(t, was, r, r); // reserves room before cutting; may OOM before any index changes
        moved = true;
        if (!tables_migrating) {
            i64 col;
            m = table_dangling(t, r, &col);
            if (!m) m = table_rule(t, r);
            if (!m) m = conflict(t, r);
        }
        rt_try_leave(&f);
    }
    if (m) { // the change did not happen, also for a program that catches 409 or OOM (0 allocations)
        if (moved) move_back_noalloc(t, r, was, r);
        if (mc_on) mc_restore(t, r, was);
        else memcpy(r, was, 8 * d->ncols);
        change_over(r);
        rt_arena_on = arena;
        refuse(status, m);
    }
    change_over(r);
    rt_arena_on = arena;
    mc_touch();
}

typedef struct Gone {
    Table *t;
    Row r;
} Gone;

// Deletes gone[n-1..0] atomically: all snapshots and tx buffer room are allocated before any row is removed.
static void delete_rows(Gone *gone, i64 n) {
    Row sbuf[16];
    Row *saved = n <= 16 ? sbuf : rt_alloc(n * sizeof(Row), SCAN);
    i64 need_undo = 0, need_changes = 0;
    for (i64 i = n - 1; i >= 0; i--) {
        Row r = gone[i].r;
        u64 *h = HEADER(r);
        need_undo++; // U_DELETE
        if (h[H_SAVED] != tx.no) saved[i] = copy_of(gone[i].t, r), need_undo++;
        else saved[i] = 0;
        if (h[H_NOTED] != tx.no) need_changes++;
    }
    tx.undo = reserve(tx.undo, tx.nundo, &tx.capundo, sizeof(Undo), need_undo);
    tx.changes = reserve(tx.changes, tx.nchanges, &tx.capchanges, sizeof(Change), need_changes);
    for (i64 i = n - 1; i >= 0; i--) {
        Table *t = gone[i].t;
        Row r = gone[i].r;
        u64 *h = HEADER(r);
        if (h[H_SAVED] != tx.no) {
            undo_later(U_CHANGE, t, r, saved[i], 0);
            h[H_SAVED] = tx.no;
        }
        change_over(r);
        note(t, r);
        undo_later(U_DELETE, t, r, 0, 0);
        take(t, r);
    }
}

// The rows that refer to a row through a column (a Slot of the index, or a list of its own with mc_on).
static Row *referring(Table *from, i64 c, i64 id, i64 *n) {
    u64 v = field_desc(from->d->row, c)->kind == K_OPT ? (u64)&id : (u64)id;
    if (mc_on) {
        u64 cond[2] = {(u64)c, v};
        List *l = mc_all(from, 1, cond);
        *n = l->len;
        return l->data;
    }
    Slot *s = index_find(index_of(from, c), v, false);
    *n = s ? s->n : 0;
    return s ? slot_rows(s) : 0;
}

void table_delete(TableDecl *d, Row r) {
    if (mc_on) mc_write();
    Table *t = alive(d, r);
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = arena;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    if (t->npointers == 0) {
        Gone one = {t, r};
        delete_rows(&one, 1);
        rt_try_leave(&f);
        rt_arena_on = arena;
        return;
    }
    // Everything that goes with it, found before anything is deleted.
    i64 n = 1, cap = 0;
    Gone *gone = grown(0, 0, &cap, sizeof(Gone));
    gone[0] = (Gone){t, r};
    Index seen = {0};
    static const Desc word = {K_INT, 0};
    seen.d = (Desc *)&word;
    index_add(&seen, (u64)r, r);
    for (i64 i = 0; i < n; i++) {
        Table *x = gone[i].t;
        for (i64 p = 0; p < x->npointers; p++) {
            if (!x->pointers[p].cascade) continue;
            Table *from = x->pointers[p].from;
            i64 c = x->pointers[p].col;
            u64 id = gone[i].r[0];
            i64 nr;
            Row *rs = referring(from, c, (i64)id, &nr);
            for (i64 k = 0; k < nr; k++) {
                Row o = rs[k];
                Slot *q = index_find(&seen, (u64)o, false);
                if (q && q->n) continue;
                index_add(&seen, (u64)o, o);
                gone = grown(gone, n, &cap, sizeof(Gone));
                gone[n++] = (Gone){from, o};
            }
        }
    }
    for (i64 i = 0; i < n && !tables_migrating; i++) { // who stays and refers to one that goes
        Table *x = gone[i].t;
        for (i64 p = 0; p < x->npointers; p++) {
            if (x->pointers[p].cascade) continue;
            Table *from = x->pointers[p].from;
            i64 c = x->pointers[p].col;
            u64 id = gone[i].r[0];
            i64 nr;
            Row *rs = referring(from, c, (i64)id, &nr);
            for (i64 k = 0; k < nr; k++) {
                Row o = rs[k];
                Slot *q = index_find(&seen, (u64)o, false);
                if (q && q->n) continue;
                rt_try_leave(&f);
                rt_arena_on = arena;
                failStatus(409, rt_sprintf("%s %d cannot be deleted: %s %d refers to it", x->d->name, (i64)id, from->d->name, (i64)o[0]));
            }
        }
    }
    delete_rows(gone, n); // first those that refer
    rt_try_leave(&f);
    rt_arena_on = arena;
}

Row table_get(TableDecl *d, i64 id) { return by_id(ready(d), id); }

static bool matches(Table *t, Row r, i64 n, const u64 *conds) {
    for (i64 i = 0; i < n; i++)
        if (!rt_eq(field_desc(t->d->row, (i64)conds[2 * i]), r[conds[2 * i]], conds[2 * i + 1])) return false;
    return true;
}

// The shortest list of rows that meet one of the conditions; n > 0.
static Row *candidates(Table *t, i64 n, const u64 *conds, i64 *len) {
    Row *best = 0;
    for (i64 i = 0; i < n; i++) {
        Slot *s = index_find(index_of(t, (i64)conds[2 * i]), conds[2 * i + 1], false);
        if (!s || s->n == 0) {
            *len = 0;
            return 0;
        }
        if (i == 0 || s->n < *len) best = slot_rows(s), *len = s->n;
    }
    return best;
}

Row table_find(TableDecl *d, i64 n, const u64 *conds) {
    Table *t = ready(d);
    if (mc_on) return mc_find(t, n, conds);
    if (n == 0) return t->n ? t->rows[0] : 0;
    i64 len;
    Row *rows = candidates(t, n, conds, &len);
    for (i64 i = 0; i < len; i++)
        if (n == 1 || matches(t, rows[i], n, conds)) return rows[i];
    return 0;
}

List *table_all(TableDecl *d, i64 n, const u64 *conds) {
    if (n == 0) return table_list(d);
    Table *t = ready(d);
    if (mc_on) return mc_all(t, n, conds);
    i64 len;
    Row *rows = candidates(t, n, conds, &len);
    if (n == 1) {
        List *l = list_new(len, 8, SCAN);
        if (len) memcpy(l->data, rows, len * 8);
        return l;
    }
    List *l = list_new(0, 8, SCAN);
    for (i64 i = 0; i < len; i++)
        if (matches(t, rows[i], n, conds)) list_push(l, (u64)rows[i]);
    return l;
}

i64 table_count(TableDecl *d, i64 n, const u64 *conds) {
    Table *t = ready(d);
    if (mc_on) return mc_count(t, n, conds);
    if (n == 0) return t->n;
    i64 len, c = 0;
    Row *rows = candidates(t, n, conds, &len);
    if (n == 1) return len;
    for (i64 i = 0; i < len; i++) c += matches(t, rows[i], n, conds);
    return c;
}

List *table_list(TableDecl *d) {
    Table *t = ready(d);
    if (mc_on) return mc_list(t);
    List *l = list_new(t->n, 8, SCAN);
    if (t->n) memcpy(l->data, t->rows, t->n * 8);
    return l;
}

Row table_next(TableDecl *d, i64 *pos) {
    Table *t = ready(d);
    if (mc_on) return mc_next(t, pos);
    return *pos < t->n ? t->rows[(*pos)++] : 0;
}

// --- for the data file (journal.h) ---

i64 table_size(TableDecl *d) { return d->table->n; }
i64 table_last(TableDecl *d) { return d->table->last; }
Row table_row(TableDecl *d, i64 id) { return by_id(d->table, id); }
void tables_opened(void) { data_is_open = true; }

void table_set_last(TableDecl *d, i64 id) {
    if (id > d->table->last) d->table->last = id;
}

void table_load(TableDecl *d, JNode *row) {
    Table *t = d->table;
    Row r = row_new(d->ncols);
    for (i64 c = 0; c < d->ncols; c++) {
        Str *name = d->cols[c].name;
        Desc *type = field_desc(d->row, c);
        u64 (*def)(void) = (u64 (*)(void))d->row->args[1 + 2 * d->ncols + c];
        JNode *v = json_field(row, name);
        if (v) r[c] = json_conv(v, type);
        else if (def) r[c] = value_copy(type, def()); // the default may be a list that a global holds
        else json_missing(row, name);
    }
    Row old = by_id(t, (i64)r[0]);
    if (!old) {
        put(t, r);
        return;
    }
    unlink_row(t, old);
    memcpy(old, r, 8 * d->ncols);
    link_row(t, old);
}

void table_drop(TableDecl *d, i64 id) {
    Row r = by_id(d->table, id);
    if (r) take(d->table, r);
    table_set_last(d, id);
}

static void show_value(Buf *b, Table *t, Row r, i64 c) {
    Desc *d = field_desc(t->d->row, c);
    if (d->kind == K_STR) json_add_str(b, (Str *)r[c]);
    else buf_str(b, d->kind == K_FLOAT ? formatFloat(bits_float(r[c]), 'g', -1) : rt_show(d, r[c]));
}

// The row with the same values in the columns of a set that was seen first; r itself if there is none.
static Row first_with(Table *t, Row *seen, i64 size, i64 *set, Row r) {
    u64 h = 0;
    for (i64 i = 1; i <= set[0]; i++) h = (h ^ hash_of(field_desc(t->d->row, set[i]), r[set[i]])) * 0x9E3779B97F4A7C15;
    for (i64 at = (h ^ h >> 32) & (size - 1);; at = (at + 1) & (size - 1)) {
        bool same = seen[at] != 0;
        if (!same) return seen[at] = r;
        for (i64 i = 1; i <= set[0] && same; i++) same = same_value(t, seen[at], r, set[i]);
        if (same) return seen[at];
    }
}

i64 table_collisions(TableDecl *d, Clash *out) {
    Table *t = d->table;
    i64 n = 0;
    for (i64 c = 0; c < d->ncols; c++) {
        if (!(d->cols[c].flags & COL_UNIQUE)) continue;
        Index *x = index_of(t, c);
        for (i64 i = 0; i < t->n && n < MAX_CLASHES; i++) {
            Slot *s = index_find(x, t->rows[i][c], false);
            Row first = s && s->n ? slot_rows(s)[0] : t->rows[i];
            if (first == t->rows[i]) continue;
            Buf v = {0};
            show_value(&v, t, t->rows[i], c);
            out[n++] = (Clash){d->cols[c].name, buf_done(&v), (i64)first[0], (i64)t->rows[i][0]};
        }
    }
    i64 *set = d->sets, size = 16;
    while (size < 2 * t->n) size *= 2;
    for (i64 k = 0; k < d->nsets && n < MAX_CLASHES; k++, set += 1 + set[0]) {
        Row *seen = rt_alloc(8 * size, SCAN);
        for (i64 i = 0; i < t->n && n < MAX_CLASHES; i++) {
            Row first = first_with(t, seen, size, set, t->rows[i]);
            if (first == t->rows[i]) continue;
            Buf names = {0}, v = {0};
            for (i64 j = 1; j <= set[0]; j++) {
                if (j > 1) buf_c(&names, ", "), buf_c(&v, ", ");
                buf_str(&names, d->cols[set[j]].name), show_value(&v, t, t->rows[i], set[j]);
            }
            out[n++] = (Clash){buf_done(&names), buf_done(&v), (i64)first[0], (i64)t->rows[i][0]};
        }
    }
    return n;
}

bool table_broken(TableDecl *d, i64 *id, Str **why, Str **fix) {
    Table *t = d->table;
    for (i64 i = 0; i < t->n; i++) {
        Row r = t->rows[i];
        i64 c;
        *id = (i64)r[0];
        if ((*why = table_dangling(t, r, &c))) {
            Str *col = d->cols[c].name, *to = d->cols[c].ref->name;
            if (field_desc(d->row, c)->kind == K_OPT)
                *fix = rt_sprintf("migrate \"no lost %s\" (row: %s) { if row.%s != none and %s.get(row.%s!) == none { row.%s = none } }", col, d->name, col, to, col, col);
            else *fix = rt_sprintf("migrate \"no lost %s\" (row: %s) { if %s.get(row.%s) == none { row.delete() } }", col, d->name, to, col);
            return true;
        }
        if ((*why = table_rule(t, r))) {
            *fix = rt_sprintf("migrate \"fit the rule\" (row: %s) { ... }", d->name);
            return true;
        }
    }
    return false;
}

// --- the start ---

void tables_init(ProgramDecl *p) {
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (err) {
        rt_arena_on = arena;
        refuse(rt_caught_has ? rt_caught_status : -1, err);
    }
    program = p;
    journal_init(p);
    tx.no = 1;
    copy_cache = 0, ncopy_cache = capcopy_cache = 0;
    rule_cache = 0, nrule_cache = caprule_cache = 0;
    DescSet seen = {0, 0, 64, {0}};
    seen.p = seen.init;
    all_tables = p->ntables ? rt_alloc(8 * p->ntables, SCAN) : 0;
    for (i64 i = 0; i < p->ntables; i++) {
        Table *t = rt_alloc(sizeof(Table), SCAN);
        all_tables[i] = t;
        t->d = p->tables[i];
        t->index = rt_alloc(8 * t->d->ncols, SCAN);
        for (i64 c = 0; c < t->d->ncols; c++) {
            Desc *fd = field_desc(t->d->row, c);
            t->deep = t->deep || copies(fd);
            warm_types(fd, &seen);
        }
        p->tables[i]->table = t;
    }
    for (i64 pass = 0; pass < 2; pass++) { // who refers to whom, in the order of the declarations
        for (i64 i = 0; i < p->ntables; i++) {
            TableDecl *d = p->tables[i];
            for (i64 c = 0; c < d->ncols; c++) {
                if (!d->cols[c].ref) continue;
                Table *to = d->cols[c].ref->table;
                if (pass == 1) {
                    if (!to->pointers) to->pointers = rt_alloc(to->npointers * sizeof *to->pointers, SCAN), to->npointers = 0;
                    to->pointers[to->npointers++] = (struct Pointer){d->table, c, (d->cols[c].flags & COL_CASCADE) != 0};
                } else to->npointers++;
            }
        }
    }
    rt_try_leave(&f);
    rt_arena_on = arena;
}

void tables_reset(void) {
    for (i64 i = 0; i < program->ntables; i++) {
        Table *t = program->tables[i]->table;
        t->rows = 0, t->n = t->cap = t->last = 0;
        memset(t->index, 0, 8 * t->d->ncols);
    }
    clear_tx();
}

#include "mc_store.h"
