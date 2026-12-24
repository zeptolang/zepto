// Tables in memory: the rows, the checks of a change, and undoing. What rows and their values lie in is in store.c,
// how they are found in index.c, what is written to the disk in journal.c.
#include "table.h"
#include "gc.h"
#include "index.h"
#include "journal.h"
#include "limit.h"
#include "store.h"
#include "strings.h"
#include "view.h"
#include "workers.h"

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has;
_Noreturn void failStatus(i64 status, Str *msg);
List *list_copy(List *l);
void *map_copy(void *m);
typedef struct Map { // the struct in map.c
    i64 count;
    u32 n, cap;
    void *es, *idx, *dead;
    Desc *kd;
    u32 isize;
    u8 how, pair, kkind, vkind;
    u64 used;
} Map;
_Static_assert(__builtin_offsetof(Map, n) == 8 && __builtin_offsetof(Map, es) == 16 && __builtin_offsetof(Map, idx) == 24 && __builtin_offsetof(Map, dead) == 32 && __builtin_offsetof(Map, kd) == 40
               && __builtin_offsetof(Map, isize) == 48 && __builtin_offsetof(Map, how) == 52 && __builtin_offsetof(Map, used) == 56 && sizeof(Map) == 64, "map.c");
void *map_new(Desc *kd, i64 kkind, i64 vkind);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 i);
u64 map_val(void *m, i64 i);
Str *showInt(i64 v);
void map_set(void *m, u64 k, u64 v);
void set_add(void *s, u64 x);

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

// value_changes reports whether a value holds anything that could be changed (including mutable payloads inside enums).
bool value_changes(Desc *d) {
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

// A copy of everything in a value that could be changed; what cannot change is shared. Iterative: it never overflows the
// C stack on arbitrarily nested values.
u64 value_copy(Desc *root_d, u64 root_v) {
    if (!value_changes(root_d)) return root_v;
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
        if (!value_changes(d)) {
            *w.dst = v;
            continue;
        }
        switch (d->kind) {
        case K_LIST: {
            List *l = list_copy((List *)v);
            *w.dst = (u64)l;
            if (value_changes(d->args[0]))
                for (i64 i = l->len - 1; i >= 0; i--) copy_push(&st, (CopyWork){d->args[0], ((u64 *)l->data)[i], &((u64 *)l->data)[i], 0, 0});
            break;
        }
        case K_SET:
        case K_MAP: {
            Map *from = (Map *)v;
            if (!value_changes(d->args[0]) && (d->kind == K_SET || !value_changes(d->args[1]))) {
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
                    if (value_changes(d->args[0])) copy_push(&st, (CopyWork){d->args[0], map_key(from, i), &ks[k], 0, 0});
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
            bool mut = false;
            for (i64 i = 0; i < k->n && !mut; i++) mut = value_changes(k->args[i]);
            if (!mut) {
                *w.dst = v;
                break;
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

// --- a table ---

static ProgramDecl *program;
static Table **all_tables; // keeps Table structs reachable for GC (TableDecl lives in program data, outside roots)
static bool data_is_open;
bool tables_migrating; // rules are not checked while migrates run (schema.c)
bool tables_in_test;

// With several workers the trees also show rows that lie in the shared memory (view.h): the program gets a row of this worker for
// such a one, but to look at it that is not needed: searching changes nothing in a row (map.c).
static inline Row shown(Table *t, i64 id) { return id > t->last ? 0 : ids_get(&t->rows, id); }

static Rec *changes(void);

static __attribute__((noinline)) Row own_of_view(Table *t, Row r) {
    if (!r || !is_shared(r)) return r;
    if (view_direct) return r;
    if (!(r = view_own(t, r))) rt_no_memory();
    return r;
}

static inline Row own(Table *t, Row r) { return UNLIKELY(view_on) ? own_of_view(t, r) : r; }

static __attribute__((noinline)) Row by_id_of_view(Table *t, i64 id) { return own_of_view(t, shown(t, id)); }

static inline Row by_id(Table *t, i64 id) { return UNLIKELY(view_on) ? by_id_of_view(t, id) : shown(t, id); }

static bool same_value(Table *t, const u64 *a, const u64 *b, i64 c) { return rt_eq(field_desc(t->d->row, c), a[c], b[c]); }

// --- the values of a row (store.h) ---

// Copies the values of a row into blocks of their own. What is the same as in was stays the block that was has; was may be 0,
// and with it gave (index.h). False, and nothing is left, if there is no memory.
static bool pack_row(Table *t, const u64 *r, const u64 *was, const u64 *gave, u64 *out) {
    out[0] = r[0];
    for (i64 c = 1; c < t->d->ncols; c++) {
        Desc *d = field_desc(t->d->row, c);
        out[c] = r[c];
        if (t->how[c] == WORD || (t->how[c] == SHARED && was && was[c] == r[c])) continue;
        if (t->how[c] == OWN && gave && gave[c] == r[c] && store_same(d, r[c], was[c])) {
            out[c] = was[c];
            continue;
        }
        if (store_pack(d, r[c], &out[c])) continue;
        while (--c > 0) {
            void *b = t->how[c] == WORD || (was && was[c] == out[c]) ? 0 : store_block(field_desc(t->d->row, c), out[c]);
            if (b) store_free(b);
        }
        return false;
    }
    return true;
}

// The same for a row that nobody is changing: what can change is cloned, the rest stays.
static bool clone_row(Table *t, const u64 *r, u64 *out) {
    out[0] = r[0];
    for (i64 c = 1; c < t->d->ncols; c++) {
        out[c] = r[c];
        if (t->how[c] != OWN || store_clone(field_desc(t->d->row, c), r[c], &out[c])) continue;
        while (--c > 0) {
            void *b = t->how[c] == OWN ? store_block(field_desc(t->d->row, c), out[c]) : 0;
            if (b) store_free(b);
        }
        return false;
    }
    return true;
}

// Who may have seen values that a table gives up: nobody; the program, those it shares with a row; the program, all.
enum { UNSEEN, SHARED_SEEN, SEEN };

// Gives up the values of v that stand neither in a nor in b (each may be 0).
static void drop_values(Table *t, const u64 *v, const u64 *a, const u64 *b, int seen) {
    for (i64 c = 1; c < t->d->ncols; c++) {
        if (t->how[c] == WORD || (a && a[c] == v[c]) || (b && b[c] == v[c])) continue;
        void *p = store_block(field_desc(t->d->row, c), v[c]);
        if (!p) continue;
        if (seen == SEEN || (seen == SHARED_SEEN && t->how[c] == SHARED)) store_retire(p);
        else store_free(p);
    }
}

// --- indexes ---

// index_of makes the index of a column when it is first searched; 0 if there is no memory.
static Index *index_of(Table *t, i64 col) {
    if (t->index[col]) return t->index[col];
    if (view_on) return t->index[col] = view_index(t, col, changes());
    Index *x = index_new(field_desc(t->d->row, col), col, &t->rows);
    if (!x) return 0;
    for (Row r = 0; (r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r));)
        if (!index_add(x, filed(r, col), r)) {
            index_free(x);
            return 0;
        }
    return t->index[col] = x;
}

// The rows with a value in a column. False if there is no memory for the index.
static bool rows_with(Table *t, i64 col, u64 v, Rows *out) {
    if (col == 0) {
        Row r = shown(t, (i64)v);
        out->n = r != 0, out->ref = (u64)r;
        if (UNLIKELY(view_on)) *out = (Rows){r != 0, {(u64)r}, 0, 0, 0};
        return true;
    }
    Index *x = index_of(t, col);
    if (x) index_rows(x, v, out);
    return x != 0;
}

// Puts a row into the indexes under the values v. False, and it is in none, if there is no memory.
static bool file_row(Table *t, Row r, const u64 *v) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!t->index[c] || index_add(t->index[c], v[c], r)) continue;
        while (--c >= 0)
            if (t->index[c]) index_cut(t->index[c], v[c], r);
        return false;
    }
    return true;
}

static void unfile_row(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++)
        if (t->index[c]) index_cut(t->index[c], filed(r, c), r);
}

static void index_drop(Table *t, i64 c) { // the next search makes it anew
    index_free(t->index[c]);
    t->index[c] = 0;
}

// The indexes have the row of k under the values k->was and shall have it under those in it. If there is no memory:
// false and nothing has changed, or with `must` true and an index is gone.
static bool refile(Table *t, Rec *k, bool must) {
    Row r = k->r;
    const u64 *was = k->was;
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!t->index[c] || same_value(t, was, r, c) || index_add(t->index[c], r[c], r)) continue;
        if (must) {
            index_drop(t, c);
            continue;
        }
        while (--c >= 0)
            if (t->index[c] && !same_value(t, was, r, c)) index_cut(t->index[c], r[c], r);
        return false;
    }
    k->filed = r;
    for (i64 c = 0; c < t->d->ncols; c++)
        if (t->index[c] && !same_value(t, was, r, c)) index_cut(t->index[c], was[c], r);
    return !view_lame;
}

// --- the transaction ---
// Every row that it has touched has a Rec (index.h) with the values from before. Until the end nothing that is needed for
// going back is given up, and going back needs no memory.

static struct {
    i64 no; // the number of this transaction
    Rec *first, *last;
    struct Change {
        Rec *k;      // 0: the row was deleted meanwhile
        Parts *held; // for one that began inside of another one of its row: the parts that the row had then (parts.c)
    } *open;       // the changes that go on, the one that began last at the end
    i64 nopen, capopen, nloose;
} tx;

static Rec *changes(void) { return tx.first; }

static Rec *rec_new(Table *t, Row r) {
    u64 n = 8 * (u64)t->d->ncols;
    Rec *k = store_alloc(sizeof(Rec) + 4 * n);
    if (!k) return 0;
    *k = (Rec){.t = t, .r = r, .filed = r};
    k->was = (u64 *)(k + 1), k->old = k->was + t->d->ncols, k->spare = k->old + t->d->ncols, k->gave = k->spare + t->d->ncols;
    return k;
}

// For a row that goes unchanged. Nobody changes it from here on: it holds itself what it was.
static Rec *rec_last(Table *t, Row r) {
    Rec *k = store_alloc(sizeof(Rec));
    if (k) *k = (Rec){.t = t, .r = r, .filed = r, .was = r, .old = r, .saved = true};
    return k;
}

static void rec_link(Rec *k) { // the row is stored at the end, whatever happens to it from here on
    if (view_on && !k->added) {
        if (!REC(k->r)) view_hold(k->t, k->r);
        ids_set(&k->t->rows, (i64)k->r[0], k->r); // who looks at it sees what the transaction makes of it
    }
    k->t->v.touched = true;
    REC(k->r) = k, k->id = (i64)k->r[0], k->filed = k->r;
    if (tx.last) tx.last->next = k;
    else tx.first = k;
    tx.last = k;
}

// A change begins. More than a few at a time are only there if a method of a part of a row calls itself.
static bool change_room(void) {
    static struct Change few[16];
    if (!tx.open) tx.open = few, tx.capopen = 16;
    if (tx.nopen < tx.capopen) return true;
    struct Change *more = store_alloc(2 * sizeof few[0] * (u64)tx.capopen);
    if (!more) return false;
    memcpy(more, tx.open, sizeof few[0] * (u64)tx.nopen);
    if (tx.open != few) store_free(tx.open);
    tx.open = more, tx.capopen *= 2;
    return true;
}

static void no_changes(void) {
    for (i64 i = 0; i < tx.nopen; i++) parts_drop(tx.open[i].held), tx.open[i] = (struct Change){0}; // see change_over
    if (tx.capopen > 16) store_free(tx.open);
    tx.open = 0, tx.nopen = tx.capopen = 0;
}

static void change_over(void) { // the one that began last
    struct Change *x = &tx.open[--tx.nopen];
    if (x->k && --x->k->open <= 1) parts_drop(x->k->parts), x->k->parts = 0; // no other one can be refused inside of one
    parts_drop(x->held);
    *x = (struct Change){0}; // the collector reads these places: the address of a record that is gone would keep what comes to lie there
    if (tx.nopen == 0) no_changes();
}

// The rows that the program is changing may hold the only pointers to new values.
static void table_roots(void) {
    for (i64 i = 0; i < tx.nopen; i++) {
        Rec *k = tx.open[i].k;
        if (!k) continue;
        parts_roots(tx.open[i].held);
        if (i == 0 || tx.open[i - 1].k != k) parts_roots(k->parts);
        rt_gc_scan(k->r, k->r + k->t->d->ncols);
        rt_gc_scan(k->gave, k->gave + k->t->d->ncols); // or another block could come to the address of one that pack_row asks for
    }
    for (Rec *k = tx.nloose ? tx.first : 0; k; k = k->next)
        if (k->loose) rt_gc_scan(k->r, k->r + k->t->d->ncols);
}

static void clear_tx(void) {
    no_changes();
    if (view_on) view_reset(); // the copies that the route had are garbage from here on
    tx.first = tx.last = 0, tx.nloose = 0;
    tx.no++;
}

// Everything stays as it is now: gives up what was kept for going back.
static void tx_keep(void) {
    for (Rec *k = tx.first, *next; k; k = next) {
        next = k->next;
        Table *t = k->t;
        Row r = k->r;
        if (!r) { // see table_delete
            ids_trim(&t->rows, k->id), view_forget(t, k->id), store_free(k);
            continue;
        }
        REC(r) = 0;
        if (!k->deleted) {
            if (k->saved) drop_values(t, k->old, r, 0, SHARED_SEEN);
        } else {
            u64 *own = k->loose ? k->was : r;
            if (k->saved) drop_values(t, k->old, own, 0, SHARED_SEEN);
            drop_values(t, own, 0, 0, k->loose ? SHARED_SEEN : SEEN);
            store_retire(r - ROW_HEAD); // a variable may still have it
            ids_trim(&t->rows, k->id);
            if (view_on) view_forget(t, k->id);
        }
        if (view_on && !k->deleted) view_loosen(t, r);
        store_free(k);
    }
    clear_tx();
}

bool tx_changed(void) { return tx.first != 0; }

void tx_undo(void) {
    for (Rec *k = tx.first; k; k = k->next) {
        Table *t = k->t;
        Row r = k->r;
        if (!r) continue; // see table_delete. view_reset brings it back
        bool own_was = k->open || k->loose; // r holds what the program has put there
        u64 *own = own_was ? k->was : r;
        if (k->added) { // nobody has seen this id
            if (view_on) view_forget(t, k->id);
            else if (!k->deleted) unfile_row(t, r), ids_set(&t->rows, k->id, 0), t->n--;
            t->last = t->tx_last;
            if (k->saved) { // a variable that has the row sees it as it was added
                drop_values(t, own, k->old, 0, own_was ? SHARED_SEEN : SEEN);
                memcpy(r, k->old, 8 * t->d->ncols);
            }
            drop_values(t, r, 0, 0, SEEN);
            REC(r) = 0;
            store_retire(r - ROW_HEAD);
            continue;
        }
        if (!own_was && k->old != r) memcpy(k->was, r, 8 * t->d->ncols), k->filed = own = k->was;
        if (k->old != r) memcpy(r, k->old, 8 * t->d->ncols);
        if (view_on) REC(r) = 0; // view_reset sees to the rest
        else if (k->deleted) {
            REC(r) = 0;
            ids_set(&t->rows, k->id, r), t->n++; // its place is still there
            for (i64 c = 0; c < t->d->ncols; c++)
                if (t->index[c] && !index_add(t->index[c], r[c], r)) index_drop(t, c);
        } else {
            refile(t, k, true);
            REC(r) = 0;
        }
        drop_values(t, own, r, 0, own_was ? SHARED_SEEN : SEEN);
        if (view_on) view_loosen(t, r);
    }
    for (Rec *k = tx.first, *next; k; k = next) {
        next = k->next;
        if (k->added) ids_trim(&k->t->rows, k->id);
        parts_drop(k->parts);
        store_free(k);
    }
    clear_tx();
}

i64 tables_changing(void) { return tx.nopen; }

// A change that began inside of another one of the same row is over, and that one goes on: the indexes have the row under
// its new values now, k->spare has them packed, and they are what a change inside would go back to. The program keeps the
// lists, maps and structs that it is changing.
static void go_on(Table *t, Rec *k) {
    for (i64 c = 1; c < t->d->ncols; c++) {
        if (k->spare[c] == k->was[c]) continue;
        if (t->how[c] == OWN) k->gave[c] = 0; // spare has no clone of it but a block with an order of its own
        else k->r[c] = k->spare[c];
    }
    drop_values(t, k->was, k->spare, k->old, SHARED_SEEN);
    u64 *was = k->spare;
    k->spare = k->was, k->was = k->filed = was;
}

i64 tx_commit(void) {
    table_give_up(0);
    bool line = journal_open(); // no: the data is being read, or serve() is over and the change only lives on in the memory
    if (!tx.first || (!line && !view_on)) {
        tx_keep();
        rt_gc_poll();
        return journal_last();
    }
    JournalLine l = {0};
    for (Rec *k = tx.first; line && k; k = k->next) journal_row(&l, k->t->d, k->id, k->deleted ? 0 : k->r);
    if (line) journal_end(&l);
    Version *w = view_on ? view_commit(tx.first) : 0; // everything that needs memory comes before the line
    i64 stored;
    if (view_on && !w && data_wait(&stored)) { // old rows wait for the disk: with little memory everybody has to
        view_synced(stored), view_clean();
        w = view_commit(tx.first);
    }
    if (view_on && !w) {
        tx_undo();
        rt_no_memory();
    }
    i64 no = line ? journal_write(&l) : journal_skip(); // fails with a status of its own
    if (no < 0) {
        if (w) commit_undo();
        tx_undo();
        if (no == -2) failStatus(503, S("the data cannot be stored at the moment"));
        fail(journal_why());
    }
    if (w) {
        w->end = (u64)no, w->latest = clock_latest();
        commit_publish(w);
    }
    if (!line) view_synced(no); // no disk that this version could wait for
    tx_keep();
    journal_compact();
    rt_gc_poll();
    return no;
}

// --- what a row must be like ---

static bool may_grow(void) { // rt_room_to_grow collects: then what requests have left behind does not count any more
    return rt_held <= rt_limit_grow || (view_on && view_may_grow()) || rt_room_to_grow() || (view_on && view_may_grow());
}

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

// The first column that refers to a row that is not there, or -1.
static i64 dangling(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        TableDecl *to = t->d->cols[c].ref;
        if (!to || (field_desc(t->d->row, c)->kind == K_OPT && r[c] == 0)) continue;
        if (!shown(to->table, referred(t, r, c))) return c;
    }
    return -1;
}

static Str *dangling_text(Table *t, i64 c, i64 id) { return rt_sprintf("%s: there is no %s %d", t->d->cols[c].name, t->d->cols[c].ref->name, id); }

// The rules of the fields of structs inside a value (row.addr.floor = 99), which loading the row checks too.
// In rules_in each top-level type uses a fresh seen set, so mutual recursion is never mis-cached,
// and only top-level results are cached in rule_cache.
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
    value_changes(d);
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

static Str *broken_rule(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        Str *m = t->d->cols[c].check ? t->d->cols[c].check(r[c]) : 0;
        if (m) return rt_sprintf("%s %s", t->d->cols[c].name, m);
        if ((m = rules_inside(field_desc(t->d->row, c), r[c]))) return rt_sprintf("%s%s", t->d->cols[c].name, m);
    }
    return 0;
}

// What is wrong with a row. The text is made when everything is back in its place, because it needs memory.
typedef struct Wrong {
    enum { FINE, DANGLING, TEXT, TAKEN, TAKEN_TOGETHER, NO_MEMORY } what;
    i64 col, id;
    const i64 *set;
    i64 status;
    Str *text;
} Wrong;

static _Noreturn void refuse_wrong(Table *t, Wrong w) {
    if (w.what == DANGLING) failStatus(409, dangling_text(t, w.col, w.id));
    if (w.what == TEXT) refuse(w.status, w.text);
    if (w.what == TAKEN) failStatus(409, rt_sprintf("this %s is already taken", spaced(t->d->cols[w.col].name)));
    if (w.what == NO_MEMORY) rt_no_memory();
    Buf b = {0};
    buf_c(&b, "this ");
    for (i64 j = 1; j <= w.set[0]; j++) {
        if (j > 1) buf_c(&b, " and ");
        buf_str(&b, spaced(t->d->cols[w.set[j]].name));
    }
    buf_c(&b, " are already taken together");
    failStatus(409, buf_done(&b));
}

static Wrong conflict(Table *t, Row r) {
    Rows rows;
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!(t->d->cols[c].flags & COL_UNIQUE)) continue;
        if (!rows_with(t, c, r[c], &rows)) return (Wrong){.what = NO_MEMORY};
        Walk w;
        walk(&w, &rows);
        for (Row o; rows.n && (o = walk_next(&w));)
            if (o != r) return (Wrong){.what = TAKEN, .col = c};
    }
    const i64 *set = t->d->sets;
    for (i64 k = 0; k < t->d->nsets; k++, set += 1 + set[0]) {
        Rows few = {0}; // the shortest list of rows that have one of the values
        for (i64 i = 1; i <= set[0]; i++) {
            if (!rows_with(t, set[i], r[set[i]], &rows)) return (Wrong){.what = NO_MEMORY};
            if (i == 1 || rows.n < few.n) rows_put(&few, &rows);
            if (rows.n == 0) break;
        }
        Walk w;
        walk(&w, &few);
        for (Row o; few.n && (o = walk_next(&w));) {
            bool same = o != r;
            for (i64 j = 1; j <= set[0] && same; j++) same = same_value(t, o, r, set[j]);
            if (same) return (Wrong){.what = TAKEN_TOGETHER, .set = set};
        }
    }
    return (Wrong){0};
}

// References, rules and unique, for a row that is not yet in the indexes under these values. Rules are code of the program
// and may fail themselves.
static Wrong check_row(Table *t, Row r) {
    if (tables_migrating) return (Wrong){0};
    if (view_lame) return (Wrong){.what = NO_MEMORY};
    i64 c = dangling(t, r);
    if (c >= 0) return (Wrong){.what = DANGLING, .col = c, .id = referred(t, r, c)};
    if (t->ruled) {
        bool arena = rt_arena_on;
        rt_arena_on = false;
        TryFrame f;
        Str *err = rt_try_enter(&f);
        if (err) {
            rt_arena_on = arena;
            return (Wrong){.what = TEXT, .status = rt_caught_has ? rt_caught_status : -1, .text = err};
        }
        Str *m = broken_rule(t, r);
        rt_try_leave(&f);
        rt_arena_on = arena;
        if (m) return (Wrong){.what = TEXT, .status = 409, .text = m};
    }
    return conflict(t, r);
}

// --- what programs call ---

static Table *ready(TableDecl *d) {
    if (program->serves && !data_is_open && !tables_in_test && !rt_in_test)
        failf("table `%s` is used before serve() has read the stored rows, so it would look empty: use tables in routes, and write a `migrate` to change stored rows at the start", d->name);
    if (UNLIKELY(view_on) && view_lame) rt_no_memory();
    return d->table;
}

static Table *alive(TableDecl *d, Row r) {
    Table *t = d->table;
    if (UNLIKELY(view_on) && view_lame) rt_no_memory();
    if (by_id(t, (i64)r[0]) != r) failf("this row of %s was deleted", d->name);
    return t;
}

static Row row_new(Table *t) {
    u64 *b = store_alloc(8 * (ROW_HEAD + (u64)t->d->ncols + (u64)t->d->nmoves));
    if (!b) return 0;
    *b = 0;
    return b + ROW_HEAD;
}

Row table_add(TableDecl *d, Row fresh) {
    Table *t = ready(d);
    if (t->last == INT64_MAX) failf("`%s` has used every id up to %d", d->name, t->last);
    i64 id = t->last + 1;
    Row r = row_new(t);
    Rec *k = r ? rec_new(t, r) : 0;
    if (!k || !pack_row(t, fresh, 0, 0, r)) {
        if (k) store_free(k);
        if (r) store_free(r - ROW_HEAD);
        rt_no_memory();
    }
    r[0] = (u64)id;
    Wrong w = check_row(t, r);
    t->v.touched = true; // also if it comes to nothing
    bool place = ids_place(&t->rows, id); // it may be there for rows that this transaction has deleted: tx_undo needs it
    if (!w.what && !(may_grow() && ids_room(&t->rows, id) && (!view_on || view_room_for(t, id)) && file_row(t, r, r))) w.what = NO_MEMORY;
    if (w.what) {
        if (!place) ids_trim(&t->rows, id);
        if (view_on) view_forget(t, id);
        drop_values(t, r, 0, 0, UNSEEN);
        store_free(r - ROW_HEAD), store_free(k);
        refuse_wrong(t, w);
    }
    k->added = true;
    rec_link(k);
    if (t->tx_no != tx.no) t->tx_no = tx.no, t->tx_last = t->last;
    ids_set(&t->rows, id, r);
    t->n++, t->last = id;
    if (view_on) view_remember(t, r);
    return r;
}

// Does a change make a row take more memory? Asked only when there is little left.
static bool larger(Table *t, const u64 *was, const u64 *now) {
    if (__builtin_expect(rt_held <= rt_limit_grow, 1)) return false;
    u64 before = 0, after = 0;
    for (i64 c = 1; c < t->d->ncols; c++) {
        if (t->how[c] == WORD || was[c] == now[c]) continue;
        Desc *type = field_desc(t->d->row, c);
        void *b = store_block(type, was[c]), *a = store_block(type, now[c]);
        before += b ? store_room(b) : 0, after += a ? store_room(a) : 0;
    }
    return after > before;
}

static void put_away(Desc *d, u64 v, u64 but) {
    void *b = v == but ? 0 : store_block(d, v);
    if (b) store_free(b);
}

// What the changes of a row have done so far, packed in k->spare, becomes its state, if nothing is wrong with it.
static Wrong settle(Table *t, Rec *k) {
    Wrong w = check_row(t, k->r);
    if (!w.what && !((!larger(t, k->was, k->spare) || may_grow()) && refile(t, k, false))) w.what = NO_MEMORY;
    if (!w.what) go_on(t, k);
    return w;
}

// A method of a part of a row changes the row. What it did to its part until now is checked first: if the end of the method
// is refused, the row goes back to here, or to the end of this change.
static void begin_inside(Table *t, Rec *k) {
    i64 ncols = t->d->ncols;
    Parts *held = change_room() ? parts_share(parts_of(t->d->row, ncols, k->r), k->parts) : 0;
    if (!held || !pack_row(t, k->r, k->was, k->gave, k->spare)) {
        parts_drop(held);
        rt_no_memory();
    }
    Wrong w = settle(t, k);
    if (w.what) {
        for (i64 c = 1; c < ncols; c++)
            if (t->how[c] != WORD) put_away(field_desc(t->d->row, c), k->spare[c], k->was[c]);
        parts_drop(held);
        refuse_wrong(t, w);
    }
    tx.open[tx.nopen++] = (struct Change){k, held};
    k->open++;
    parts_drop(k->parts), k->parts = parts_keep(held);
}

void table_before(TableDecl *d, Row r) {
    Table *t = alive(d, r);
    rt_gc_poll(); // every change retires blocks, and a loop of changes may allocate nothing in the heap
    Rec *k = REC(r), *fresh = 0;
    if (k && k->open) return begin_inside(t, k);
    if (!change_room() || (!k && !(k = fresh = rec_new(t, r))) || !clone_row(t, r, k->spare)) {
        if (fresh) store_free(fresh);
        rt_no_memory();
    }
    if (fresh) rec_link(fresh);
    tx.open[tx.nopen++] = (struct Change){k, 0};
    k->open = 1;
    memcpy(k->gave, r, 8 * d->ncols);
    // What can change is from here on the program's: it waits in the store until nobody points to it any more.
    for (i64 c = 1; c < d->ncols; c++) {
        if (t->how[c] != OWN) continue;
        void *b = store_block(field_desc(d->row, c), r[c]);
        if (b) store_retire(b);
        if (k->saved && k->old[c] == r[c]) k->old[c] = k->spare[c];
    }
    u64 *was = k->spare;
    k->spare = k->was, k->was = k->filed = was;
    if (!k->saved) k->saved = true, memcpy(k->old, was, 8 * d->ncols);
}

// The change inside of another one is refused: the row is as it was before it, or after the last one that ended inside of it.
// k->spare has the values that are refused. The lists, maps and structs of the row are the same as before, with the same in
// them, and not copies, because a method of one of them goes on. (If there was no memory to remember them: copies.)
// If there is no memory now, the row keeps all that the change has stored, as after any other failure in the middle of a
// change, and the end of the one around it checks that. It never gets a part of its values back.
static void take_back(Table *t, Rec *k) {
    rt_reserve(true);
    for (i64 c = 1; c < t->d->ncols; c++) {
        if (t->how[c] == WORD) continue;
        bool same = k->spare[c] == k->was[c];
        put_away(field_desc(t->d->row, c), k->spare[c], k->was[c]);
        k->spare[c] = same;
    }
    for (i64 c = 1; c < t->d->ncols; c++) {
        if (t->how[c] != OWN || k->spare[c]) continue;
        Desc *d = field_desc(t->d->row, c);
        u64 v;
        if (!store_clone(d, k->was[c], &v)) rt_no_memory();
        void *b = store_block(d, v);
        if (b) store_retire(b); // the block is the program's, as at the beginning of a change
        k->gave[c] = v; // the collector finds it there
        if (k->parts) parts_ready(k->parts, c, v);
    }
    for (i64 c = 1; c < t->d->ncols; c++) { // nothing here can fail
        if (t->how[c] != OWN) k->r[c] = k->was[c];
        else if (!k->spare[c]) {
            u64 v = k->gave[c];
            k->r[c] = k->parts ? parts_back(k->parts, c, v) : v;
            if (k->r[c] != v) k->gave[c] = 0;
        }
    }
    rt_reserve(false);
}

void table_give_up(i64 changing) {
    while (tx.nopen > changing) {
        Rec *k = tx.open[tx.nopen - 1].k;
        if (k && k->open > 1) {
            rt_reserve(true);
            parts_apart(tx.open[tx.nopen - 1].held, k->t->d->row, k->t->d->ncols, k->r, 0, 0);
            rt_reserve(false);
        }
        if (k && k->open == 1) {
            // What the change has stored before it failed stays, as in the Go build, and the row is found under it, unless
            // the table could not keep it: the next start would refuse such a row. If the change began inside of another one,
            // that one goes on, and its end or the next change inside of it sees to the rest.
            Table *t = k->t;
            rt_reserve(true);
            if (!pack_row(t, k->r, k->was, k->gave, k->spare)) rt_no_memory();
            rt_reserve(false);
            memcpy(k->r, k->spare, 8 * t->d->ncols);
            bool wrong = check_row(t, k->r).what != FINE || !refile(t, k, false);
            drop_values(t, wrong ? k->r : k->was, wrong ? k->was : k->r, wrong ? 0 : k->old, wrong ? UNSEEN : SHARED_SEEN);
            if (wrong) memcpy(k->r, k->was, 8 * t->d->ncols);
        }
        change_over();
    }
}

void table_after(TableDecl *d, Row r) {
    Table *t = d->table;
    Rec *k = tx.nopen ? tx.open[tx.nopen - 1].k : 0;
    if (!k || k->r != r) { // the row was deleted meanwhile
        if (tx.nopen && !k) change_over();
        return;
    }
    Wrong w = {0};
    if (k->open > 1) { // a method of a part of the row has changed the row, and goes on with its part
        if (!pack_row(t, r, k->was, k->gave, k->spare)) rt_no_memory();
        w = settle(t, k);
        if (w.what) take_back(t, k);
        else { // the change is made: its end does not fail for the few words that this takes
            rt_reserve(true);
            parts_drop(k->parts), k->parts = 0;
            parts_apart(tx.open[tx.nopen - 1].held, d->row, d->ncols, r, k->spare, k->was); // row.tags = xs shares nothing with xs, here neither
            if (k->open > 2) k->parts = parts_of(d->row, d->ncols, r); // the one around it may still be refused
            rt_reserve(false);
        }
        change_over();
        if (w.what) refuse_wrong(t, w);
        return;
    }
    if (pack_row(t, r, k->was, k->gave, k->spare)) {
        memcpy(r, k->spare, 8 * d->ncols);
        w = check_row(t, r);
        if (!w.what && !((!larger(t, k->was, r) || may_grow()) && refile(t, k, false))) w.what = NO_MEMORY;
        if (w.what) drop_values(t, r, k->was, 0, UNSEEN);
    } else w.what = NO_MEMORY;
    change_over();
    k->filed = r;
    if (w.what) { // refused, also for a program that catches 409: the row is as it was, or as the last change that ended inside of this one left it
        memcpy(r, k->was, 8 * d->ncols);
        refuse_wrong(t, w);
    }
    drop_values(t, k->was, r, k->old, SHARED_SEEN);
}

// The rows that a delete takes with it, first in the order in which they are found.
typedef struct Doomed {
    Rec *first, *last;
} Doomed;

static bool doom(Doomed *all, Table *t, Row r) {
    Rec *k = REC(r);
    if (!k) {
        if (!(k = rec_last(t, r))) return false;
        if (view_on) view_hold(t, r);
        k->fresh = true, REC(r) = k;
    }
    k->doomed = true, k->also = 0;
    if (all->last) all->last->also = k;
    else all->first = k;
    all->last = k;
    return true;
}

static void spare_them(Doomed *all) {
    for (Rec *k = all->first, *next; k; k = next) {
        next = k->also, k->doomed = false;
        if (!k->fresh) continue;
        REC(k->r) = 0;
        if (view_on) view_loosen(k->t, k->r);
        store_free(k);
    }
}

// The rows of p->from that refer to a row.
static bool referring(struct Pointer *p, Row r, Rows *out) {
    return rows_with(p->from, p->col, field_desc(p->from->d->row, p->col)->kind == K_OPT ? (u64)r : r[0], out); // r points to its id, and stays while out is walked
}

// Where the tables are shared, a loop over rows (table_part) has their ids, and copies a few rows each time. If one of them is gone when
// its turn comes, the loop needs it all the same, as it was when it was deleted.
static bool leave(Table *t, Row r) {
    i64 id = (i64)r[0];
    for (u64 x = t->v.loops; x; x = ((Loop *)~x)->also) {
        Loop *l = (Loop *)~x;
        const i64 *ids = l->ids->data;
        i64 from = l->next, to = l->ids->len;
        while (from < to) {
            i64 mid = from + (to - from) / 2;
            if (ids[mid] < id) from = mid + 1;
            else to = mid;
        }
        if (from == l->ids->len || ids[from] != id) continue;
        if (!l->gone) {
            u64 size = 8 * (u64)l->ids->len;
            Row *gone = store_alloc(size);
            if (!gone) return false;
            memset(gone, 0, size);
            store_retire(gone); // the collector takes it with the loop
            l->gone = gone;
        }
        l->gone[from] = r;
    }
    return true;
}

void table_delete(TableDecl *d, Row r) {
    Table *t = alive(d, r);
    Doomed all = {0, 0};
    bool ok = doom(&all, t, r);
    // Everything that goes with it, found before anything is deleted.
    for (Rec *k = all.first; ok && k; k = k->also)
        for (i64 p = 0; ok && p < k->t->npointers; p++) {
            struct Pointer *q = &k->t->pointers[p];
            Rows rows;
            if (!q->cascade) continue;
            if (!(ok = referring(q, k->r, &rows))) break;
            Walk w;
            walk(&w, &rows);
            for (Row o; ok && rows.n && (o = walk_next(&w));) {
                if (view_on && is_shared(o) && !(o = view_own(q->from, o))) ok = false; // own() would leave marks behind
                else if (!REC(o) || !REC(o)->doomed) ok = doom(&all, q->from, o);
            }
        }
    for (Rec *k = all.first; ok && k && !tables_migrating; k = k->also) // who stays and refers to one that goes
        for (i64 p = 0; ok && p < k->t->npointers; p++) {
            struct Pointer *q = &k->t->pointers[p];
            Rows rows;
            if (q->cascade) continue;
            if (!(ok = referring(q, k->r, &rows))) break;
            Walk w;
            walk(&w, &rows);
            for (Row o; ok && rows.n && (o = walk_next(&w));) {
                if (view_on && is_shared(o) && !(o = view_own(q->from, o))) ok = false;
                if (!ok || (REC(o) && REC(o)->doomed)) continue;
                TableDecl *to = k->t->d;
                i64 id = (i64)k->r[0], by = (i64)o[0];
                spare_them(&all);
                failStatus(409, rt_sprintf("%s %d cannot be deleted: %s %d refers to it", to->name, id, q->from->d->name, by));
            }
        }
    for (Rec *k = all.first; view_on && ok && k; k = k->also) ok = leave(k->t, k->r);
    if (!ok) {
        spare_them(&all);
        rt_no_memory();
    }
    Rec *k = 0;
    for (Rec *x = all.first, *next; x; x = next) next = x->also, x->also = k, k = x; // first those that refer
    for (; k; k = k->also) {
        t = k->t, r = k->r;
        if (k->fresh) k->fresh = false, rec_link(k);
        k->doomed = false;
        if (!k->saved) k->saved = true, memcpy(k->old, r, 8 * t->d->ncols);
        unfile_row(t, r);
        ids_set(&t->rows, k->id, 0), t->n--;
        if (k->open) { // its changes are over, but the program is still inside of them
            for (i64 i = 0; i < tx.nopen; i++)
                if (tx.open[i].k == k) tx.open[i].k = 0;
            k->open = 0, k->loose = true, tx.nloose++;
            parts_drop(k->parts), k->parts = 0;
        }
        k->deleted = true;
        if (view_on && k->old == r) { // nobody has changed it: its id is enough from here on, also for going back. A variable may have it
            REC(r) = 0, view_loosen(t, r);
            k->r = k->filed = k->was = k->old = 0;
        }
    }
    if (UNLIKELY(view_on) && view_lame) rt_no_memory();
}

Row table_get(TableDecl *d, i64 id) { return by_id(ready(d), id); }

static bool matches(Table *t, Row r, i64 n, const u64 *conds) {
    for (i64 i = 0; i < n; i++)
        if (!rt_eq(field_desc(t->d->row, (i64)conds[2 * i]), r[conds[2 * i]], conds[2 * i + 1])) return false;
    return true;
}

// The shortest list of rows that meet one of the conditions; n > 0.
static void candidates(Table *t, i64 n, const u64 *conds, Rows *best) {
    Rows rows;
    for (i64 i = 0; i < n; i++) {
        Rows *to = i ? &rows : best;
        if (!rows_with(t, (i64)conds[2 * i], conds[2 * i + 1], to)) rt_no_memory();
        if (i && rows.n < best->n) rows_put(best, &rows);
        if (to->n == 0) break;
    }
}

Row table_find(TableDecl *d, i64 n, const u64 *conds) {
    Table *t = ready(d);
    if (n == 0) return own(t, ids_after(&t->rows, 0, true));
    Rows rows;
    candidates(t, n, conds, &rows);
    Walk w;
    walk(&w, &rows);
    for (Row r; rows.n && (r = walk_next(&w));)
        if (n == 1 || matches(t, r, n, conds)) return own(t, r);
    return 0;
}

static List *all_own(Table *t, List *l) {
    Row *r = l->data;
    for (i64 i = 0; view_on && i < l->len; i++) r[i] = own(t, r[i]);
    return l;
}

static List *listed(Table *t) { // all rows, shared ones as they are
    List *l = list_new(t->n, 8, SCAN);
    if (view_on) return byid_all(&t->rows.tree, (const void **)l->data), l;
    Row r = 0;
    for (i64 i = 0; i < t->n; i++) ((u64 *)l->data)[i] = (u64)(r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r));
    return l;
}

static List *matching(Table *t, i64 n, const u64 *conds) { // the same with those that meet the conditions
    if (n == 0) return listed(t);
    Rows rows;
    candidates(t, n, conds, &rows);
    if (n == 1) {
        List *l = list_new(rows.n, 8, SCAN);
        if (rows.n) rows_copy(&rows, l->data);
        return l;
    }
    List *l = list_new(0, 8, SCAN);
    Walk w;
    walk(&w, &rows);
    for (Row r; rows.n && (r = walk_next(&w));)
        if (matches(t, r, n, conds)) list_push(l, (u64)r);
    return l;
}

List *table_all(TableDecl *d, i64 n, const u64 *conds) {
    Table *t = ready(d);
    return all_own(t, matching(t, n, conds));
}

i64 table_count(TableDecl *d, i64 n, const u64 *conds) {
    Table *t = ready(d);
    if (n == 0) return t->n;
    Rows rows;
    candidates(t, n, conds, &rows);
    if (n == 1) return rows.n;
    i64 c = 0;
    Walk w;
    walk(&w, &rows);
    for (Row r; rows.n && (r = walk_next(&w));) c += matches(t, r, n, conds);
    return c;
}

List *table_list(TableDecl *d) {
    Table *t = ready(d);
    return all_own(t, listed(t));
}

List *table_slice(TableDecl *d, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    Table *t = ready(d);
    return all_own(t, listSlice(listed(t), a, ka, b, kb, step));
}

// --- loops where the tables are shared: see leave ---

enum { PART = 64 }; // rows at once

static __attribute__((noinline)) List *part_of_view(Table *t, i64 n, const u64 *conds, i64 *at) {
    Loop *l = (Loop *)*at;
    if (!l) {
        List *ids = matching(t, n, conds);
        for (i64 i = 0; i < ids->len; i++) ((u64 *)ids->data)[i] = ((Row *)ids->data)[i][0];
        l = store_alloc(sizeof(Loop));
        if (!l) rt_no_memory();
        *l = (Loop){t->v.loops, ids, 0, 0};
        store_retire(l); // it lives as long as the frame of the loop points to it: forget_dead
        t->v.loops = ~(u64)l, *at = (i64)l;
    }
    List *part = list_new(PART, 8, SCAN);
    part->len = 0;
    while (l->next < l->ids->len && part->len < PART) {
        Row r = by_id(t, ((i64 *)l->ids->data)[l->next]);
        if (!r && l->gone) r = l->gone[l->next];
        if (r) list_push(part, (u64)r); // else it was added, and a failed fsync has taken it back
        l->next++;
    }
    if (l->next == l->ids->len) {
        u64 *p = &t->v.loops;
        while (*p != ~(u64)l) p = &((Loop *)~*p)->also;
        *p = l->also, *at = -1;
    }
    return part->len ? part : 0;
}

List *table_part(TableDecl *d, i64 n, const u64 *conds, i64 *at) {
    Table *t = ready(d);
    if (UNLIKELY(view_on) && !view_direct) return part_of_view(t, n, conds, at);
    List *l = matching(t, n, conds);
    *at = -1;
    return l->len ? l : 0;
}

Row table_next(TableDecl *d, i64 *pos) { // pos is the last row
    Table *t = ready(d);
    Row was = (Row)*pos, r = own(t, ids_after(&t->rows, was ? (i64)was[0] : 0, !was));
    *pos = (i64)r;
    return r;
}

// --- for the data file (journal.h) ---

i64 table_size(TableDecl *d) { return d->table->n; }
i64 table_last(TableDecl *d) { return d->table->last; }
Row table_row(TableDecl *d, i64 id) { return by_id(d->table, id); }
Row table_stored(TableDecl *d, i64 id, bool first) { return ids_after(&d->table->rows, id, first); }
void tables_opened(void) { data_is_open = true; }

static bool sharing; // from tables_share to tables_shared: t->rows has only what has been read last
static u64 unshared; // store_used without that

void tables_empty(void) {
    tx_commit(); // what the program has changed since an earlier serve() is no part of the next folder
    for (i64 i = 0; view_on && i < program->ntables; i++) { // the rows of this folder are read into trees of this worker, until tables_share
        Table *t = all_tables[i];
        for (i64 c = 0; c < t->d->ncols; c++)
            if (t->index[c]) index_drop(t, c);
        ids_free(&t->rows);
    }
    view_on = sharing = false;
    view_close(); // before the next journal process is forked, which would keep the shared memory
}

void table_set_last(TableDecl *d, i64 id) {
    if (id > d->table->last) d->table->last = id;
}

static void give_up(Table *t, Row r) { // no program has seen it
    if (!IS_GONE(r)) drop_values(t, r, 0, 0, UNSEEN);
    store_free(r - ROW_HEAD);
}

static void share(void) {
    for (i64 i = 0; i < program->ntables; i++)
        if (!view_take(all_tables[i], give_up)) rt_no_memory();
    unshared = store_used();
}

// A few MB at a time. The nodes of t->rows count, too: rows that come again in any order need one each, here and there.
static void share_later(void) {
    u64 used = store_used();
    if (used < unshared) unshared = used;
    if (sharing && used - unshared > (rt_limit / 32 < 8 << 20 ? rt_limit / 32 : 8 << 20)) share();
}

// The values of a row that is read or dropped while the file is read are given up at once: no program has seen it.
static void put_row(TableDecl *d, u64 *v) {
    Table *t = d->table;
    Row r = row_new(t), old = by_id(t, (i64)v[0]);
    if (!r || !pack_row(t, v, 0, 0, r)) rt_no_memory();
    if (old) {
        unfile_row(t, old);
        give_up(t, old);
        t->n--;
    }
    if (!ids_room(&t->rows, (i64)r[0]) || !file_row(t, r, r)) rt_no_memory();
    ids_set(&t->rows, (i64)r[0], r), t->n++;
    table_set_last(d, (i64)r[0]);
    share_later();
}

typedef u64 (*Default)(void); // the value may be a list that a global holds: put_row copies it
static Default column_default(TableDecl *d, i64 c) { return (Default)d->row->args[1 + 2 * d->ncols + c]; }

void table_load(TableDecl *d, JNode *row) {
    u64 small[64];
    u64 *v = d->ncols <= 64 ? small : rt_alloc(8 * (u64)d->ncols, SCAN);
    for (i64 c = 0; c < d->ncols; c++) {
        Str *name = d->cols[c].name;
        JNode *n = json_field(row, name);
        if (n) v[c] = json_conv(n, field_desc(d->row, c));
        else if (column_default(d, c)) v[c] = column_default(d, c)();
        else json_missing(row, name);
    }
    put_row(d, v);
}

bool table_read(TableDecl *d, Parser *p, bool put) {
    u64 v[64];
    bool has[64];
    i64 at = p->i;
    if (d->ncols > 64 || !json_row(p, d->row, v, has)) return false;
    for (i64 c = 0; c < d->ncols; c++)
        if (!has[c] && (c == 0 || !column_default(d, c))) {
            p->i = at;
            return false;
        }
    if (!put) return true;
    for (i64 c = 0; c < d->ncols; c++)
        if (!has[c]) v[c] = column_default(d, c)();
    put_row(d, v);
    return true;
}

void table_drop(TableDecl *d, i64 id) {
    Table *t = d->table;
    Row r = by_id(t, id);
    if (r) {
        unfile_row(t, r);
        ids_set(&t->rows, id, 0), ids_trim(&t->rows, id), t->n--;
        give_up(t, r);
    }
    table_set_last(d, id);
    if (!sharing || !view_has(t, id)) return;
    u64 *b = store_alloc(8 * (ROW_HEAD + 1));
    if (!b || !ids_room(&t->rows, id)) rt_no_memory();
    r = b + ROW_HEAD, REC(r) = ROW_GONE, r[0] = (u64)id;
    ids_set(&t->rows, id, r), t->n++;
    share_later();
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
        if (!x) rt_no_memory();
        if (index_single(x, t->n)) continue;
        Row r = 0;
        while (n < MAX_CLASHES && (r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r))) {
            Rows rows;
            index_rows(x, r[c], &rows);
            Walk w;
            walk(&w, &rows);
            Row first = rows.n ? walk_next(&w) : r;
            if (first == r) continue;
            Buf v = {0};
            show_value(&v, t, r, c);
            out[n++] = (Clash){d->cols[c].name, buf_done(&v), (i64)first[0], (i64)r[0]};
        }
    }
    i64 *set = d->sets, size = 16;
    while (size < 2 * t->n) size *= 2;
    for (i64 k = 0; k < d->nsets && n < MAX_CLASHES; k++, set += 1 + set[0]) {
        Row *seen = store_alloc(8 * (u64)size), r = 0;
        if (!seen) rt_no_memory();
        memset(seen, 0, 8 * size);
        while (n < MAX_CLASHES && (r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r))) {
            Row first = first_with(t, seen, size, set, r);
            if (first == r) continue;
            Buf names = {0}, v = {0};
            for (i64 j = 1; j <= set[0]; j++) {
                if (j > 1) buf_c(&names, ", "), buf_c(&v, ", ");
                buf_str(&names, d->cols[set[j]].name), show_value(&v, t, r, set[j]);
            }
            out[n++] = (Clash){buf_done(&names), buf_done(&v), (i64)first[0], (i64)r[0]};
        }
        store_free(seen);
    }
    return n;
}

bool table_broken(TableDecl *d, i64 *id, Str **why, Str **fix) {
    Table *t = d->table;
    for (Row r = 0; (r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r));) {
        i64 c = dangling(t, r);
        *id = (i64)r[0];
        if (c >= 0) {
            *why = dangling_text(t, c, referred(t, r, c));
            Str *col = d->cols[c].name, *to = d->cols[c].ref->name;
            if (field_desc(d->row, c)->kind == K_OPT)
                *fix = rt_sprintf("migrate \"no lost %s\" (row: %s) { if row.%s != none and %s.get(row.%s!) == none { row.%s = none } }", col, d->name, col, to, col, col);
            else *fix = rt_sprintf("migrate \"no lost %s\" (row: %s) { if %s.get(row.%s) == none { row.delete() } }", col, d->name, to, col);
            return true;
        }
        if (t->ruled && (*why = broken_rule(t, r))) {
            *fix = rt_sprintf("migrate \"fit the rule\" (row: %s) { ... }", d->name);
            return true;
        }
    }
    return false;
}

// --- several workers ---

void tables_share(i64 stored) {
    view_tables(all_tables, program->ntables);
    for (i64 i = 0; i < program->ntables; i++) {
        Table *t = all_tables[i];
        for (i64 c = 0; c < t->d->ncols; c++)
            if (t->index[c]) index_drop(t, c);
        if (!view_let_go(t)) rt_no_memory();
    }
    rt_gc(), store_release();
    if (!view_open(stored)) fail(S("there is not enough memory to share the tables"));
    sharing = true, unshared = store_used();
}

void tables_shared(void) {
    share();
    sharing = false, view_on = true;
    view_reset();
    rt_gc(), store_release(); // the pages in which rows have waited go back to the system
}

i64 tables_back(i64 stored) {
    if (!view_on) return 0;
    tx_undo();
    view_synced(stored); // it may have come further than anybody has been told
    return view_back() ? 1 : -1;
}

i64 tables_sync(void) {
    i64 no = data_sync();
    if (view_on && no >= 0) view_synced(no);
    return no;
}

// --- the start ---

extern void (*rt_data_open)(Str *dir);
extern void (*rt_data_close)(void);
extern i64 (*rt_tx_commit)(void);
extern void (*rt_tx_undo)(void);
extern bool (*rt_tx_changed)(void);
extern i64 (*rt_data_sync)(void);
extern bool (*rt_data_lost)(i64 no);
extern bool (*rt_data_in_doubt)(void);
extern i64 (*rt_data_losses)(void);
extern i64 (*rt_data_fd)(void);
extern bool (*rt_data_rest)(void);
extern void (*rt_data_news)(void), (*rt_data_settle)(void), (*rt_data_not_mine)(void);
extern i64 (*rt_tables_changing)(void);

// The server, tests and the log call the tables only through these, so that a release program without them does without
// their code: it takes from the runtime what it can reach (compiler/native/shrink.zepto).
static void be_called(void) {
    rt_data_open = data_open;
    rt_data_close = data_close;
    rt_tx_commit = tx_commit;
    rt_tx_undo = tx_undo;
    rt_tx_changed = tx_changed;
    rt_data_sync = tables_sync;
    rt_data_lost = data_lost;
    rt_data_in_doubt = data_in_doubt;
    rt_data_losses = data_losses;
    rt_data_fd = data_fd, rt_data_rest = data_rest, rt_data_news = data_news, rt_data_settle = data_settle, rt_data_not_mine = data_not_mine;
    rt_tables_changing = tables_changing;
    rt_tables_reset = tables_reset;
    rt_journal_compact = journal_compact;
}

void tables_start(void) {
    static ProgramDecl none;
    if (!program) tables_init(&none);
}

void tables_init(ProgramDecl *p) {
    be_called();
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
    memset(&tx, 0, sizeof tx), tx.no = 1;
    rt_gc_more = table_roots;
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
        t->how = rt_alloc(t->d->ncols, ATOMIC);
        for (i64 c = 0; c < t->d->ncols; c++) {
            Desc *fd = field_desc(t->d->row, c);
            t->how[c] = value_changes(fd) ? OWN : fd->kind == K_INT || fd->kind == K_FLOAT || fd->kind == K_BOOL || fd->kind == K_FN ? WORD : SHARED;
            t->ruled = t->ruled || t->d->cols[c].check || rules_in(fd);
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
    tx_undo();
    for (i64 i = 0; i < program->ntables; i++) {
        Table *t = program->tables[i]->table;
        for (Row r = 0, next = ids_after(&t->rows, 0, true); (r = next);) { // a variable may still have one
            next = ids_after(&t->rows, (i64)r[0], false);
            drop_values(t, r, 0, 0, SEEN);
            store_retire(r - ROW_HEAD);
        }
        ids_free(&t->rows);
        t->n = t->last = 0;
        for (i64 c = 0; c < t->d->ncols; c++)
            if (t->index[c]) index_drop(t, c);
    }
}
