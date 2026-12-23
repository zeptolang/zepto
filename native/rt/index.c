// Finding rows (index.h): the trees of trees.c in the memory of the tables, with every node changed in place.
#include "index.h"
#include "gc.h"
#include "shared.h"
#include "store.h"
#include "view.h"

u64 rt_hash(Desc *d, u64 v);

// --- nodes ---
// A few large blocks are kept aside, so that a change that has begun always finds the nodes that it needs.

static void *spare[TREE_NODES];
static i64 nspare;

static bool ready(Space *s, i64 nodes) {
    (void)s;
    for (; nspare < nodes; nspare++)
        if (!(spare[nspare] = store_alloc(TREE_MOST))) return false;
    return true;
}

static void *take(Space *s, u64 size) {
    (void)s;
    void *p = rt_gc_dead ? store_alloc_now(size) : store_alloc(size); // a collection that looks after own rows would change the trees, too (view.c)
    if (!p) p = spare[--nspare], spare[nspare] = 0; // the collector reads this place
    return p;
}

static void drop(Space *s, const void *node) {
    (void)s;
    if (!is_shared(node)) store_free((void *)node); // a view gives up only what it has made itself
}

Space *space_here(void) { // (the function pointers are set at the first use: the image has no relocations)
    static Space s = {.now = 1};
    if (!s.take) s.take = take, s.drop = drop, s.ready = ready;
    return &s;
}

Space *space_view(void) {
    static Space s = {.since = VIEW, .now = VIEW};
    if (!s.take) s.take = take, s.drop = drop, s.ready = ready;
    return &s;
}

static Space *space(void) { return view_on ? space_view() : space_here(); }

// In a view also a change that only takes away needs nodes. If there are none the view is of no use, until view_reset.
static bool view_room(void) { return !view_on || ready(0, TREE_NODES) || !(view_lame = true); }

// --- by id ---

Row ids_get(Ids *x, i64 id) { return (Row)byid_get(x, id); }

bool ids_room(Ids *x, i64 id) {
    if (byid_place(x, id)) return true;
    if (!ready(0, TREE_NODES)) return false;
    byid_room(space(), x, id);
    return true;
}

bool ids_place(Ids *x, i64 id) { return byid_place(x, id); }
void ids_set(Ids *x, i64 id, Row r) {
    if (view_room()) byid_set(space(), x, id, r);
}
void ids_trim(Ids *x, i64 id) {
    if (!view_on) byid_trim(space(), x, id);
}
void ids_free(Ids *x) {
    byid_free(space(), x, 0, 0, 0);
    *x = (Ids){0};
}

Row ids_after(Ids *x, i64 id, bool first) {
    if (!first && id == INT64_MAX) return 0;
    ByIdScan c;
    byid_scan(&c, x, first ? INT64_MIN : id + 1);
    return (Row)byid_next(&c);
}

// --- values ---

static bool boxed(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_OPT; }

u64 hash_of(Desc *d, u64 v) {
    while (d->kind == K_OPT) {
        if (v == 0) return 0x9E3779B97F4A7C15;
        d = d->args[0], v = boxed(d) ? *(u64 *)v : v;
    }
    return rt_hash(d, v);
}

// Reports whether v == v (false for NaN and any value holding NaN, or a function).
// Such values can never match a lookup or unique check, so indexes never store them.
bool reflexive(Desc *d, u64 v) {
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

// --- ids by value ---
// The tree knows only hashes. As long as no two values of a column have had the same one, a hash stands for its value;
// after that every row that is found is compared (mixed).

Index *index_new(Desc *d, i64 col, Ids *rows) {
    Index *x = store_alloc(sizeof(Index));
    if (x) *x = (Index){d, col, rows, 0, false};
    return x;
}

void index_free(Index *x) {
    byval_free(space(), x->ids, 0);
    store_free(x);
}

static bool has(Index *x, Row r, u64 v) { return rt_eq(x->d, filed(r, x->col), v); }
bool walk_has(Walk *w, Row r) { return has(w->rows.x, r, w->rows.v); }

void walk(Walk *w, Rows rows) {
    w->rows = rows, w->at = 0, w->n = rows.n && !rows.list, w->next[0] = rows.first;
    if (rows.list) list_scan(&w->c, rows.list);
}

bool walk_more(Walk *w) {
    if (!w->rows.list) return false;
    w->at = 0, w->n = list_rows(&w->c, w->rows.x->rows, w->next);
    if (!w->n) w->rows.list = 0;
    return w->n;
}

void rows_copy(Rows rows, u64 *out) {
    if (rows.list && !rows.x->mixed) {
        ListScan c;
        list_scan(&c, rows.list);
        for (i64 n = 0; n < rows.n;) n += list_rows(&c, rows.x->rows, (const void **)out + n);
        return;
    }
    Walk w;
    walk(&w, rows);
    for (Row r; (r = walk_next(&w));) *out++ = (u64)r;
}

Rows index_rows(Index *x, u64 v) {
    Rows none = {0};
    if (!x->ids || !reflexive(x->d, v)) return none;
    Found f = byval_find(x->ids, hash_of(x->d, v));
    if (!f.n) return none;
    Rows r = {f.n, ids_get(x->rows, f.first), x, f.list, v};
    if (!x->mixed || !f.list) return has(x, r.first, v) ? r : none;
    Walk w;
    walk(&w, r);
    r.n = 0;
    for (Row o; (o = walk_next(&w));)
        if (!r.n++) r.first = o;
    return r.n ? r : none;
}

bool index_add(Index *x, u64 v, Row r) { return index_add_in(space(), x, v, r); }

bool index_add_in(Space *s, Index *x, u64 v, Row r) {
    if (!reflexive(x->d, v)) return true;
    if (!s->ready(s, TREE_NODES)) return false;
    i64 id = (i64)r[0], other;
    int had = byval_add(s, &x->ids, hash_of(x->d, v), id, &other);
    if (had == ALONE || x->mixed) return true;
    // Another row with this hash, or this row under the value that it had, must have the same value.
    if (!has(x, ids_get(x->rows, had == WAS_THERE ? id : other), v)) x->mixed = true;
    return true;
}

void index_cut(Index *x, u64 v, Row r) {
    if (view_room()) index_cut_in(space(), x, v, r);
}

void index_cut_in(Space *s, Index *x, u64 v, Row r) {
    if (!reflexive(x->d, v)) return;
    u64 h = hash_of(x->d, v);
    // A row that moves from one value to another one with the same hash stands there only once, and stays.
    if (x->mixed && !has(x, r, v) && reflexive(x->d, filed(r, x->col)) && hash_of(x->d, filed(r, x->col)) == h) return;
    byval_cut(s, &x->ids, h, (i64)r[0]);
}

bool index_single(Index *x) { return byval_single(x->ids); } // surely no value stands in two rows
