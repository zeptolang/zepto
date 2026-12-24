// Finding rows of tables that lie in the shared memory (view.h). index.c calls these in place of its own functions as long as
// view_on is true: the trees of trees.c, with the changes of this worker in its own memory.
#include "index.h"
#include "gc.h"
#include "shared.h"
#include "store.h"
#include "view.h"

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

// Also a change that only takes away needs nodes. If there are none the view is of no use, until view_reset.
static bool view_room(void) { return ready(0, TREE_NODES) || !(view_lame = true); }

// --- by id ---

bool vids_room(ById *x, i64 id) {
    if (byid_place(x, id)) return true;
    if (!ready(0, TREE_NODES)) return false;
    byid_room(space_view(), x, id);
    return true;
}

void vids_set(ById *x, i64 id, Row r) {
    if (view_room()) byid_set(space_view(), x, id, r);
}

Row vids_after(ById *x, i64 id) {
    ByIdScan c;
    byid_scan(&c, x, id);
    return (Row)byid_next(&c);
}

// --- ids by value ---
// The tree knows only hashes. As long as no two values of a column have had the same one, a hash stands for its value;
// after that every row that is found is compared (mixed).

Index *vindex_new(Desc *d, i64 col, ById *rows) {
    Index *x = store_alloc(sizeof(Index));
    if (x) *x = (Index){.d = d, .col = col, .rows = rows};
    return x;
}

void vindex_free(Index *x) {
    byval_free(space_view(), x->ids, 0);
    store_free(x);
}

static bool has(Index *x, Row r, u64 v) { return rt_eq(x->d, filed(r, x->col), v); }

void vwalk(Walk *w) {
    w->k = 0, w->n = w->rows.n && !w->rows.list, w->next[0] = w->rows.first;
    if (w->rows.list) list_scan(&w->c, w->rows.list);
}

static bool walk_more(Walk *w) {
    if (!w->rows.list) return false;
    w->k = 0, w->n = list_rows(&w->c, w->rows.x->rows, w->next);
    if (!w->n) w->rows.list = 0;
    return w->n;
}

Row vwalk_next(Walk *w) {
    while (w->k < w->n || walk_more(w)) {
        Row r = (Row)w->next[w->k++];
        if (!w->rows.list || !w->rows.x->mixed || has(w->rows.x, r, w->rows.v)) return r;
    }
    return 0;
}

void vrows_copy(const Rows *rows, u64 *out) {
    if (rows->list && !rows->x->mixed) {
        ListScan c;
        list_scan(&c, rows->list);
        for (i64 n = 0; n < rows->n;) n += list_rows(&c, rows->x->rows, (const void **)out + n);
        return;
    }
    Walk w;
    w.rows = *rows, vwalk(&w);
    for (Row r; (r = vwalk_next(&w));) *out++ = (u64)r;
}

void vindex_rows(Index *x, u64 v, Rows *out) {
    *out = (Rows){0};
    if (!x->ids || !reflexive(x->d, v)) return;
    Found f = byval_find(x->ids, hash_of(x->d, v));
    if (!f.n) return;
    Rows r = {f.n, {.first = (Row)byid_get(x->rows, f.first)}, x, f.list, v};
    if (!x->mixed || !f.list) {
        if (has(x, r.first, v)) *out = r;
        return;
    }
    Walk w;
    w.rows = r, vwalk(&w);
    r.n = 0;
    for (Row o; (o = vwalk_next(&w));)
        if (!r.n++) r.first = o;
    if (r.n) *out = r;
}

bool index_add_in(Space *s, Index *x, u64 v, Row r) {
    if (!reflexive(x->d, v)) return true;
    if (!s->ready(s, TREE_NODES)) return false;
    i64 id = (i64)r[0], other;
    int had = byval_add(s, &x->ids, hash_of(x->d, v), id, &other);
    if (had == ALONE || x->mixed) return true;
    // Another row with this hash, or this row under the value that it had, must have the same value.
    if (!has(x, (Row)byid_get(x->rows, had == WAS_THERE ? id : other), v)) x->mixed = true;
    return true;
}

void vindex_cut(Index *x, u64 v, Row r) {
    if (view_room()) index_cut_in(space_view(), x, v, r);
}

void index_cut_in(Space *s, Index *x, u64 v, Row r) {
    if (!reflexive(x->d, v)) return;
    u64 h = hash_of(x->d, v);
    // A row that moves from one value to another one with the same hash stands there only once, and stays.
    if (x->mixed && !has(x, r, v) && reflexive(x->d, filed(r, x->col)) && hash_of(x->d, filed(r, x->col)) == h) return;
    byval_cut(s, &x->ids, h, (i64)r[0]);
}
