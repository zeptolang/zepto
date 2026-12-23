// The tables of a worker on the shared versions (view.h).
#include "limit.h"
#include "view.h"
#include "gc.h"
#include "store.h"

typedef struct Part { // a table in a version
    u64 made;
    i64 n, last;
    ById rows;
    struct {
        ByVal ids;
        bool there, mixed;
    } by[]; // the index of a column
} Part;

enum { ROW_AT = 2 }; // words before the columns of a shared row: the version that made it; 0, where an own row has its Rec
enum { RUNS, SYNCS, HOLDERS };

bool view_on, view_lame, view_direct;
static Table **tables;
static i64 ntables;
static bool moving; // the rows that were read, into the shared memory
static const Version *at; // the version under the view

static Desc *type_of(Table *t, i64 c) { return t->d->row->args[2 + 2 * c]; }
static u64 part_size(Table *t) { return sizeof(Part) + (u64)t->d->ncols * sizeof ((Part *)0)->by[0]; }
static const Part *part_of(Table *t) { return at->part[t->v.no]; }

// --- own rows ---

static void *block_in(Table *t, Row r, i64 c) { return t->how[c] == WORD ? 0 : store_block(type_of(t, c), r[c]); }

void view_hold(Table *t, Row r) {
    store_keep(r - ROW_HEAD);
    for (i64 c = 1; c < t->d->ncols; c++) {
        void *b = block_in(t, r, c);
        if (b) store_keep(b);
    }
}

void view_loosen(Table *t, Row r) {
    store_retire(r - ROW_HEAD);
    for (i64 c = 1; c < t->d->ncols; c++) {
        void *b = block_in(t, r, c);
        if (b) store_retire(b);
    }
}

bool view_room_for(Table *t, i64 id) {
    Space *s = space_here();
    if (byid_place(&t->v.own, id)) return true;
    if (!s->ready(s, TREE_NODES)) return false;
    byid_room(s, &t->v.own, id);
    return true;
}

void view_remember(Table *t, Row r) { byid_set(space_here(), &t->v.own, (i64)r[0], r); }

void view_forget(Table *t, i64 id) {
    if (!byid_place(&t->v.own, id)) return;
    byid_set(space_here(), &t->v.own, id, 0);
    byid_trim(space_here(), &t->v.own, id);
}

Row view_own(Table *t, Row s) {
    i64 id = (i64)s[0], ncols = t->d->ncols, c = 1;
    Row r = (Row)byid_get(&t->v.own, id);
    if (r) return r;
    rt_gc_poll(); // a loop over a table may allocate nothing else
    if (!view_room_for(t, id)) return 0;
    u64 *b = store_alloc(8 * (ROW_HEAD + (u64)ncols + (u64)t->d->nmoves));
    if (b) {
        r = b + ROW_HEAD, *b = 0, r[0] = s[0];
        while (c < ncols && store_pack(type_of(t, c), s[c], &r[c])) c++;
        if (c == ncols) {
            view_remember(t, r), view_loosen(t, r);
            return r;
        }
        while (--c > 0) {
            void *v = block_in(t, r, c);
            if (v) store_free(v);
        }
        store_free(b);
    }
    view_forget(t, id);
    return 0;
}

// In a collection, before anything is freed: own rows that nothing points to are forgotten.
static void forget_dead(void) {
    if (!view_on && !moving) return;
    for (i64 i = 0; i < ntables; i++) {
        Table *t = tables[i];
        for (i64 n = 256, from = INT64_MIN; n == 256;) {
            i64 gone[256];
            ByIdScan c;
            byid_scan(&c, &t->v.own, from);
            n = 0;
            for (Row r; n < 256 && (r = (Row)byid_next(&c));)
                if (!REC(r) && store_dying(r - ROW_HEAD)) gone[n++] = (i64)r[0];
            for (i64 k = 0; k < n; k++) view_forget(t, gone[k]);
            if (n == 256) from = gone[255] + 1;
        }
    }
}

// --- the limit of the program ---

// What the shared memory has from the system counts in it (limit.h). A commit cannot collect, so it is told before how far it may go.
static u64 count(void) {
    extern u64 st_most_held;
    u64 held = shared_held(), all = rt_limit + rt_limit / 8;
    rt_held += held - store_shared, store_took += held - store_shared;
    if (rt_held > st_most_held) st_most_held = rt_held;
    store_shared = held, store_shared_free = held - shared_used();
    u64 left = all > rt_held ? all - rt_held : 0;
    shared_most(left);
    return left;
}

void view_close(void) {
    shared_close();
    rt_held -= store_shared, store_shared = store_shared_free = 0;
}

// --- the view ---

static void show(Table *t, i64 c) { // the index as it is in the version
    const Part *p = part_of(t);
    Index *x = t->index[c];
    if (x) x->ids = p->by[c].ids, x->mixed = p->by[c].mixed;
}

void view_reset(void) {
    Space *s = space_view();
    for (i64 i = 0; i < ntables; i++) { // while the version before is still held
        Table *t = tables[i];
        if (!t->v.touched) continue;
        byid_free(s, &t->rows, VIEW, 0, 0);
        for (i64 c = 0; c < t->d->ncols; c++)
            if (t->index[c]) byval_free(s, t->index[c]->ids, VIEW);
    }
    at = version_hold(RUNS, true);
    for (i64 i = 0; i < ntables; i++) {
        Table *t = tables[i];
        const Part *p = part_of(t);
        if (!t->v.touched && t->v.part == p) continue;
        t->v.touched = false, t->v.part = p;
        t->rows = p->rows, t->n = p->n, t->last = p->last;
        for (i64 c = 0; c < t->d->ncols; c++) {
            if (t->index[c] && !p->by[c].there) store_free(t->index[c]), t->index[c] = 0;
            show(t, c);
        }
    }
    count();
    view_lame = false;
}

// --- the next version ---

// The index of the column for the row that has this id in p->rows or comes there: old and new may be 0.
static void file(Space *s, Table *t, Part *p, i64 c, Row old, Row new) {
    Index x = {type_of(t, c), c, &p->rows, p->by[c].ids, p->by[c].mixed};
    if (old && new && rt_eq(x.d, old[c], new[c])) return;
    if (new) index_add_in(s, &x, new[c], new);
    if (old) index_cut_in(s, &x, old[c], new ? new : old);
    p->by[c].ids = x.ids, p->by[c].mixed = x.mixed;
}

static Row pack(Table *t, Row r) {
    u64 *b = store_pack_row(t->d->row, r, ROW_AT, commit_take, -shared_shift);
    return b ? (Row)to_read(b) + ROW_AT : 0;
}

static bool change(Space *s, Version *w, Rec *k) {
    Table *t = k->t;
    Part *p = commit_part(w, t->v.no, part_size(t));
    if (!p) return false;
    p->n = t->n, p->last = t->last;
    Row old = (Row)byid_get(&p->rows, k->id), new = 0;
    if (!old && k->deleted) return true;
    if (!k->deleted && !(new = pack(t, k->r))) return false;
    for (i64 c = 0; c < t->d->ncols; c++)
        if (p->by[c].there) file(s, t, p, c, old, new);
    byid_set(s, &p->rows, k->id, new);
    if (!new) byid_trim(s, &p->rows, k->id);
    return !old || commit_drop(old - ROW_AT, old[-ROW_AT]);
}

static u64 asked;
static void *only_asked(u64 size) {
    asked += size;
    return 0;
}

// Do the rows take more room after the transaction than before it?
static bool grows(Rec *changes) {
    u64 before = 0;
    asked = 0;
    for (Rec *k = changes; k; k = k->next) {
        Row old = (Row)byid_get(&part_of(k->t)->rows, k->id);
        if (old) before += shared_size(old - ROW_AT);
        if (k->deleted) continue;
        u64 had = asked;
        store_pack_row(k->t->d->row, k->r, ROW_AT, only_asked, 0);
        if (asked == had) return true; // no memory for that either
    }
    return asked > before;
}

static Version *commit(Rec *changes) {
    Space s;
    Version *w = commit_begin(&s);
    if (!w) return 0;
    bool ok = true;
    for (Rec *k = changes; ok && k; k = k->next) ok = change(&s, w, k);
    if (ok && commit_sound()) return w;
    commit_undo();
    return 0;
}

// Tables that grow may fill every hole, but take nothing from the system above their part of the limit: whether something fits
// into the holes is only known here. While there are many, a few pages more: nodes of the trees have other sizes than the rows that
// went. What makes the tables smaller, or no larger, needs room for a while and may go on to the end.
Version *view_commit(Rec *changes) {
    if (view_lame) return 0;
    u64 end = count(), most = rt_limit_grow + (store_shared_free > rt_limit / 32 ? rt_limit / 32 : 0);
    u64 held = rt_held - (store_held() - store_shared), part = most > held ? most - held : 0; // without the rows of this worker: they go
    if (part < end) shared_most(part);
    Version *w = commit(changes);
    if (w || part >= end || grows(changes)) return w;
    count();
    return commit(changes);
}

static bool build(Table *t, i64 c) { // an index, by a commit of its own
    Space s;
    count();
    Version *w = commit_begin(&s);
    if (!w) return false;
    Part *p = commit_part(w, t->v.no, part_size(t));
    if (!p) {
        commit_undo();
        return false;
    }
    Index x = {type_of(t, c), c, &p->rows, 0, false};
    ByIdScan all;
    byid_scan(&all, &p->rows, INT64_MIN);
    for (Row r; (r = (Row)byid_next(&all)) && index_add_in(&s, &x, r[c], r);) {}
    p->by[c].ids = x.ids, p->by[c].there = true, p->by[c].mixed = x.mixed;
    if (!commit_publish(w)) return false;
    at = version_forward(RUNS); // the rest of the view shows the same in the version before, and goes on
    t->v.part = part_of(t);
    return true;
}

Index *view_index(Table *t, i64 c, Rec *changes) {
    if (view_lame || (!part_of(t)->by[c].there && !build(t, c))) return 0;
    Index *x = index_new(type_of(t, c), c, &t->rows);
    if (!x) return 0;
    const Part *p = part_of(t);
    x->ids = p->by[c].ids, x->mixed = p->by[c].mixed;
    // First every old value goes, then the new ones come: t->rows shows the end of the transaction already, and there a value must
    // not lead to a row that is gone or has another one.
    for (i64 come = 0; come < 2; come++)
        for (Rec *k = changes; k && !view_lame; k = k->next) {
            if (k->t != t || (come && k->deleted)) continue;
            Row old = (Row)byid_get(&p->rows, k->id);
            if (old && !k->deleted && rt_eq(x->d, old[c], k->filed[c])) continue;
            if (come && !index_add(x, k->filed[c], k->r)) view_lame = true;
            if (!come && old) index_cut(x, old[c], old);
        }
    if (!view_lame) return x;
    byval_free(space_view(), x->ids, VIEW);
    store_free(x);
    view_lame = false; // only this index was
    return 0;
}

// --- the disk ---

static i64 told;

void view_synced(i64 no) {
    if (no != told) versions_synced(SYNCS, (u64)(told = no));
}

static void lost_row(void *arg, const void *row) {
    const u64 *b = (const u64 *)row - ROW_AT;
    if (*b >= *(u64 *)arg) commit_drop(b, *b);
}

static void lost_part(Space *s, i64 i, const void *part, u64 since, void *arg) {
    (void)arg;
    const Part *p = part;
    byid_free(s, &p->rows, since, lost_row, &since);
    for (i64 c = 0; c < tables[i]->d->ncols; c++) byval_free(s, p->by[c].ids, since);
}

static void forget_all(void) {
    for (i64 i = 0; i < ntables; i++) {
        byid_free(space_here(), &tables[i]->v.own, 0, 0, 0);
        tables[i]->v.own = (Ids){0};
    }
}

bool view_back(void) {
    if (!commit_back(at->no, lost_part, 0) && !commit_back(at->no, lost_part, 0)) return false;
    forget_all();
    view_reset();
    return true;
}

// --- the start ---

static void free_moved(u64 bytes) { // the pages of the rows that have moved go back to the system, too
    rt_gc(); // however long the collections have taken: there are only so many rounds
    rt_room(bytes);
}

// Rows that were read become own rows, since a migrate may have put some into a variable. Whoever is in none goes with the next
// collection, and there is one each time that some more have moved: all rows twice could be more than the program may have.
static bool move(Table *t, u64 end) {
    enum { MOST = 4096 };
    static Row moved[MOST];
    static u64 seen; // shared_held at the last collection
    if (shared_held() < seen) seen = 0; // another folder
    u64 less = 1; // one round goes so many times less far, since there was no room for more
    Row r;
    do {
        u64 gap = store_held() / 8 > 16 << 20 ? store_held() / 8 : 16 << 20;
        if (gap > rt_limit / 16) gap = rt_limit / 16;
        count();
        Space s;
        ByIdScan c;
        byid_scan(&c, &t->rows, INT64_MIN);
        i64 n = 0;
        u64 used = shared_used();
        Version *w = commit_begin(&s);
        Part *p = w ? commit_part(w, t->v.no, part_size(t)) : 0;
        if (p) p->last = t->last;
        for (r = (Row)byid_next(&c); p && r && n < MOST && !shared_busy() && shared_used() - used < gap / less; r = (Row)byid_next(&c)) {
            Row new = pack(t, r);
            if (!new) break;
            byid_set(&s, &p->rows, (i64)r[0], new), p->n++;
            moved[n++] = r;
        }
        if (p) w->end = end;
        else if (w) commit_undo();
        if (!p || !commit_publish(w)) {
            if (less > 64) return false;
            r = (Row)t, less *= 4;
            free_moved(gap / less);
            continue;
        }
        less = 1;
        for (i64 k = 0; k < n; k++) {
            i64 id = (i64)moved[k][0];
            if (!view_room_for(t, id)) {
                free_moved(0);
                if (!view_room_for(t, id)) return false;
            }
            view_remember(t, moved[k]), view_loosen(t, moved[k]);
            byid_set(space_here(), &t->rows, id, 0), byid_trim(space_here(), &t->rows, id);
        }
        memset(moved, 0, sizeof moved[0] * (u64)n); // the collector reads this place, too
        count();
        if (shared_held() - seen >= gap) rt_gc(), store_release(), seen = shared_held();
    } while (r);
    return true;
}

typedef struct Inside { // the types that a type stands in
    const Desc *d;
    const struct Inside *up;
} Inside;

static bool has_map(const Desc *d, const Inside *up) {
    if (d->kind == K_MAP || d->kind == K_SET) return true;
    if (d->kind != K_LIST && d->kind != K_TUPLE && d->kind != K_OPT && d->kind != K_STRUCT && d->kind != K_ENUM) return false;
    for (const Inside *i = up; i; i = i->up)
        if (i->d == d) return false;
    Inside in = {d, up};
    for (i64 i = 0; i < d->n; i++) {
        if (d->kind == K_ENUM) {
            const Variant *v = (const Variant *)d->args[1 + i];
            for (i64 k = 0; k < v->n; k++)
                if (has_map(v->args[k], &in)) return true;
        } else if (has_map(d->args[d->kind == K_STRUCT ? 2 + 2 * i : i], &in)) return true;
    }
    return false;
}

bool view_open(Table **all, i64 n, i64 stored) {
    if (!shared_open((u64)16 << 30) || !versions_open(HOLDERS, n)) return false;
    tables = all, ntables = n;
    for (i64 i = 0; i < n; i++) {
        all[i]->v.maps = false;
        for (i64 c = 0; c < all[i]->d->ncols; c++) all[i]->v.maps = all[i]->v.maps || has_map(type_of(all[i], c), 0);
    }
    versions_synced(SYNCS, (u64)(told = stored)); // always: these versions are new, also if another folder was open before
    while (rt_limit_look()) {}
    forget_all();
    rt_gc_dead = forget_dead;
    return true;
}

bool view_move(void) {
    moving = true;
    bool good = true;
    for (i64 i = 0; good && i < ntables; i++) {
        tables[i]->v.no = i, tables[i]->v.touched = true;
        good = move(tables[i], (u64)told);
    }
    moving = false;
    return good;
}
