// The tables of a worker on the shared versions (view.h).
#include "jproc.h"
#include "limit.h"
#include "view.h"
#include "gc.h"
#include "store.h"
#include "workers.h"
#include <stdatomic.h>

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
enum { RUNS, SYNCS, READERS }; // who holds versions: this process, who syncs, and then the other processes that read

bool view_on, view_lame, view_direct;
static Table **tables;
static i64 ntables;
static const Version *at; // the version under the view
static i64 reader;        // this process only reads: its number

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

// A list of all rows is a list of as many copies. With one process it would have been a list of the rows themselves, so the text says
// what to do. A row that the route has added or changed takes the same memory there: it does not count.
static Str *full_because(void) {
    for (i64 i = 0; i < ntables; i++) {
        i64 n = 0;
        ByIdScan all;
        byid_scan(&all, &tables[i]->v.own, INT64_MIN);
        for (Row r; (r = (Row)byid_next(&all));) n += !REC(r);
        if (n >= 1000)
            return rt_sprintf("out of memory: this route holds %d rows of %s that it has not changed, and with ZEPTO_WORKERS each of them is a copy. Go over the table with `for`, and keep the values you need in place of the rows (the limit for the whole program is %s)",
                              n, tables[i]->d->name, rt_limit_text());
    }
    return 0;
}

// In a collection, before anything is freed: own rows that nothing points to are forgotten.
static void forget_dead(void) {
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
        for (u64 *p = &t->v.loops; *p;) {
            Loop *l = (Loop *)~*p;
            if (store_dying(l)) *p = l->also;
            else p = &l->also;
        }
    }
}

// --- the limit of the program ---

// What the shared memory has from the system counts in it (limit.h), and goes back only when something else needs it. So of the limit
//   up to 14/16  the tables may grow
//   up to 17/16  they may take pages for a while: old rows stay until the disk has the new ones
//   from 14/16   what they have is not charged to the routes until it is 16/16, or one busy second with full tables would leave them
//                nothing for good. They have 2/16 as without the switch, and always 1/16
// A commit takes no page that would bring all together above 18/16. The server itself keeps its eighth on top of what a route may
// have (gc.c), or it could not answer when everything is used up: for a while all together may be 20/16, never more. If nobody has
// set the limit that is 94% of the container.
static u64 charged; // so much of store_shared is in rt_held

// A commit cannot collect, so it is told before how far it may go.
static u64 count(void) {
    extern u64 st_most_held;
    u64 held = shared_held(), free = held - shared_used(), part = rt_limit / 16, now = held < 14 * part ? held : held < 16 * part ? 14 * part : held - 2 * part, over = held - now;
    rt_held += now - charged, charged = now, store_took += held - store_shared;
    if (rt_held + over > st_most_held) st_most_held = rt_held + over;
    store_shared = held, store_shared_free = free > over ? free - over : 0;
    u64 left = held < 17 * part ? 17 * part - held : 0, all = rt_held + over < 18 * part ? 18 * part - rt_held - over : 0;
    if (all < left) left = all;
    shared_most(left);
    return left;
}

static void shrink(void) { // something else finds no room
    if (shared_in_commit()) return;
    versions_clean(), shared_shrink(rt_limit / 32), count(); // full tables that lose some rows can take a few new ones
}

void view_close(void) {
    rt_shrink = 0;
    shared_close();
    rt_held -= charged, charged = store_shared = store_shared_free = 0;
}

void view_clean(void) { versions_clean(), count(); }

// Full tables, and the memory of the system that they have is above their part of the limit. Rows that went have left whole pages that are as good as
// given back. How much that is takes a look at every free run: then not again before a part of it is used.
bool view_may_grow(void) {
    static u64 free, used;
    for (i64 look = 0; look < 2; look++) {
        u64 now = shared_used(), gone = now > used ? 2 * (now - used) : 0;
        if (free > gone && rt_held - charged + store_shared <= rt_limit_grow + free - gone) return true;
        if (!look) view_clean(), free = shared_free(), used = shared_used();
    }
    return false;
}

// --- the view ---

static void show(Table *t, i64 c) { // the index as it is in the version
    const Part *p = part_of(t);
    Index *x = t->index[c];
    if (x) x->ids = p->by[c].ids, x->mixed = p->by[c].mixed;
}

static void show_table(Table *t, const Part *p) {
    t->v.touched = false, t->v.part = p;
    t->rows.tree = p->rows, t->n = p->n, t->last = p->last;
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (t->index[c] && !p->by[c].there) store_free(t->index[c]), t->index[c] = 0;
        show(t, c);
    }
}

void view_reset(void) {
    if (reader) return; // it goes on in view_look
    Space *s = space_view();
    for (i64 i = 0; i < ntables; i++) { // while the version before is still held
        Table *t = tables[i];
        if (!t->v.touched) continue;
        byid_free(s, &t->rows.tree, VIEW, 0, 0);
        for (i64 c = 0; c < t->d->ncols; c++)
            if (t->index[c]) byval_free(s, t->index[c]->ids, VIEW);
    }
    at = version_hold(RUNS, true);
    for (i64 i = 0; i < ntables; i++) {
        Table *t = tables[i];
        const Part *p = part_of(t);
        if (!t->v.touched && t->v.part == p) continue;
        show_table(t, p);
    }
    count();
    view_lame = false;
}

// --- the next version ---

// When there is no memory in the middle of a change of a tree, that change goes on with nodes that nobody will ever see, and the next
// one must not even look at them (versions.c): this is asked before each.
static bool sound(Space *s) { return s->ready(s, TREE_NODES); }

// The index of the column for the row that has this id in p->rows or comes there: old and new may be 0.
static void file(Space *s, Table *t, Part *p, i64 c, Row old, Row new) {
    Index x = {.d = type_of(t, c), .col = c, .rows = &p->rows, .ids = p->by[c].ids, .mixed = p->by[c].mixed};
    if (old && new && rt_eq(x.d, old[c], new[c])) return;
    if (new) index_add_in(s, &x, new[c], new);
    if (old && sound(s)) index_cut_in(s, &x, old[c], new ? new : old);
    p->by[c].ids = x.ids, p->by[c].mixed = x.mixed;
}

// A shared row is one block, but for its long values: the block of such a one, or 0.
static u64 *far(Table *t, Row r, i64 c) {
    const u64 *b = r - ROW_AT, *v = (const u64 *)r[c];
    return t->how[c] == WORD || !is_shared(v) || (u64)((const u8 *)v - (const u8 *)b) < shared_size(b) ? 0 : (u64 *)v - 1;
}

// Long texts that do not change stay where they are. (Other values can be equal and still not look the same: -0.0, or the order in a set.)
static struct {
    Table *t;
    Row old, new;
} packing;
static const u64 *stays(i64 c) {
    Table *t = packing.t;
    if (!packing.old || !far(t, packing.old, c)) return 0;
    Desc *d = type_of(t, c);
    while (d->kind == K_OPT || d->kind == K_LIST) d = d->args[0];
    return d->kind == K_STR && rt_eq(type_of(t, c), packing.old[c], packing.new[c]) ? (const u64 *)packing.old[c] : 0;
}

static Row pack(Table *t, Row old, Row r) {
    u64 *b, size = 0;
    packing.t = t, packing.old = old, packing.new = r;
    return store_pack_row(t->d->row, r, ROW_AT, stays, commit_take, -shared_shift, &size, &b) ? (Row)to_read(b) + ROW_AT : 0;
}

static void drop_row(Table *t, Row old, Row new) { // new: what comes in its place, or 0
    for (i64 c = 1; c < t->d->ncols; c++) {
        const u64 *b = far(t, old, c);
        if (b && !(new && new[c] == old[c])) commit_drop(b, *b);
    }
    commit_drop(old - ROW_AT, old[-ROW_AT]);
}

static bool change(Space *s, Version *w, Rec *k) {
    Table *t = k->t;
    Part *p = commit_part(w, t->v.no, part_size(t));
    if (!p) return false;
    p->n = t->n, p->last = t->last;
    Row old = (Row)byid_get(&p->rows, k->id), new = 0;
    if (!old && k->deleted) return true;
    if (!k->deleted && !(new = pack(t, old, k->r))) return false;
    for (i64 c = 0; c < t->d->ncols; c++)
        if (p->by[c].there) file(s, t, p, c, old, new);
    if (sound(s)) byid_set(s, &p->rows, k->id, new);
    if (!new && sound(s)) byid_trim(s, &p->rows, k->id);
    if (old) drop_row(t, old, new);
    return sound(s);
}

// Do the rows take more room after the transaction than before it?
static bool grows(Rec *changes) {
    u64 before = 0, after = 0;
    for (Rec *k = changes; k; k = k->next) {
        Row old = (Row)byid_get(&part_of(k->t)->rows, k->id);
        packing.t = k->t, packing.old = old, packing.new = k->r;
        if (old) before += shared_size(old - ROW_AT);
        for (i64 c = 1; old && c < k->t->d->ncols; c++) {
            const u64 *b = far(k->t, old, c);
            if (b && (k->deleted || !stays(c))) before += shared_size(b);
        }
        if (!k->deleted && !store_pack_row(k->t->d->row, k->r, ROW_AT, stays, 0, 0, &after, 0)) return true; // no memory for that either
    }
    return after > before;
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
    for (i64 tried = 0; !view_lame; tried++) {
        u64 end = count(), most = rt_limit_grow + (store_shared_free > rt_limit / 32 ? rt_limit / 32 : 0);
        u64 held = rt_held - charged + store_shared - (store_held() - store_shared), part = most > held ? most - held : 0; // without the rows of this worker: they go
        if (part < end) shared_most(part);
        Version *w = commit(changes);
        if (w || tried) return w;
        if (part < end && !grows(changes)) {
            count();
            return commit(changes);
        }
        rt_make_room(); // what requests have left behind counts, too
    }
    return 0;
}

// An index, by a commit of its own. While the service runs it may not take what is kept for changes and deletes (count): without the index
// they go through the rows, but without a page for the next version they fail.
static bool built(Table *t, i64 c, u64 spare) {
    Space s;
    only_in_main();
    u64 left = count(), held = shared_held(), most = rt_limit - spare;
    if (spare && most < held + left) shared_most(most > held ? most - held : 0);
    Version *w = commit_begin(&s);
    if (!w) return false;
    Part *p = commit_part(w, t->v.no, part_size(t));
    if (!p) {
        commit_undo();
        return false;
    }
    Index x = {.d = type_of(t, c), .col = c, .rows = &p->rows};
    ByIdScan all;
    byid_scan(&all, &p->rows, INT64_MIN);
    for (Row r; (r = (Row)byid_next(&all)) && index_add_in(&s, &x, r[c], r);) {}
    if (spare && shared_used() > most) {
        commit_undo();
        return false;
    }
    p->by[c].ids = x.ids, p->by[c].there = true, p->by[c].mixed = x.mixed;
    w->latest = clock_latest();
    if (!commit_publish(w)) return false;
    at = version_forward(RUNS); // the rest of the view shows the same in the version before, and goes on
    t->v.part = part_of(t);
    return true;
}

static bool build(Table *t, i64 c, u64 spare) {
    if (built(t, c, spare)) return true;
    rt_make_room(); // what requests, or reading the file, have left behind counts, too
    return built(t, c, spare);
}

bool view_has_index(Table *t, i64 c) { return part_of(t)->by[c].there; }

Index *view_index(Table *t, i64 c, Rec *changes, u64 free) {
    if (view_lame || (!part_of(t)->by[c].there && !build(t, c, free))) return 0;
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

typedef struct LostOf {
    Table *t;
    u64 since;
} LostOf;
static void lost_row(void *arg, const void *row) {
    LostOf *l = arg;
    const u64 *b = (const u64 *)row - ROW_AT;
    if (*b < l->since) return;
    for (i64 c = 1; c < l->t->d->ncols; c++) { // an older one is of the row before
        const u64 *v = far(l->t, (Row)row, c);
        if (v && *v >= l->since) commit_drop(v, *v);
    }
    commit_drop(b, *b);
}

static void lost_part(Space *s, i64 i, const void *part, u64 since, void *arg) {
    (void)arg;
    const Part *p = part;
    byid_free(s, &p->rows, since, lost_row, &(LostOf){tables[i], since});
    for (i64 c = 0; c < tables[i]->d->ncols; c++) byval_free(s, p->by[c].ids, since);
}

static void forget_all(void) {
    for (i64 i = 0; i < ntables; i++) {
        byid_free(space_here(), &tables[i]->v.own, 0, 0, 0);
        tables[i]->v.own = (ById){0};
    }
}

bool view_back(void) {
    if (!commit_back(at->no, lost_part, 0) && !commit_back(at->no, lost_part, 0)) return false;
    forget_all();
    view_reset();
    return true;
}

// --- a process that only reads ---

static u64 seen; // the number of the version that the tables show

u64 view_version(void) { return at->no; }

i64 view_latest(void) { return atomic_load_explicit(&at->latest, memory_order_acquire); }

void view_reader(i64 who) {
    reader = READERS + who - 1, seen = 0;
    shared_only_read();
    rt_shrink = 0;
}

void view_look(void) {
    at = version_hold(reader, false);
    if (at->no == seen) return; // numbers never come again, addresses do
    seen = 0;
    forget_all(); // copies of rows of the version before
    for (i64 i = 0; i < ntables; i++) {
        show_table(tables[i], part_of(tables[i]));
    }
    seen = at->no;
}

void view_leave(void) { version_leave(reader); }

void view_reader_gone(i64 who) { version_leave(READERS + who - 1); }

// --- the start ---

static u64 size_here(Table *t, Row r) {
    u64 size = store_room(r - ROW_HEAD);
    for (i64 c = 1; c < t->d->ncols; c++) {
        void *b = block_in(t, r, c);
        if (b) size += store_room(b);
    }
    return size;
}

bool view_let_go(Table *t) {
    u64 let = 0, some = rt_limit / 32 < 8 << 20 ? rt_limit / 32 : 8 << 20;
    bool first = true;
    i64 id = 0;
    for (Row r; (r = ids_after(&t->rows, id, first)); first = false) {
        id = (i64)r[0];
        if (!view_room_for(t, id)) {
            rt_gc(), store_release();
            if (!view_room_for(t, id)) return false;
        }
        view_remember(t, r), view_loosen(t, r);
        ids_set(&t->rows, id, 0), ids_trim(&t->rows, id);
        if ((let += size_here(t, r)) > some) rt_gc(), store_release(), let = 0;
    }
    t->n = 0;
    return true;
}

static void look(void) { // at the newest version, while there is nobody else and nothing is on its way
    at = version_hold(RUNS, true);
    version_leave(RUNS); // or the next commit could give nothing back
}

bool view_take(Table *t, void (*done)(Table *t, Row r)) {
    const Part *p = part_of(t);
    for (i64 most = INT64_MAX, n, failed = 0; ids_after(&t->rows, 0, true) || !p || p->last != t->last; p = part_of(t)) {
        Space s;
        count();
        Version *w = commit_begin(&s);
        Part *next = w ? commit_part(w, t->v.no, part_size(t)) : 0;
        n = 0;
        bool all = true;
        for (Row r = 0; next && n < most && sound(&s) && !shared_busy() && (r = ids_after(&t->rows, r ? (i64)r[0] : 0, !r)); n++) {
            Row old = (Row)byid_get(&next->rows, (i64)r[0]), new = 0;
            if (!IS_GONE(r) && !(all = (new = pack(t, old, r)) != 0)) break;
            byid_set(&s, &next->rows, (i64)r[0], new);
            if (!new && sound(&s)) byid_trim(&s, &next->rows, (i64)r[0]);
            next->n += (new != 0) - (old != 0);
            if (old) drop_row(t, old, new);
        }
        if (next && all) next->last = t->last, w->end = (u64)told;
        else if (w) commit_undo();
        if (!next || !all || !commit_publish(w)) {
            if (n <= 1 && failed > 2) return false;
            if (failed++) most = n > 1 ? n / 2 : 1; // no room for so many at once
            rt_make_room(); // what reading has left behind counts, too
            continue;
        }
        look();
        bool first = true;
        failed = 0;
        for (i64 id = 0; n > 0; n--, first = false) {
            Row r = ids_after(&t->rows, id, first);
            id = (i64)r[0];
            done(t, r);
            ids_set(&t->rows, id, 0), ids_trim(&t->rows, id);
        }
    }
    count();
    return true;
}

bool view_has(Table *t, i64 id) { return part_of(t) && byid_get(&part_of(t)->rows, id); }

void view_tables(Table **all, i64 n) {
    tables = all, ntables = n;
    for (i64 i = 0; i < n; i++) all[i]->v.no = i, all[i]->v.touched = true;
    forget_all(); // of another folder
    rt_gc_dead = forget_dead, rt_full_because = full_because;
}

bool view_open(i64 stored) {
    if (!shared_open((u64)16 << 30) || !versions_open(READERS + workers_wanted(), ntables)) return false;
    versions_synced(SYNCS, (u64)(told = stored)); // always: these versions are new, also if another folder was open before
    while (rt_limit_look()) {}
    look();
    rt_shrink = shrink;
    return true;
}
