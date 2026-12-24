// Appended to view.c for tests (view.sh): after each transaction everything must fit together, and each block of the shared memory
// must belong to somebody.
i64 strEq(Str *a, Str *b);
void rt_gc(void);
#include "files.h"
#include "limit.h"
#include "sys.h"
extern bool rt_in_route; // off while something is checked here: the frame of the route is gone by then, and gc.c wants none of it to allocate
static u64 seen_blocks, seen_waiting;
static void count_block(void *arg, const void *p, u64 size) { (void)arg, (void)p, (void)size, seen_blocks++; }
static void count_waiting(void *arg, const void *p, bool later) { (void)arg, (void)p, (void)later, seen_waiting++; }

static _Noreturn void view_wrong(const char *what, Table *t, i64 id) {
    Str *s = rt_sprintf("VIEW: %s: %s %d\n", str_c(what), t ? t->d->name : S("-"), id);
    sys_write(2, s->p, s->len);
    for (;;) sys_call(129, 37, sys_call(172, 20, 0, 0, 0, 0, 0, 0), 9, 1, 0, 0, 0);
}

void view_halt(void) { // in a collection: nothing may be made now
    static const char say[] = "VIEW: a collection in the middle of a change of a tree\n";
    sys_write(2, (const u8 *)say, sizeof say - 1);
    for (;;) sys_call(129, 37, sys_call(172, 20, 0, 0, 0, 0, 0, 0), 9, 1, 0, 0, 0);
}

// Blocks that waited, were kept and are freed: also when their piece of memory goes away with them.
static void keep_check(void) {
    void *b[12];
    for (i64 k = 0; k < 12; k++) {
        if (!(b[k] = store_alloc(k < 6 ? 5000000 + (u64)k * 1000000 : (u64)100 << k))) view_wrong("no memory for the test", 0, k);
        store_retire(b[k]);
    }
    for (i64 k = 0; k < 12; k += 2) store_keep(b[k]);
    for (i64 k = 0; k < 12; k += 4) store_free(b[k]);
    rt_gc(), rt_gc();
    for (i64 k = 2; k < 12; k += 4) memset(b[k], 1, 100), store_retire(b[k]), store_keep(b[k]), store_free(b[k]);
    rt_gc();
}

// One in HURT requests for memory finds none; or the one that the first number in the file HURT_AT counts down to, and as many as the second one says. The third one takes a spare
// node (vindex.c) away at the end of each transaction.
Str *env_(Str *name);
i64 strToInt(Str *s);
void spare_away(void);
static bool can_hurt;
static i64 *hurt_at;

void hurt_from_here(void) { // after the first transaction: not while the data is read
    if (hurt_at && hurt_at[2]) spare_away();
    if (can_hurt) return;
    bool in_route = rt_in_route;
    rt_in_route = false;
    Str *path = env_(S("HURT_AT"));
    if (path) {
        i64 fd = sys_open(cpath(path), 2, 0);
        hurt_at = (i64 *)(rt_os ? sys_darwin(197, 0, 24, 3, 1, fd, 0) : sys_linux(222, 0, 24, 3, 1, fd, 0));
        if (fd < 0 || (i64)hurt_at < 0) view_wrong("no file HURT_AT", 0, fd);
    }
    rt_in_route = in_route;
    can_hurt = true;
}

bool hurt(void) {
    static u64 one_in, x = 88172645463325252u;
    if (!can_hurt) return false;
    if (hurt_at) {
        if (hurt_at[0] == 1) sys_write(2, (const u8 *)"HURT\n", 5);
        if (hurt_at[0] && --hurt_at[0]) return false;
        return hurt_at[1] && hurt_at[1]--;
    }
    if (!one_in) {
        bool in_route = rt_in_route;
        can_hurt = rt_in_route = false;
        Str *v = env_(S("HURT"));
        rt_in_route = in_route;
        one_in = v && strToInt(v) > 0 ? (u64)strToInt(v) : ~(u64)0;
        can_hurt = true;
    }
    x ^= x << 13, x ^= x >> 7, x ^= x << 17;
    if (x % one_in) return false;
    sys_write(2, (const u8 *)"HURT\n", 5);
    return true;
}

static void view_check(void) {
    static u64 turn;
    bool in_route = rt_in_route;
    rt_in_route = false;
    if (!turn) rt_reserve(true), keep_check(), rt_reserve(false); // whatever the program may have
    if (!view_on || ++turn % VIEW_CHECK) {
        rt_in_route = in_route;
        return;
    }
    u64 mine = 0;
    for (i64 i = 0; i < ntables; i++) {
        Table *t = tables[i];
        const Part *p = part_of(t);
        i64 rows, nodes, ids;
        mine++;
        if (byid_check(&p->rows, &rows, &nodes)) view_wrong(byid_check(&p->rows, &rows, &nodes), t, 0);
        if (rows != p->n || t->n != p->n || t->last != p->last) view_wrong("the number of rows, or the last id", t, rows);
        mine += (u64)(rows + nodes);
        ByIdScan each;
        byid_scan(&each, &p->rows, INT64_MIN);
        for (Row r; (r = (Row)byid_next(&each));)
            for (i64 c = 1; c < t->d->ncols; c++) mine += far(t, r, c) != 0;
        if (t->rows.tree.top != p->rows.top || t->rows.tree.prefix != p->rows.prefix || t->rows.tree.shift != p->rows.shift) view_wrong("the view is not the version", t, 0);
        for (i64 c = 0; c < t->d->ncols; c++) {
            Index *x = t->index[c];
            if (x && (!p->by[c].there || x->ids != p->by[c].ids || x->mixed != p->by[c].mixed)) view_wrong("an index is not that of the version", t, c);
            if (!p->by[c].there) continue;
            if (byval_check(p->by[c].ids, &ids, &nodes)) view_wrong(byval_check(p->by[c].ids, &ids, &nodes), t, c);
            mine += (u64)nodes;
            Index y = {.d = type_of(t, c), .col = c, .rows = (ById *)&p->rows, .ids = p->by[c].ids, .mixed = p->by[c].mixed};
            ByIdScan all;
            byid_scan(&all, &p->rows, INT64_MIN);
            for (Row r; (r = (Row)byid_next(&all));) {
                if (!reflexive(y.d, r[c])) continue;
                Rows rows;
                Walk w;
                bool found = false;
                index_rows(&y, r[c], &rows), walk(&w, &rows);
                for (Row o; rows.n && !found && (o = walk_next(&w));) found = o == r;
                if (!found) view_wrong("a row is not in its index", t, (i64)r[0]);
                ids--;
            }
            if (ids) view_wrong("an index has a row too many", t, c);
        }
        ByIdScan all;
        Row r;
        for (i64 from = INT64_MIN; byid_scan(&all, &t->v.own, from), r = (Row)byid_next(&all); from = (i64)r[0] + 1) { // rt_show allocates: a
            // collection may take rows out of this tree in between
            Row s = (Row)byid_get(&p->rows, (i64)r[0]);
            if (!s) view_wrong("an own row stays, and the row is gone", t, (i64)r[0]);
            if (!is_shared(s) || is_shared(r)) view_wrong("a row lies in the wrong memory", t, (i64)r[0]);
            if (REC(r) || REC(s)) view_wrong("a row still has a Rec", t, (i64)r[0]);
            for (i64 c = 0; c < t->d->ncols; c++)
                if (!strEq(rt_show(type_of(t, c), s[c]), rt_show(type_of(t, c), r[c]))) // (structs are equal only to themselves)
                    view_wrong("an own row is not like the shared one, in column", t, c);
        }
    }
    seen_blocks = seen_waiting = 0;
    if (shared_check(count_block, 0)) view_wrong(shared_check(count_block, 0), 0, 0);
    versions_blocks(count_waiting, 0);
    if (seen_blocks != seen_waiting + mine) view_wrong("blocks of the shared memory belong to nobody, or are gone", 0, (i64)(seen_blocks - seen_waiting - mine));
    rt_in_route = in_route;
}
