// The versions of the shared data (native/rt/versions.c, or the file named by VERSIONS), with tables on trees.c.
//   versions model SEED COMMITS IDS     holders that come, move and go, a disk that lags behind; every version that is held is as it was,
//                                       and every block belongs to the newest version or to the lists of what goes
//   versions steps SEED COMMITS IDS     each commit dies at every store that others would see, and the next one goes on
//   versions kills SEED SECONDS IDS     processes: one commits, one syncs, four read; they are ended with kill -9 and started again.
//                                       With an odd seed the one that commits also syncs and steps back
//   versions slow SEED COMMITS IDS      one holder for the whole time beside quick ones: what waits must stay within its bound;
//                                       then very large commits whose fsync takes long
// A last number is the size of the memory in MB.
#define SHARED_TEST
#ifndef VERSIONS
#define VERSIONS "../../../native/rt/versions.c"
#endif
#include "../../../native/rt/shared.c"
#include VERSIONS
#undef shared_step
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define DIE(...) (printf(__VA_ARGS__), printf("\n"), fflush(stdout), exit(1))
#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif
static u64 seed;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }
u64 LITTLE = 8 << 20; // (of versions.c)
static i64 countdown = -1; static jmp_buf death;
void shared_step(void) { if (countdown >= 0 && countdown-- == 0) longjmp(death, 1); }

enum { TABLES = 3, HOLDERS = 8, SUM = 1000 };
typedef struct Row { u64 made; i64 id; u64 h; i64 amount; u8 rest[]; } Row;
typedef struct Table { u64 made; ById rows; ByVal ids; i64 n; } Table;
static u64 hash(i64 v) { u64 h = (u64)v * 0x9E3779B97F4A7C15ull; return h ^ h >> 32; }

static bool scarce, must_fail;

// One commit: it moves amounts between rows of all tables, adds rows with 0 and takes out such with 0. The same for the same seed.
static bool put_row(Space *s, Version *w, i64 t, i64 id, u64 h, i64 amount) {
    Table *r = commit_part(w, t, sizeof(Table)); if (!r || !s->ready(s, TREE_NODES)) return false;
    const Row *was = byid_get(&r->rows, id); u64 old = was ? was->h : 0, size = sizeof(Row) + rnd() % (rnd() % 32 ? 100 : 20000);
    Row *n = shared_take(size); if (!n) return false; *n = (Row){now, id, h, amount}; memset(n->rest, (int)(now & 255), size - sizeof(Row));
    if (was) { // at times there is no memory just here. Who goes on hears it from commit_publish
        u64 all = most_notes; bool none = scarce && rnd() % 500 == 0; if (none) most_notes = head->notes;
        bool good = commit_drop(was, was->made); most_notes = all; if (good && none && was->made == now) DIE("a block was given back without room for notes"); must_fail |= !good; if (!good && rnd() % 2) return false;
    }
    byid_set(s, &r->rows, id, to_read(n)); i64 other;
    if (!was || old != h) { // (what was made in this commit and is given back may be something else at once: `was` is not looked at any more)
        if (!s->ready(s, TREE_NODES)) return false; byval_add(s, &r->ids, h, id, &other); }
    if (was && old != h) { if (!s->ready(s, TREE_NODES)) return false; byval_cut(s, &r->ids, old, id); }
    r->n += !was; return true;
}
static bool cut_row(Space *s, Version *w, i64 t, i64 id) {
    Table *r = commit_part(w, t, sizeof(Table)); if (!r || !s->ready(s, TREE_NODES)) return false;
    const Row *was = byid_get(&r->rows, id); byid_set(s, &r->rows, id, 0); byid_trim(s, &r->rows, id);
    if (!s->ready(s, TREE_NODES)) return false;
    byval_cut(s, &r->ids, was->h, id); r->n--; return commit_drop(was, was->made);
}
static bool changes(Space *s, Version *w, i64 ids, i64 many) {
    for (; many > 0; many--) {
        i64 t = (i64)(rnd() % TABLES), u = (i64)(rnd() % TABLES), a = 1 + (i64)(rnd() % (u64)ids), b = 1 + (i64)(rnd() % (u64)ids);
        const Table *x = w->part[t], *y = w->part[u]; const Row *p = x ? byid_get(&x->rows, a) : 0, *q = y ? byid_get(&y->rows, b) : 0;
        if (p && p->amount == 0 && rnd() % 2) { if (!cut_row(s, w, t, a)) return false; continue; }
        if (p == q || !p || !q) { if (!p && !put_row(s, w, t, a, hash((i64)(rnd() % 50)), 0)) return false; continue; }
        i64 d = (i64)(rnd() % 100); u64 h = rnd() % 4 ? q->h : hash((i64)(rnd() % 50));
        if (!put_row(s, w, t, a, p->h, p->amount - d)) return false;
        q = byid_get(&((const Table *)w->part[u])->rows, b); if (!put_row(s, w, u, b, h, q->amount + d)) return false;
    }
    return true;
}
static i64 how_many(i64 ids) { return rnd() % 64 ? 1 + (i64)(rnd() % 4) : 1 + (i64)(rnd() % (u64)ids); }
static bool commit(u64 how, i64 ids) {
    must_fail = false; seed = how | 1; Space s; Version *w = commit_begin(&s); if (!w) return false;
    if (!w->part[0]) { if (!put_row(&s, w, 0, 1, hash(1), SUM)) { commit_undo(); return false; } } // all amounts together are SUM from here on
    if (!changes(&s, w, ids, how_many(ids))) { commit_undo(); return false; }
    w->end += rnd() % 4 ? 1 + rnd() % 1000 : 0; // some have no line in the journal
    bool good = commit_publish(w); if (good && must_fail) DIE("a commit counts although a block is lost"); return good;
}

// Stepping back: what the tables have that is not stored.
typedef struct Newer { Space *s; u64 since; } Newer;
static void newer_row(void *arg, const void *row) { Newer *n = arg; const Row *r = row; if (r->made >= n->since) commit_drop(r, r->made); }
static void newer(Space *s, i64 i, const void *part, u64 since, void *arg) { (void)i, (void)arg; const Table *t = part; Newer n = {s, since}; byid_free(s, &t->rows, since, newer_row, &n); byval_free(s, t->ids, since); }

// The sum of a version, and whether rows and indexes agree and are made of what they should be; a number that says what is in it.
static u64 sum_of(const Version *v, const char *who) {
    i64 sum = 0; u64 print = 1; // what is in it, not its number
    for (i64 t = 0; t < TABLES; t++) {
        const Table *r = v->part[t]; if (!r) continue;
        if (r->made > v->no) DIE("%s: version %llu has a table of version %llu", who, (unsigned long long)v->no, (unsigned long long)r->made);
        ByIdScan c; byid_scan(&c, &r->rows, INT64_MIN); i64 n = 0, found = 0;
        for (const Row *x; (x = byid_next(&c)); n++) {
            if (x->made > v->no || x->id < 1) DIE("%s: version %llu has a row of version %llu", who, (unsigned long long)v->no, (unsigned long long)x->made);
            if (n > r->n) DIE("%s: too many rows", who);
            sum += x->amount; print = (print ^ (u64)x->id ^ x->h ^ (u64)x->amount << 32 ^ x->made << 20) * 0x9E3779B97F4A7C15ull; print ^= print >> 29;
        }
        if (n != r->n) DIE("%s: version %llu: %lld rows and not %lld", who, (unsigned long long)v->no, (long long)n, (long long)r->n);
        for (i64 k = 0; k < 50; k++) {
            Found f = byval_find(r->ids, hash(k)); found += f.n; if (!f.list) { if (f.n && ((const Row *)byid_get(&r->rows, f.first))->h != hash(k)) DIE("%s: an index is wrong", who); continue; }
            ListScan l; list_scan(&l, f.list); const void *rows[LIST_RUN]; i64 m = 0;
            for (u32 q; (q = list_rows(&l, &r->rows, rows)); m += q) for (u32 i = 0; i < q; i++) if (!rows[i] || ((const Row *)rows[i])->h != hash(k)) DIE("%s: an index is wrong", who);
            if (m != f.n) DIE("%s: a list is wrong", who);
        }
        if (found != r->n) DIE("%s: version %llu: %lld ids in the index and %lld rows", who, (unsigned long long)v->no, (long long)found, (long long)r->n);
    }
    if (v->part[0] && sum != SUM) DIE("%s: version %llu: the sum is %lld", who, (unsigned long long)v->no, (long long)sum);
    return print;
}

// --- every block has its place ---

enum { MOST = 1 << 21 };
static const void **mine; static i64 nmine, nseen;
static int by_place(const void *a, const void *b) { const u8 *x = *(const u8 *const *)a, *y = *(const u8 *const *)b; return (x > y) - (x < y); }
static void own_it(const void *p) { if (nmine == MOST) DIE("MOST is too small"); mine[nmine++] = p; }
static void collect(Space *s, const void *node) { (void)s; own_it(node); }
static void collect_row(void *arg, const void *row) { (void)arg; own_it(row); }
static void collect_gone(void *arg, const void *p, bool later) { (void)arg, (void)later; own_it(p); }
static void no_waste(void) { const Queue *q = &area->state.due; u64 at = q->at; for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) if (c->g[i].made == c->g[i].until && shared_size(c->g[i].block) != CHUNK) DIE("a block waits that nobody has ever seen"); }
static void see(void *arg, const void *p, u64 size) { (void)arg, (void)size; if (nseen >= nmine || mine[nseen] != p) DIE("block %lld of %lld is lost, or belongs to nobody", (long long)nseen, (long long)nmine); nseen++; }
static void places(void) {
    const Version *v = area->cur; Space s = {.drop = collect}; nmine = nseen = 0; versions_blocks(collect_gone, 0); // (with the newest version)
    for (i64 t = 0; t < TABLES; t++) { const Table *r = v->part[t]; if (!r) continue; own_it(r); ById x = r->rows; ByVal y = r->ids; byid_free(&s, &x, 0, collect_row, 0); byval_free(&s, y, 0); }
    qsort(mine, (size_t)nmine, sizeof *mine, by_place);
    for (i64 i = 1; i < nmine; i++) if (mine[i - 1] == mine[i]) DIE("a block has two places");
    const char *bad = shared_check(see, 0); if (bad) DIE("%s", bad); if (nseen != nmine) DIE("a block has been given back that is still needed"); no_waste();
    const Version *a = area->stored; while (a != v) { const Version *n = a->next; if (!n || n->no != a->no + 1) DIE("from version %llu no way leads to the newest one", (unsigned long long)a->no); a = n; }
}

// --- holders ---

enum { WAYS = 5 };
typedef struct Hold { i64 n; const Version *v[WAYS]; u64 print[WAYS]; } Hold; // all versions that it has been on
static Hold hold[HOLDERS]; static Version stale; // a record that has been given back, with any number in it
static void some_holder(void) {
    i64 i = 1 + (i64)(rnd() % (HOLDERS - 1)); Hold *h = &hold[i]; Holder *w = &area->holder[i]; // 0 is who syncs
    for (i64 k = 0; k < h->n; k++) if (sum_of(h->v[k], "a holder") != h->print[k]) DIE("a version that is held has changed");
    if (w->coming == &stale) w->coming = h->n ? h->v[h->n - 1] : 0;
    if (h->n && h->n < WAYS && rnd() % 3 == 0) h->v[h->n] = version_forward(i), h->print[h->n] = sum_of(h->v[h->n], "who moves forward"), h->n++;
    else if (h->n && rnd() % 4 == 0) version_leave(i), h->n = 0;
    else if (!h->n) h->v[0] = version_hold(i, rnd() % 2), h->print[0] = sum_of(h->v[0], "who begins"), h->n = 1;
    if (rnd() % 4 == 0) stale.no = rnd() % 4 == 0 ? rnd() : rnd() % (area->cur->no + 1), w->coming = &stale; // it begins or moves on, and comes too late
}

// What became of the change that made a version, as the one who waits for it must see it.
enum { ASK = 64 }; static u64 asked[ASK]; static bool gone[ASK]; static i64 nasked;
static void ask(void) {
    const Version *v = version_hold(0, false); i64 left = 0;
    for (i64 i = 0; i < nasked; i++) { if (asked[i] > v->no) { asked[left] = asked[i], gone[left++] = gone[i]; continue; } if (version_lost(v, asked[i]) != gone[i]) DIE("version %llu: lost is %d", (unsigned long long)asked[i], !gone[i]); }
    nasked = left; version_leave(0);
}
static bool step_back(void) { // the disk has failed
    const Version *b = area->stored, *v = area->cur; while (b->next && b->next->end <= b->end) b = b->next;
    u64 print = sum_of(b, "what is stored"), no = v->no, from = b->no, waits = no; for (i64 i = 0; i < nasked; i++) if (asked[i] < waits) waits = asked[i];
    if (!commit_back(waits, newer, 0)) return false;
    for (i64 i = 0; i < nasked; i++) if (asked[i] > from && asked[i] <= no) gone[i] = true;
    if (area->stored != area->cur || sum_of(area->cur, "after stepping back") != print) DIE("after stepping back the content is another one"); if (from < no && (area->cur->no != no + 1 || area->cur->back != from)) DIE("another version after stepping back"); if (area->cur->end != b->end) DIE("the journal goes on at the wrong place");
    const Lost *l = area->cur->lost; if (l && from < no && l->r[0].to < waits) DIE("a range is still there that nobody waits for"); for (u64 i = 1; l && i < l->n; i++) if (l->r[i].from <= l->r[i - 1].to + 2) DIE("two ranges should be one"); return true;
}

static void model(u64 start, i64 commits, i64 ids) {
    u64 most = 0; i64 no = 0, back = 0;
    for (i64 c = 0; c < commits; c++) {
        const Version *disk = area->stored; bool good = commit(start + (u64)c * 0x9E3779B97F4A7C15ull, ids); if (area->stored != disk) DIE("a commit counts as stored");
        if (!good) no++; else if (nasked < ASK) asked[nasked] = area->cur->no, gone[nasked++] = false;
        seed = (start ^ (u64)c * 77) | 1; for (i64 k = (i64)(rnd() % 4); k > 0; k--) some_holder();
        if (rnd() % 8 == 0) { const Version *v = area->stored; for (i64 k = (i64)(rnd() % 40); k > 0 && v->next; k--) v = v->next; versions_synced(0, v->end); if (area->stored->no < v->no) DIE("stored has not moved to what is on the disk"); ask(); }
        if (rnd() % 40 == 0) { i64 many = rnd() % 3 ? 1 : 1 + (i64)(rnd() % 5); for (; many > 0; many--) { if (step_back()) back++; else no++; places(); if (rnd() % 2) ask(); if (many > 1) commit(rnd(), ids); } }
        if (c % 64 == 0) places();
        if (shared_used() > most) most = shared_used();
    }
    scarce = false;
    for (i64 i = 0; i < HOLDERS; i++) version_leave(i), hold[i].n = 0;
    for (i64 c = 0; c < 3000; c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory at the end"); }
    places(); i64 lists = area->state.due.count + area->state.slow.count; if (area->state.slow.count || lists > 2000) DIE("%lld blocks still wait", (long long)lists);
    printf("model: %lld commits, %lld times back, %llu MB at most, %lld times no memory\n", (long long)commits, (long long)back, (unsigned long long)most >> 20, (long long)no);
}

static void steps(u64 start, i64 commits, i64 ids) {
    volatile i64 deaths = 0, after = 0;
    for (volatile i64 c = 0; c < commits; c++) {
        for (volatile i64 k = 0;; k += 1 + (i64)(rnd() % 3)) {
            const Version *volatile was = area->cur; volatile u64 print = sum_of(was, "before"); const Version *volatile disk = area->stored; while (disk->next && disk->next->end <= disk->end) disk = disk->next; volatile u64 stored = sum_of(disk, "what is stored");
            countdown = k; volatile bool dead = true;
            if (!setjmp(death)) { if (c % 5 == 4) commit_back(~(u64)0, newer, 0); else commit(start + (u64)c * 0x9E3779B97F4A7C15ull, ids); dead = false; }
            countdown = -1; if (!dead) break;
            deaths++; versions_repair(); seed = (start + (u64)deaths * 7919) | 1;
            if (area->cur == was) { if (sum_of(was, "after a death") != print) DIE("commit %lld, death at store %lld: the newest version has changed", (long long)c, (long long)k); }
            else { after++; if (area->cur->no != was->no + 1) DIE("another version"); u64 is = sum_of(area->cur, "after a death"); if (c % 5 == 4 && (is != stored || area->stored != area->cur)) DIE("commit %lld, death at store %lld: it has not stepped back", (long long)c, (long long)k); }
            if (rnd() % 8 == 0) places(); else { const char *bad = shared_check(0, 0); if (bad) DIE("commit %lld, death at store %lld: %s", (long long)c, (long long)k, bad); if (was->next != area->cur && was != area->cur) DIE("the newest version is not the next one"); }
            if (area->cur != was) break;
        }
        places(); seed = (start ^ (u64)c * 77) | 1; for (i64 k = (i64)(rnd() % 4); k > 0; k--) some_holder();
        if (rnd() % 4 == 0) versions_synced(0, area->cur->end);
    }
    printf("steps: %lld commits, %lld deaths, %lld of them after the version was published\n", (long long)commits, (long long)deaths, (long long)after);
}

// Of what waits: what somebody holds, and what nobody needs any more.
static void waiting(u64 *held, u64 *waste) {
    *held = *waste = 0;
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due; u64 at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) {
            const Gone *g = &c->g[i]; bool on = false;
            for (i64 h = 0; h < HOLDERS; h++) { const Version *a = area->holder[h].first, *b = area->holder[h].last; on |= a && a->no < g->until && g->made <= b->no; }
            *(on ? held : waste) += shared_size(g->block);
        }
    }
}

static bool some(i64 many) { Space s; Version *w = commit_begin(&s); return w && changes(&s, w, 5000, many) && commit_publish(w); }
static void slow(u64 start, i64 commits, i64 ids) {
    u64 most = 0, most_held = 0, most_waste = 0; i64 at = 0; const Version *old = 0; u64 print = 0;
    for (i64 c = 0; c < commits; c++) {
        if (!commit(start + (u64)c * 0x9E3779B97F4A7C15ull, ids)) DIE("commit %lld: no memory, %llu MB used", (long long)c, (unsigned long long)shared_used() >> 20);
        if (c == commits / 4) { old = version_hold(1, true), print = sum_of(old, "the slow one"); most = 0; }
        i64 i = 2 + c % 6; seed = (u64)c * 99 + start; if (rnd() % 8 == 0) version_leave(i), version_hold(i, true); // about 50 commits for each
        versions_synced(0, area->cur->end); if (shared_used() > most) most = shared_used(), at = c;
        if (c % 16 == 0) { u64 held, waste; waiting(&held, &waste); if (held > most_held) most_held = held; if (waste > most_waste) most_waste = waste; }
    }
    u64 live = shared_used() - area->state.due.bytes - area->state.slow.bytes, bound = most_held + most_held / 2 + live + 3ull * LITTLE; // one commit may drop all that lives
    printf("tables %llu MB, held %llu MB at most, not needed by anybody %llu MB at most\n", (unsigned long long)live >> 20, (unsigned long long)most_held >> 20, (unsigned long long)most_waste >> 20); if (most_waste > bound) DIE("too much waits");
    if (sum_of(old, "the slow one") != print) DIE("the version of the slow one has changed"); places(); for (i64 i = 0; i < HOLDERS; i++) version_leave(i);
    for (i64 c = 0; c < 10; c++) if (!some(10 * ids)) DIE("no memory"); u64 behind = area->state.due.count; i64 took = 0; for (i64 c = 0; c < 20; c++) commit(start + (u64)c, 1);
    for (; area->state.due.count > 5000; took++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)took, 1)) DIE("no memory"); if (took > 1000) DIE("after %lld commits %llu of %llu blocks still wait", (long long)took, (unsigned long long)area->state.due.count, (unsigned long long)behind); } places();
    // A look at the slow ones begins while nobody holds anything; before it ends somebody comes, holds what is dropped then, and goes.
    LITTLE = 0; version_hold(1, true); for (i64 c = 0; c < 3; c++) { if (!some(3 * ids)) DIE("no memory"); versions_synced(0, ~(u64)0); } commit(start, 1);
    version_leave(1); commit(start, 1); if (!area->state.left || area->state.oldest != ~(u64)0) DIE("this look should not be over: %llu", (unsigned long long)area->state.left);
    version_hold(2, true); for (i64 c = 0; c < 10; c++) { if (!some(3)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    version_leave(2); LITTLE = 8 << 20; if (!area->state.left || area->state.left == area->state.slow.count) DIE("somebody should have held something while the look goes on");
    for (i64 c = 0; c < 4000; c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory"); } places(); if (area->state.slow.count) DIE("nobody holds anything, but %llu blocks still wait", (unsigned long long)area->state.slow.count);
    printf("slow: %lld commits, %llu MB at most (commit %lld), waiting at the end %llu + %llu MB; %llu blocks of large commits are gone after %lld more\n", (long long)commits, (unsigned long long)most >> 20, (long long)at, (unsigned long long)area->state.due.bytes >> 20, (unsigned long long)area->state.slow.bytes >> 20, (unsigned long long)behind, (long long)took);
}

// --- processes ---

typedef struct Marks { _Atomic u64 commits, reads, moves, syncs, backs; } Marks;
static Marks *marks; static bool alone; // who commits also syncs, and at times the disk fails
static _Noreturn void committer(u64 how, i64 ids) { for (u64 i = 0;; i++) { if (!commit(how * 1000003 + i * 0x9E3779B97F4A7C15ull, ids)) DIE("no memory"); marks->commits++; if (!alone) continue; u64 r = rnd(); if (r % 7 == 0) versions_synced(0, area->cur->end), marks->syncs++; if (r % 100 == 1) { if (!commit_back(~(u64)0, newer, 0)) DIE("no memory"); marks->backs++; } } }
static _Noreturn void syncer(u64 how) { seed = how | 1; while (alone) pause(); for (;;) { const Version *v = version_hold(0, true); u64 end = v->end; if (rnd() % 4 == 0) nanosleep(&(struct timespec){0, (long)(rnd() % 2000000)}, 0); versions_synced(0, end); marks->syncs++; } }
static _Noreturn void reader(u64 how, i64 me) {
    seed = how | 1; u64 before = 0;
    for (;;) {
        const Version *v = version_hold(me, rnd() % 2); if (v->no < before && 0) DIE("back"); before = v->no; u64 a = sum_of(v, "a reader");
        if (rnd() % 4 == 0) { const Version *w = version_forward(me); if (w->no < v->no) DIE("a reader: moving forward went back"); u64 b = sum_of(w, "who moves forward"); if (sum_of(w, "who moves forward") != b) DIE("a version that is held has changed"); marks->moves++; }
        if (rnd() % 64 == 0) nanosleep(&(struct timespec){0, (long)(rnd() % 20000000)}, 0);
        if (sum_of(v, "a reader") != a) DIE("a version that is held has changed");
        version_leave(me); marks->reads++;
    }
}
static pid_t start_one(i64 who, u64 how, i64 ids) { pid_t p = fork(); if (p) return p; if (who == 0) syncer(how); if (who == 1) committer(how, ids); reader(how, who); }
static void kills(u64 start, i64 seconds, i64 ids) {
    marks = mmap(0, sizeof *marks, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); enum { MANY = 6 }; pid_t p[MANY]; i64 dead[3] = {0}, inside = 0, just = 0; u64 k = start;
    if (!commit(start, ids)) DIE("no memory");
    for (i64 i = 0; i < MANY; i++) p[i] = start_one(i, ++k * 31, ids);
    time_t end = time(0) + seconds;
    while (time(0) < end) {
        nanosleep(&(struct timespec){0, (long)(rnd() % 4000000)}, 0); i64 i = rnd() % 2 ? 1 : (i64)(rnd() % MANY); int st;
        pid_t bad = waitpid(-1, &st, WNOHANG); if (bad > 0) DIE("a process ended by itself: %x", st);
        kill(p[i], SIGKILL); waitpid(p[i], &st, 0); if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGKILL) DIE("a process ended by itself: %x", st);
        dead[i > 1 ? 2 : i]++;
        if (i == 1) { u64 no = area->cur->no; if (head->notes) inside += head->version > no, just += head->version <= no; versions_repair(); sum_of(area->cur, "after a death"); const char *wrong = shared_check(0, 0); if (wrong) DIE("%s", wrong); }
        else version_leave(i);
        p[i] = start_one(i, ++k * 31, ids);
    }
    for (i64 i = 0; i < MANY; i++) { int st; pid_t bad = waitpid(p[i], &st, WNOHANG); if (bad > 0) DIE("a process ended by itself: %x", st); kill(p[i], SIGKILL); waitpid(p[i], &st, 0); }
    versions_repair(); for (i64 i = 0; i < HOLDERS; i++) version_leave(i);
    places(); u64 used = shared_used(); for (i64 c = 0; c < 5000 && (area->state.slow.count || area->state.due.count > 2000); c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory at the end"); }
    places(); if (area->state.slow.count) DIE("%llu blocks still wait", (unsigned long long)area->state.slow.count);
    printf("kills: committer %lld (%lld in a commit, %lld just after one was published), syncer %lld, readers %lld; %llu commits, %llu reads, %llu moves, %llu syncs, %llu times back, %llu MB, then %llu\n", (long long)dead[1], (long long)inside, (long long)just, (long long)dead[0], (long long)dead[2],
           (unsigned long long)marks->commits, (unsigned long long)marks->reads, (unsigned long long)marks->moves, (unsigned long long)marks->syncs, (unsigned long long)marks->backs, (unsigned long long)used >> 20, (unsigned long long)shared_used() >> 20);
}

int main(int argc, char **argv) {
    if (argc < 5) DIE("see the top of the file");
    u64 start = strtoull(argv[2], 0, 10) * 0x9E3779B97F4A7C15ull | 1; seed = start; i64 many = atoll(argv[3]), ids = atoll(argv[4]); mine = malloc(MOST * sizeof *mine);
    if (!shared_open((argc > 5 ? (u64)atoll(argv[5]) : 1024) << 20) || !versions_open(HOLDERS, TABLES)) DIE("no memory");
    if (argv[1][1] != 'l') LITTLE = (u64[]){0, 3000, 100000, 8 << 20}[strtoull(argv[2], 0, 10) % 4];
    scarce = argv[1][0] == 'm';
    alone = strtoull(argv[2], 0, 10) % 2;
    if (argv[1][0] == 'm') model(start, many, ids); else if (argv[1][1] == 't') steps(start, many, ids); else if (argv[1][0] == 'k') kills(start, many, ids); else slow(start, many, ids);
    printf("VERSIONS OK\n");
    return 0;
}
