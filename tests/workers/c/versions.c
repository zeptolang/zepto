// The versions of the shared data (native/rt/versions.c, or the file named by VERSIONS), with tables on trees.c.
//   versions model SEED COMMITS IDS     holders that come, move and go, a disk that lags behind; every version that is held is as it was,
//                                       and every block belongs to the newest version or to the lists of what goes
//   versions steps SEED COMMITS IDS     each commit dies at every store that others would see, and the next one goes on
//   versions kills SEED SECONDS IDS     processes: one commits, one syncs, four read; they are ended with kill -9 and started again.
//                                       With an odd seed the one that commits also syncs and steps back
//   versions full SEED ROUNDS IDS       a memory that is full because somebody holds a version: it must work again when he has gone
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

enum { MANY = 6 }; static pid_t child[MANY], parent; // whoever gives up, no process may stay behind
static _Noreturn void give_up(void) { fflush(stdout); if (getpid() == parent) for (int i = 0; i < MANY; i++) if (child[i] > 0) kill(child[i], SIGKILL); exit(1); }
#define DIE(...) (printf(__VA_ARGS__), printf("\n"), give_up())
#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif
static u64 seed;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }
u64 LITTLE = 8 << 20; // (of versions.c)
static i64 countdown = -1; static jmp_buf death;
static const Version *only_after; // stores count only when this is not the newest version any more
static const Version *squeeze_after; static u64 squeeze; // from this version on there is room for so few notes
void shared_step(void) {
#ifndef COST // (commit_cost.c: it is not in the product)
    if (squeeze && area->cur != squeeze_after) most_notes = squeeze; if (countdown >= 0 && area->cur != only_after && countdown-- == 0) longjmp(death, 1);
#endif
}
static i64 meanwhile; static u64 mix, mix_disk; static i64 mix_ids; // while who syncs looks at the next version, others commit

enum { TABLES = 3, HOLDERS = 8, SUM = 1000 };
typedef struct Row { u64 made; i64 id; u64 h; i64 amount; u8 rest[]; } Row;
typedef struct Table { u64 made; ById rows; ByVal ids; i64 n; } Table;
static u64 hash(i64 v) { u64 h = (u64)v * 0x9E3779B97F4A7C15ull; return h ^ h >> 32; }

static bool scarce, must_fail;

// One commit: it moves amounts between rows of all tables, adds rows with 0 and takes out such with 0. The same for the same seed.
static bool put_row(Space *s, Version *w, i64 t, i64 id, u64 h, i64 amount) {
    Table *r = commit_part(w, t, sizeof(Table)); if (!r || !s->ready(s, TREE_NODES)) return false;
    const Row *was = byid_get(&r->rows, id); u64 old = was ? was->h : 0, size = sizeof(Row) + rnd() % (rnd() % 32 ? 100 : 20000);
    Row *n = commit_take(size); if (!n) return false; if (n->made != now) DIE("a new block does not say who has made it"); *n = (Row){now, id, h, amount}; memset(n->rest, (int)(now & 255), size - sizeof(Row));
    if (was) { // at times there is no memory just here. Who goes on hears it from commit_publish
        u64 all = most_notes; bool none = scarce && rnd() % 500 == 0; if (none) most_notes = head->notes;
        bool good = commit_drop(was, was->made); most_notes = all; if (good && none && was->made == now) DIE("a block was given back without room for notes"); must_fail |= !good; if (!good && rnd() % 2) return false;
    }
    u64 room = most_notes; if (scarce && rnd() % 500 == 0) most_notes = head->notes; // no memory for the nodes of this change
    byid_set(s, &r->rows, id, to_read(n)); i64 other; most_notes = room; must_fail |= astray > 0;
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
static bool try_commit(u64 how, i64 ids) {
    must_fail = false; seed = how | 1; Space s; Version *w = commit_begin(&s); if (!w) return false;
    if (!w->part[0]) { if (!put_row(&s, w, 0, 1, hash(1), SUM)) { commit_undo(); return false; } } // all amounts together are SUM from here on
    if (!changes(&s, w, ids, how_many(ids))) { commit_undo(); return false; }
    w->end += rnd() % 4 ? 1 + rnd() % 1000 : 0; // some have no line in the journal
    bool good = commit_publish(w); if (good && must_fail) DIE("a commit counts although a block is lost"); return good;
}
static bool commit(u64 how, i64 ids) { // at times there is room for few notes: then what is given back needs many small commits
    u64 all = most_notes, few = 4 * CALM + how / 8 % 1000; if (scarce && how % 8 == 0) most_notes = few; if (scarce && how % 8 < 3) squeeze = few, squeeze_after = area->cur;
    bool good = try_commit(how, ids); squeeze = 0, most_notes = all; return good;
}
void versions_walk(void) {
    if (!mix_ids || meanwhile || (mix = mix * 0x5851F42D4C957F2Dull + 99) >> 62) return;
    u64 was = seed, disk = area->disk; meanwhile = 1; for (u64 k = mix >> 40 & 7; k > 0; k--) {
        if (mix >> 45 & 1 && mix_disk <= disk) area->disk = mix_disk; // who commits has read this word before
        commit(mix * k, mix_ids); area->disk = disk;
        if (mix >> 46 & 1) { Space s; if (!commit_begin(&s)) continue; for (i64 i = 0; i < 40; i++) { u64 *p = commit_take(sizeof(Version) + 8 * TABLES); if (p) memset(p, i % 2 ? 0xFF : 0, sizeof(Version)); } commit_undo(); break; } // what is given back is overwritten, and that never counts
    }
    meanwhile = 0, seed = was;
}

// `stored` is the last version that is on the disk, and from there a way leads to the newest one.
static void way(void) {
    const Version *a = area->stored, *v = area->cur, *n = a->next; if (a->end > area->disk) DIE("a version counts as stored that is not on the disk");
    if (n && n->end <= area->disk) DIE("version %llu is on the disk, but %llu is the stored one", (unsigned long long)n->no, (unsigned long long)a->no);
    while (a != v) { n = a->next; if (!n || n->no != a->no + 1) DIE("from version %llu no way leads to the newest one", (unsigned long long)a->no); a = n; }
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
static void no_waste(void) {
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due; u64 at = q->at, count = 0, bytes = 0, until = 0;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) {
            const Gone *g = &c->g[i]; count++; if (g->made == g->until) DIE("a block waits that nobody has ever seen"); if (!k && g->until < until && until > area->stored->no) DIE("the list is not in order"); until = g->until; if (g->block) bytes += shared_size(g->block);
        }
        if (count != q->count || bytes != q->bytes) DIE("a list has %llu blocks with %llu bytes, and not %llu with %llu", (unsigned long long)count, (unsigned long long)bytes, (unsigned long long)q->count, (unsigned long long)q->bytes);
    }
}
static void see(void *arg, const void *p, u64 size) { (void)arg, (void)size; if (nseen >= nmine || mine[nseen] != p) DIE("block %lld of %lld is lost, or belongs to nobody", (long long)nseen, (long long)nmine); nseen++; }
static void places(void) {
    const Version *v = area->cur; Space s = {.drop = collect}; nmine = nseen = 0; versions_blocks(collect_gone, 0); // (with the newest version)
    for (i64 t = 0; t < TABLES; t++) { const Table *r = v->part[t]; if (!r) continue; own_it(r); ById x = r->rows; ByVal y = r->ids; byid_free(&s, &x, 0, collect_row, 0); byval_free(&s, y, 0); }
    qsort(mine, (size_t)nmine, sizeof *mine, by_place);
    for (i64 i = 1; i < nmine; i++) if (mine[i - 1] == mine[i]) DIE("a block has two places");
    const char *bad = shared_check(see, 0); if (bad) DIE("%s", bad); if (nseen != nmine) DIE("a block has been given back that is still needed"); no_waste(); way();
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
    const Version *b = area->stored, *v = area->cur;
    u64 print = sum_of(b, "what is stored"), no = v->no, from = b->no, end = b->end, waits = no; for (i64 i = 0; i < nasked; i++) if (asked[i] < waits) waits = asked[i];
    u64 all = most_notes; if (scarce && rnd() % 8 == 0) most_notes = 4 * CALM + rnd() % 1000; bool good = commit_back(waits, newer, 0); most_notes = all; if (!good) return false;
    for (i64 i = 0; i < nasked; i++) if (asked[i] > from && asked[i] <= no) gone[i] = true;
    if (area->stored != area->cur || sum_of(area->cur, "after stepping back") != print) DIE("after stepping back the content is another one"); if (from < no && (area->cur->no != no + 1 || area->cur->back != from)) DIE("another version after stepping back"); if (area->cur->end != end || area->disk != end) DIE("the journal goes on at the wrong place"); if (from < no && nasked < ASK) asked[nasked] = no + 1, gone[nasked++] = false; // never lost, also if the disk fails again
   
    const Lost *l = area->cur->lost; if (l && from < no && l->r[0].to < waits) DIE("a range is still there that nobody waits for"); for (u64 i = 1; l && i < l->n; i++) if (l->r[i].from <= l->r[i - 1].to + 1) DIE("a version that has the content of the stored one is in a range"); return true;
}

// A commit for which there is no memory: afterwards only that waits which somebody holds, or which the disk does not know to be gone.
static void none_left(const char *when, bool chunks) {
    for (i64 i = 0; i < HOLDERS; i++) if (area->holder[i].coming == &stale) area->holder[i].coming = area->holder[i].last;
    u64 all = most_notes; if (rnd() % 2) most_notes = 4 * CALM + rnd() % 1000; Space s; Version *w = commit_begin(&s); if (w) { if (commit_take(1ull << 40)) DIE("more memory than there is"); if (rnd() % 2) commit_undo(); else if (commit_publish(w)) DIE("a commit without memory counts"); } most_notes = all;
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due; u64 at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) {
            const Gone *g = &c->g[i]; bool on = g->until > area->stored->no; for (i64 h = 0; h < HOLDERS && !on; h++) { const Version *a = area->holder[h].first, *b = area->holder[h].last; on = a && a->no < g->until && g->made <= b->no; }
            if (!c->g[i].block) { if (chunks) DIE("%s: a commit had no memory, and still a list has holes", when); continue; }
            if (chunks && q->used != q->first) DIE("%s: a commit had no memory, and still a chunk waits that is used up", when);
            if (!on) DIE("%s: a commit had no memory, and still %llu + %llu blocks wait, and this one for nothing", when, (unsigned long long)area->state.due.count, (unsigned long long)area->state.slow.count);
        }
    }
}

static void model(u64 start, i64 commits, i64 ids) {
    u64 most = 0; i64 no = 0, back = 0;
    for (i64 c = 0; c < commits; c++) {
        bool good = commit(start + (u64)c * 0x9E3779B97F4A7C15ull, ids); way(); mix_ids = 0;
        if (!good) no++; else if (nasked < ASK) asked[nasked] = area->cur->no, gone[nasked++] = false;
        seed = (start ^ (u64)c * 77) | 1; for (i64 k = (i64)(rnd() % 4); k > 0; k--) some_holder();
        if (rnd() % 8 == 0) { const Version *v = area->stored; for (i64 k = (i64)(rnd() % 40); k > 0 && v->next; k--) v = v->next; u64 no = v->no, end = v->end; if (v->next && v->next->end > end) end += rnd() % (v->next->end - end); // (at times a part of the next line, too)
            mix_ids = rnd() % 2 ? ids : 0; mix_disk = area->disk + rnd() % (end - area->disk + 1); // (who has synced so far is dead, and nobody has looked at it)
            versions_synced(0, end); mix_ids = 0; if (area->stored->no < no) DIE("stored has not moved to what is on the disk"); way(); ask(); }
        if (rnd() % 40 == 0) { i64 many = rnd() % 3 ? 1 : 1 + (i64)(rnd() % 5); for (; many > 0; many--) { if (step_back()) back++; else no++; places(); if (rnd() % 2) ask(); if (many > 1) commit(rnd(), ids); } }
        if (c % 64 == 0) places();
        if (rnd() % 64 == 0) none_left("model", true), way();
        if (shared_used() > most) most = shared_used();
    }
    scarce = false;
    for (i64 i = 0; i < HOLDERS; i++) version_leave(i), hold[i].n = 0;
    for (i64 c = 0; c < 3000; c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory at the end"); }
    places(); i64 lists = area->state.due.count + area->state.slow.count; if (area->state.slow.count || lists > 2000) DIE("%lld blocks still wait", (long long)lists);
    i64 chunks = 0; for (i64 k = 0; k < 2; k++) { const Queue *q = k ? &area->state.slow : &area->state.due; for (const Chunk *c = chunk(q->used); c; c = (u64)c == q->last ? 0 : c->next) chunks++; } if (chunks > lists / GONE + 6) DIE("%lld chunks for %lld blocks", (long long)chunks, (long long)lists);
    printf("model: %lld commits, %lld times back, %llu MB at most, %lld times no memory\n", (long long)commits, (long long)back, (unsigned long long)most >> 20, (long long)no);
}

static void steps(u64 start, i64 commits, i64 ids) {
    volatile i64 deaths = 0, after = 0, later = 0;
    for (volatile i64 c = 0; c < commits; c++) {
        for (volatile i64 k = 0;; k += 1 + (i64)(rnd() % 3)) {
            const Version *volatile was = area->cur; volatile u64 no = was->no, print = sum_of(was, "before"), stored = sum_of(area->stored, "what is stored");
            countdown = k; volatile bool dead = true;
            if (!setjmp(death)) { if (c % 5 == 4) commit_back(~(u64)0, newer, 0); else commit(start + (u64)c * 0x9E3779B97F4A7C15ull, ids); dead = false; }
            countdown = -1; if (!dead) break;
            deaths++; for (volatile i64 again = (i64)(rnd() % 3); again > 0; again--) { countdown = (i64)(rnd() % 40); if (!setjmp(death)) versions_repair(); countdown = -1; } versions_repair(); // who repairs dies, too
            seed = (start + (u64)deaths * 7919) | 1;
            if (area->cur == was) { if (sum_of(was, "after a death") != print) DIE("commit %lld, death at store %lld: the newest version has changed", (long long)c, (long long)k); }
            else { after++; if (area->cur->no != no + 1) DIE("another version"); u64 is = sum_of(area->cur, "after a death"); if (c % 5 == 4 && (is != stored || area->stored != area->cur)) DIE("commit %lld, death at store %lld: it has not stepped back", (long long)c, (long long)k); }
            if (rnd() % 8 == 0) places(); else { const char *bad = shared_check(0, 0); if (bad) DIE("commit %lld, death at store %lld: %s", (long long)c, (long long)k, bad); way(); }
            if (area->cur != was) break;
        }
        places(); seed = (start ^ (u64)c * 77) | 1; for (i64 k = (i64)(rnd() % 4); k > 0; k--) some_holder();
        if (rnd() % 4 == 0) versions_synced(0, area->cur->end);
        for (volatile i64 k = 0; k < 40; k++) { // and at each store after the one that has published it, among them all that give back
            volatile u64 how = start + (u64)c * 1009 + (u64)k * 0x9E3779B97F4A7C15ull, no = area->cur->no, room = most_notes; if (k % 4 == 3) most_notes = 1000;
            countdown = k < 20 ? k : (i64)(how >> 32 & 255), only_after = area->cur; volatile bool dead = true; if (!setjmp(death)) { commit(how, ids); dead = false; }
            countdown = -1, only_after = 0; if (dead) { later++; if (area->cur->no != no + 1) DIE("another version"); versions_repair(); }
            most_notes = room; if (k % 5 == 0) places(); else way(); if (k % 7 == 0) versions_synced(0, area->cur->end);
        }
    }
    printf("steps: %lld commits, %lld deaths, and %lld after the version was published\n", (long long)commits, (long long)(deaths - after), (long long)(after + later));
}

// Of what waits: what somebody holds, and what nobody needs any more.
static void waiting(u64 *held, u64 *waste) {
    *held = *waste = 0;
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due; u64 at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) {
            const Gone *g = &c->g[i]; bool on = false; if (!g->block) continue;
            for (i64 h = 0; h < HOLDERS; h++) { const Version *a = area->holder[h].first, *b = area->holder[h].last; on |= a && a->no < g->until && g->made <= b->no; }
            *(on ? held : waste) += shared_size(g->block);
        }
    }
}

static void commit_many(i64 ids, i64 many) { Space s; Version *w = commit_begin(&s); if (!w) return; if (changes(&s, w, ids, many)) commit_publish(w); else commit_undo(); }
static bool some(i64 many) { Space s; Version *w = commit_begin(&s); if (!w) return false; w->end++; return changes(&s, w, 5000, many) && commit_publish(w); }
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
    for (i64 c = 0; c < 10; c++) if (!some(10 * ids)) DIE("no memory"); u64 behind = area->state.due.count; i64 took = 0; if (behind < 20 * (u64)ids) DIE("large commits should wait for the disk"); for (i64 c = 0; c < 20; c++) commit(start + (u64)c, 1);
    for (; area->state.due.count > 5000; took++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)took, 1)) DIE("no memory"); if (took > 700) DIE("after %lld commits %llu of %llu blocks still wait", (long long)took, (unsigned long long)area->state.due.count, (unsigned long long)behind); } places();
    // A look at the slow ones begins while nobody holds anything; before it ends somebody comes, holds what is dropped then, and goes.
    LITTLE = 0; version_hold(1, true); for (i64 c = 0; c < 3; c++) { if (!some(3 * ids)) DIE("no memory"); versions_synced(0, ~(u64)0); } commit(start, 1);
    version_leave(1); for (i64 c = 0; c < 1000 && area->state.oldest != ~(u64)0; c++) commit(start, 1); // (one that has begun ends first)
    if (!area->state.left || area->state.oldest != ~(u64)0) DIE("this look should not be over: %llu", (unsigned long long)area->state.left);
    version_hold(2, true); for (i64 c = 0; c < 10; c++) { if (!some(3)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    version_leave(2); LITTLE = 8 << 20; if (!area->state.left || area->state.left == area->state.slow.count) DIE("somebody should have held something while the look goes on");
    for (i64 c = 0; c < 4000; c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory"); } places(); if (area->state.slow.count) DIE("nobody holds anything, but %llu blocks still wait", (unsigned long long)area->state.slow.count);
    squeeze = 300, squeeze_after = area->cur; if (!some(ids)) DIE("no memory"); squeeze = 0; if (area->state.due.count) DIE("nobody holds anything, but %llu blocks still wait after a commit with few notes", (unsigned long long)area->state.due.count);
    printf("slow: %lld commits, %llu MB at most (commit %lld), waiting at the end %llu + %llu MB; %llu blocks of large commits are gone after %lld more\n", (long long)commits, (unsigned long long)most >> 20, (long long)at, (unsigned long long)area->state.due.bytes >> 20, (unsigned long long)area->state.slow.bytes >> 20, (unsigned long long)behind, (long long)took);
}

// --- processes ---

typedef struct Marks { _Atomic u64 commits, reads, moves, syncs, backs; } Marks;
static Marks *marks; static bool alone; // who commits also syncs, and at times the disk fails
static _Noreturn void committer(u64 how, i64 ids) { for (u64 i = 0;; i++) { if (!commit(how * 1000003 + i * 0x9E3779B97F4A7C15ull, ids)) DIE("no memory"); marks->commits++; if (!alone) continue; u64 r = rnd(); if (r % 7 == 0) versions_synced(0, area->cur->end), marks->syncs++; if (r % 100 == 1) { if (!commit_back(~(u64)0, newer, 0)) DIE("no memory"); marks->backs++; } } }
static _Noreturn void syncer(u64 how) { seed = how | 1; while (alone) pause(); for (;;) { const Version *v = version_hold(0, true); u64 end = v->end; version_leave(0); if (rnd() % 4 == 0) nanosleep(&(struct timespec){0, (long)(rnd() % 2000000)}, 0); versions_synced(0, end); marks->syncs++; } }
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
static pid_t start_one(i64 who, u64 how, i64 ids) { pid_t p = fork(); if (p) return p; alarm(100); // also if the parent is killed
    if (who == 0) syncer(how); if (who == 1) committer(how, ids); reader(how, who); }
static void kills(u64 start, i64 seconds, i64 ids) {
    marks = mmap(0, sizeof *marks, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); pid_t *p = child; parent = getpid(); i64 dead[3] = {0}, inside = 0, just = 0; u64 k = start;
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
    versions_synced(0, area->disk); // the next one who syncs begins with this: the last one may have died before he looked
    places(); u64 used = shared_used(); for (i64 c = 0; c < 5000 && (area->state.slow.count || area->state.due.count > 2000); c++) { versions_synced(0, ~(u64)0); if (!commit(start + (u64)c, 1)) DIE("no memory at the end"); }
    places(); if (area->state.slow.count) DIE("%llu blocks still wait", (unsigned long long)area->state.slow.count);
    printf("kills: committer %lld (%lld in a commit, %lld just after one was published), syncer %lld, readers %lld; %llu commits, %llu reads, %llu moves, %llu syncs, %llu times back, %llu MB, then %llu\n", (long long)dead[1], (long long)inside, (long long)just, (long long)dead[0], (long long)dead[2],
           (unsigned long long)marks->commits, (unsigned long long)marks->reads, (unsigned long long)marks->moves, (unsigned long long)marks->syncs, (unsigned long long)marks->backs, (unsigned long long)used >> 20, (unsigned long long)shared_used() >> 20);
}

// Somebody holds a version until what waits has filled the memory; then everything that is still free goes, too, and he leaves. From
// then on commits must work again with nothing but what they give back themselves.
static const void *ballast[1 << 15]; static i64 nballast;
static void fill_up(void) { // more than once: a commit gives back the chunks that the one before has used up
    for (i64 k = 0; k < 3; k++) { i64 had = nballast; Space s; Version *w = commit_begin(&s); if (!w) return; for (void *q; (q = shared_take(4096)); ) ballast[nballast++] = to_read(q); if (!commit_publish(w)) nballast = had; }
}
static void empty_again(void) { Space s; Version *w = commit_begin(&s); if (!w && !(w = commit_begin(&s))) DIE("no memory, and nobody holds anything"); // the first one may fail: then it gives back what the second one needs
    while (nballast) shared_give(ballast[--nballast]); if (!commit_publish(w)) DIE("no memory"); }

// Blocks that somebody needs stand before others that nobody needs, in the first list or in that of the slow ones, and there is no
// memory for a chunk, so that they cannot be moved out of the way.
static void narrow(i64 ids, bool in_slow) {
    u64 little = LITTLE; LITTLE = in_slow ? 0 : 1ull << 40; i64 many = 20 + (i64)(rnd() % 300);
    version_hold(1, true); for (i64 c = 0; c < 2; c++) commit_many(ids, many);
    version_hold(2, true); for (i64 c = 0; c < 4; c++) commit_many(ids, many);
    fill_up(); version_leave(2); none_left("the first ones are needed", false); version_leave(1); if (nballast) empty_again(); LITTLE = little;
}
static void full(u64 start, i64 rounds, i64 ids) {
    i64 none = 0; if (!commit(start, ids)) DIE("no memory");
    for (i64 c = 0; c < 400 && shared_used() < (npages * SPAGE) / 4; c++) { if (!commit(rnd(), ids)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    for (i64 r = 0; r < rounds; r++) {
        seed = start + (u64)r * 0x9E3779B97F4A7C15ull; narrow(ids, r % 2); seed = start + (u64)r * 0x9E3779B97F4A7C15ull; version_hold(1, true); for (i64 c = 0, fails = 0; fails < 5 && c < 300000; c++) { if (!commit(rnd(), ids)) fails++, none++; versions_synced(0, ~(u64)0); }
        if (r % 2) none_left("full, and somebody holds a version", false);
        Space s; Version *w = commit_begin(&s); bool aligned = false;
        if (w) { // the last chunk has room for ten more blocks, and there is no memory for another chunk
            for (void *p; !failed && st.due.end != GONE - 10 && (p = shared_take(32)); ) { *(u64 *)p = now - 1; commit_drop(to_read(p), now - 1); }
            for (void *p; (p = shared_take(4096)); ) ballast[nballast++] = to_read(p); aligned = commit_publish(w); if (!aligned) nballast = 0;
        }
        if (aligned) { u64 little = LITTLE; if (r % 4 < 2) LITTLE = 0; for (i64 c = 0; c < (r % 2 ? 20 : 400); c++) { Version *v = commit_begin(&s); if (v) commit_publish(v); versions_synced(0, ~(u64)0); } LITTLE = little; }
        version_leave(1); i64 works = 0, tries = 0; u64 waits = area->state.due.count + area->state.slow.count; if (r % 3 == 0) none_left("full", true);
        for (; tries < 400; tries++) { Space s2; Version *v = commit_begin(&s2); if (v && commit_publish(v)) works++; versions_synced(0, ~(u64)0); }
        if (works < 390) DIE("round %lld: nobody holds anything any more, %llu blocks waited, and only %lld of %lld empty commits work", (long long)r, (unsigned long long)waits, (long long)works, (long long)tries);
        w = commit_begin(&s); for (void *q; w && (q = shared_take(4096)); ) ballast[nballast++] = to_read(q); if (!w || !commit_publish(w)) DIE("no memory"); // the same when what lives has filled it
        for (i64 k = 0; k < 400; k++) { Space s2; Version *v = commit_begin(&s2); if (!v || !commit_publish(v)) DIE("round %lld: full of what lives, and an empty commit does not work", (long long)r); }
        w = commit_begin(&s); while (w && nballast) shared_give(ballast[--nballast]); if (!w || !commit_publish(w)) DIE("no memory");
        for (i64 c = 0; c < 3000 && area->state.due.count + area->state.slow.count > 1000; c++) commit(rnd(), 1), versions_synced(0, ~(u64)0); places();
    }
    printf("full: %lld rounds, %lld times no memory\n", (long long)rounds, (long long)none);
}

// Small blocks, and one in 100 of them lives on, so that what is given back frees no page; one that a slow run needs stands first.
// The disk is slow at the beginning. Then the holes have all the memory, in chunks that are still in the lists.
static const void *made[2000]; static i64 nmade; static u64 room_of = 64;
static bool blocks(i64 many, i64 stay) { // drops those that the last one has made, and makes others
    static const void *new[2000]; i64 n = 0; Space s; Version *w = commit_begin(&s); if (!w) return false;
    for (i64 i = 0; !failed && i < nmade; i++) commit_drop(made[i], *(const u64 *)made[i]);
    for (i64 i = 0; !failed && i < many; i++) { void *p = commit_take(room_of); if (p && (!stay || i % stay)) new[n++] = to_read(p); }
    if (failed) { commit_undo(); return false; } w->end++; if (!commit_publish(w)) return false; memcpy(made, new, sizeof new), nmade = n; return true;
}
static void holes(void) {
    // Who clears up for want of memory dies in the middle of it, which takes several commits. The next one must not believe that all is done.
    u64 little = LITTLE; LITTLE = 8 << 20, room_of = 1000; Space s; Version *w; volatile i64 deaths = 0; for (volatile i64 r = 0; r < 100; r++) {
        version_leave(1); version_hold(1, true); for (i64 i = 0; i < 4; i++) { if (!blocks(1000, 0)) DIE("no memory"); versions_synced(0, ~(u64)0); }
        u64 all = most_notes; most_notes = 4 * CALM + 100; countdown = (i64)(rnd() % 30000);
        if (!setjmp(death)) { if (!(w = commit_begin(&s)) || commit_take(1ull << 40)) DIE("this cannot be"); commit_undo(); } else deaths++, versions_repair();
        countdown = -1, most_notes = all; none_left("somebody has died while he cleared up", true); const char *bad = shared_check(0, 0); if (bad) DIE("%s", bad);
    }
    room_of = 64, LITTLE = little; version_leave(1);
    if (!blocks(2, 0)) DIE("no memory"); area->disk = 0; versions_synced(0, area->cur->end); version_hold(1, true);
    while (blocks(2000, 100)) {} for (i64 m = 1000; m; m /= 2) while (blocks(m, 100)) {} versions_synced(0, ~(u64)0);
    i64 large = 0, small = 0; for (i64 i = 0; i < 1000; i++) if (blocks(2000, 0)) large++, versions_synced(0, ~(u64)0); for (i64 i = 0; i < 1000; i++) if (blocks(1, 0)) small++, versions_synced(0, ~(u64)0);
    if (large < 990 || small < 990) DIE("only holes are left, and of 1000 large commits %lld work, of 1000 small ones %lld", (long long)large, (long long)small);
    // While there is no memory: a short run comes and goes, and nobody looks at everything again because of it.
    version_leave(1); version_hold(1, true); for (i64 i = 0; i < 4; i++) { if (!blocks(1000, 0)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    none_left("a slow run", false); u64 seen = area->state.seen; version_hold(2, true); none_left("a short run", false); if (area->state.seen != seen) DIE("a short run makes everybody look again"); version_leave(2);
    // Somebody seems to hold more than he does, because the record that he has announced is something else by now. That passes.
    LITTLE = 8 << 20; version_leave(1); version_hold(1, true); const Version *is = area->holder[1].coming; for (i64 i = 0; i < 4; i++) { if (!blocks(1000, 0)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    stale.no = ~(u64)0; area->holder[1].coming = &stale; w = commit_begin(&s); if (!w || commit_take(1ull << 40)) DIE("this cannot be"); commit_undo(); area->holder[1].coming = is; none_left("a number that means nothing has gone", false);
    printf("holes: %lld and %lld of 1000 commits; %lld deaths of 100\n", (long long)large, (long long)small, (long long)deaths);
}

int main(int argc, char **argv) {
    if (argc < 5) DIE("see the top of the file");
    u64 start = strtoull(argv[2], 0, 10) * 0x9E3779B97F4A7C15ull | 1; seed = start; i64 many = atoll(argv[3]), ids = atoll(argv[4]); mine = malloc(MOST * sizeof *mine);
    if (!shared_open((argc > 5 ? (u64)atoll(argv[5]) : 1024) << 20) || !versions_open(HOLDERS, TABLES)) DIE("no memory");
    if (argv[1][1] != 'l') LITTLE = (u64[]){0, 3000, 100000, 8 << 20}[strtoull(argv[2], 0, 10) % 4];
    scarce = argv[1][0] == 'm';
    alone = strtoull(argv[2], 0, 10) % 2;
    if (argv[1][0] == 'h') holes(); else if (argv[1][0] == 'f') full(start, many, ids); else if (argv[1][0] == 'm') model(start, many, ids); else if (argv[1][1] == 't') steps(start, many, ids); else if (argv[1][0] == 'k') kills(start, many, ids); else slow(start, many, ids);
    printf("VERSIONS OK\n");
    return 0;
}
