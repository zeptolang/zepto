// Random changes of the two trees (native/rt/trees.c) against plain arrays, with old versions that must stay as they were.
//   trees SEED STEPS IDS VALUES [PHASE]      the table grows and shrinks again in so many steps; IDS: ids are taken from so many; 0: also negative and very far apart; -1: as programs do it, each id
//                                    is the last one + 1, and mostly the oldest rows go
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../../native/rt/trees.h"

#define DIE(...) (printf(__VA_ARGS__), printf("\n"), exit(1))
static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }

// Blocks are made and dropped as a commit does it: what was made in this version is freed at once, the rest when no version
// needs it any more. (Both addresses of a block are the same here; versions.c in this folder has two.)
static i64 live, taken, most;
typedef struct Dead { void *p; u64 made, until; } Dead;
static Dead *dead; static i64 ndead, cdead;
static void *take(Space *s, u64 size) { (void)s; live++, taken++; if (size > TREE_MOST) DIE("TREE_MOST is too small"); char *p = malloc(size); memset(p, 0xA5, size); return p; }
static void drop(Space *s, const void *node) {
    u64 made = *(const u64 *)node;
    if (made > s->now) DIE("a node of the future is dropped");
    if (s->since == 0 || made == s->now) { live--; memset((void *)node, 0xDB, 16); free((void *)node); return; }
    if (ndead == cdead) dead = realloc(dead, (size_t)(cdead = cdead ? 2 * cdead : 64) * sizeof *dead);
    dead[ndead++] = (Dead){(void *)node, made, s->now};
}
static bool ready(Space *s, i64 n) { (void)s; return n > 0; }

enum { VERS = 40, MAXROWS = 200000 };
typedef struct Row { i64 id; u64 h; } Row;
typedef struct Old { bool held; u64 no; ById ids; ByVal val; i64 n; Row *rows; } Old;
static Old old[VERS];

static int by_id(const void *a, const void *b) { i64 x = ((const Row *)a)->id, y = ((const Row *)b)->id; return (x > y) - (x < y); }
static int by_h(const void *a, const void *b) { const Row *x = a, *y = b; return x->h != y->h ? (x->h > y->h) - (x->h < y->h) : (x->id > y->id) - (x->id < y->id); }

static int same_h(const void *a, const void *b) { u64 x = ((const Row *)a)->h, y = ((const Row *)b)->h; return (x > y) - (x < y); }

// Hashes as good ones are, and some that have many bits in common: the first ones, all but the last ones, or nearly all.
static u64 hash(u64 v) {
    u64 h = v * 0x9E3779B97F4A7C15ull; h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 32;
    switch (v % 16) { case 0: return h << 40; case 1: return h << 60; case 2: return ~0ull - v / 16 % 3; case 3: return h & 0xFFF; default: return h; }
}

// Everything that can be asked, against rows that are sorted by id.
static void compare(const ById *ids, ByVal val, const Row *rows, i64 n, const char *what, bool tight) {
    i64 k, nodes; const char *bad = byid_check(ids, &k, &nodes);
    if (bad) DIE("%s: rows by id: %s", what, bad);
    if (k != n) DIE("%s: %lld rows and not %lld", what, (long long)k, (long long)n);
    bad = byval_check(val, &k, &nodes);
    if (bad || k != n) DIE("%s: ids by value: %s, %lld of %lld", what, bad ? bad : "", (long long)k, (long long)n);
    for (int t = 0; n && t < 200; t++) { // ids that are not there, near and far
        i64 id = (i64)((u64)rows[rnd() % (u64)n].id ^ 1ull << rnd() % 64), lo = 0, hi = n; while (lo < hi) { i64 m = (lo + hi) / 2; if (rows[m].id < id) lo = m + 1; else hi = m; }
        if (!byid_get(ids, id) != !(lo < n && rows[lo].id == id)) DIE("%s: get gives a row for an id that has none", what);
        bool near = (lo < n && rows[lo].id >> 6 == id >> 6) || (lo > 0 && rows[lo - 1].id >> 6 == id >> 6); if (byid_place(ids, id) != near) DIE("%s: whether an id has a place", what);
    }
    if (tight) { // no more nodes than in a new tree, but for lists whose nodes are not full
        Space s = {0, 1, 0, take, drop, ready}; ByVal new = 0; i64 other, least, room = 0, was_live = live, was_taken = taken;
        for (i64 i = 0; i < n; i++) { int r = byval_add(&s, &new, rows[i].h, rows[i].id, &other); if (r == WITH_OTHERS) { i64 m = byval_find(new, rows[i].h).n; room += m == 2 ? 3 : m % 8 == 0; } }
        byval_check(new, &k, &least); byval_free(&s, new, 0); if (live != was_live) DIE("a tree is not freed"); taken = was_taken;
        if (nodes > least + room) DIE("%s: %lld nodes for the ids by value, and a new tree has %lld", what, (long long)nodes, (long long)least);
    }
    const void **all = malloc(8 * (u64)n + 8); all[n] = "end"; byid_all(ids, all);
    if (strcmp(all[n], "end")) DIE("%s: too many rows at once", what);
    ByIdScan c; byid_scan(&c, ids, INT64_MIN);
    for (i64 i = 0; i < n; i++) { const Row *r = byid_next(&c); if (!r || r->id != rows[i].id || r->h != rows[i].h) DIE("%s: row %lld of the scan", what, (long long)i); if (all[i] != r) DIE("%s: row %lld of all at once", what, (long long)i); if (byid_get(ids, r->id) != r) DIE("%s: get", what); }
    if (byid_next(&c)) DIE("%s: the scan does not end", what);
    for (int t = 0; t < 5; t++) { // from an id in the middle, which may be missing
        i64 from = n && rnd() % 4 ? rows[rnd() % (u64)n].id + (i64)(rnd() % 3) - 1 : (i64)rnd(), i = 0;
        while (i < n && rows[i].id < from) i++;
        byid_scan(&c, ids, from);
        for (int q = 0; q < 3; q++, i++) { const Row *r = byid_next(&c); if ((r ? r->id : 0) != (i < n ? rows[i].id : 0) || !r != (i >= n)) DIE("%s: scan from %lld", what, (long long)from); }
    }
    Row *b = malloc((size_t)(n + 1) * sizeof *b); memcpy(b, rows, (size_t)n * sizeof *b); qsort(b, (size_t)n, sizeof *b, by_h);
    bool single = true;
    for (i64 i = 0, j; i < n; i = j) { // each value
        for (j = i; j < n && b[j].h == b[i].h; j++) {}
        Found f = byval_find(val, b[i].h); single = single && j == i + 1;
        if (f.n != j - i) DIE("%s: count of a value: %lld and not %lld", what, (long long)f.n, (long long)(j - i));
        if (f.first != b[i].id) DIE("%s: the first id of a value", what);
        if (!f.list != (f.n == 1)) DIE("%s: a list", what);
        for (int t = 0; t < 64; t += 7) if (!bsearch(&(Row){0, b[i].h ^ 1ull << t}, b, (size_t)n, sizeof *b, same_h) && byval_find(val, b[i].h ^ 1ull << t).n) DIE("%s: a value that is not there", what);
        if (!f.list) continue;
        ListScan v; list_scan(&v, f.list); const void *run[LIST_RUN]; i64 at = i;
        for (u32 m; (m = list_rows(&v, ids, run)); at += m) for (u32 q = 0; q < m; q++) if (at + q >= j || ((const Row *)run[q])->id != b[at + q].id || ((const Row *)run[q])->h != b[i].h) DIE("%s: rows of a value", what);
        if (at != j) DIE("%s: rows of a value: %lld and not %lld", what, (long long)(at - i), (long long)(j - i));
        if (list_rows(&v, ids, run)) DIE("%s: rows after the end", what);
    }
    if (byval_single(val) != single) DIE("%s: whether every value stands alone", what);
    free(b); free(all);
}

int main(int argc, char **argv) {
    seed = strtoull(argv[1], 0, 10) * 0x9E3779B97F4A7C15ull + 1; i64 steps = atoll(argv[2]), range = atoll(argv[3]), values = atoll(argv[argc > 4 ? 4 : 3]), phase = argc > 5 ? atoll(argv[5]) : 0;
    for (int way = 0; way < 3; way++) { // every node is changed in place; versions; first the one, then the other, as when a file is read before the workers begin
        int mode = way == 1; Space s = {mode, 1, 0, take, drop, ready};
        ById ids = {0}; ByVal val = 0; Row **have = calloc(MAXROWS, sizeof *have); i64 n = 0; u64 grow = 60; i64 checks = 0, heights = 0;
        i64 next = 1;
        for (i64 i = 0; i < steps; i++) {
            if (way == 2 && i == steps / 4) mode = 1, s.since = s.now = 2;
            if (i % 4096 == 0) grow = rnd() % 3 ? 75 - 50 * (rnd() % 2) : 5; // the table grows, shrinks, or nearly vanishes
            if (phase) grow = i / phase % 2 ? 5 : 95;
            bool add = n == 0 || (rnd() % 100 < grow && n < MAXROWS);
            if (add) {
                i64 id = range < 0 ? next++ : !range ? (rnd() % 3 ? next++ : rnd() % 2 ? (i64)rnd() : (i64)rnd() >> (rnd() % 60)) : (i64)(rnd() % (u64)range) - range / 4;
                if (byid_get(&ids, id)) continue;
                Row *r = malloc(sizeof *r); r->id = id; r->h = hash(rnd() % (u64)values);
                bool room = byid_place(&ids, id);
                if (!mode && rnd() % 2) { byid_room(&s, &ids, id); if (!byid_place(&ids, id)) DIE("no place after byid_room"); i64 t = taken; byid_set(&s, &ids, id, r); if (t != taken) DIE("byid_set took a node after byid_room"); }
                else { byid_set(&s, &ids, id, r); if (room && !byid_place(&ids, id)) DIE("the place is gone"); }
                i64 others = byval_find(val, r->h).n, other = id, t = taken;
                if (byval_add(&s, &val, r->h, id, &other) != (others ? WITH_OTHERS : ALONE)) DIE("there are %lld others with this value", (long long)others);
                if (others && other == id) DIE("nothing was said of the others");
                if (others) for (i64 q = n - 1; ; q--) { if (q < 0) DIE("the other row is not there"); if (have[q]->id == other) { if (have[q]->h != r->h) DIE("the other row has another value"); break; } }
                if (taken - t > most) most = taken - t;
                if (rnd() % 16 == 0 && byval_add(&s, &val, r->h, id, &other) != WAS_THERE) DIE("a pair was added twice");
                if (*(const u64 *)ids.top != s.now && mode) DIE("a node that was made now has an old time");
                if (*(const u64 *)val != s.now && mode) DIE("a node that was made now has an old time");
                have[n++] = r;
            } else {
                i64 k = (i64)(rnd() % (u64)n); if (range < 0 && rnd() % 8) for (int t = 0; t < 64; t++) { i64 q = (i64)(rnd() % (u64)n); if (have[q]->id < have[k]->id) k = q; } Row *r = have[k];
                if (!mode) { i64 t = taken; byid_set(&s, &ids, r->id, 0); if (!byval_cut(&s, &val, r->h, r->id)) DIE("a pair is missing"); if (t != taken) DIE("taking out needs memory"); }
                else { byid_set(&s, &ids, r->id, 0); if (!byval_cut(&s, &val, r->h, r->id)) DIE("a pair is missing"); }
                if (byid_get(&ids, r->id)) DIE("a row is still there");
                byid_trim(&s, &ids, r->id);
                if (mode && val && *(const u64 *)val != s.now) DIE("a node that was made now has an old time");
                if (byval_cut(&s, &val, r->h, r->id)) DIE("a pair was taken out twice");
                have[k] = have[--n]; // (the row itself stays: old versions show it)
            }
            if (ids.shift > heights) heights = ids.shift;
            if (rnd() % (mode ? 64 : 512)) continue;
            Row *rows = malloc((size_t)(n + 1) * sizeof *rows); for (i64 k = 0; k < n; k++) rows[k] = *have[k];
            qsort(rows, (size_t)n, sizeof *rows, by_id);
            if (rnd() % 8 == 0 || n < 200) compare(&ids, val, rows, n, "the newest version", way == 1), checks++;
            if (!mode) { free(rows); continue; }
            Old *o = &old[rnd() % VERS]; // this version is kept in the place of another one, which must still be what it was
            if (o->held) compare(&o->ids, o->val, o->rows, o->n, "an old version", way == 1), free(o->rows), checks++;
            *o = (Old){true, s.now, ids, val, n, rows};
            s.now++, s.since = s.now;
            i64 left = 0;
            for (i64 k = 0; k < ndead; k++) {
                bool seen = false; for (int q = 0; q < VERS && !seen; q++) seen = old[q].held && dead[k].made <= old[q].no && old[q].no < dead[k].until;
                if (seen) dead[left++] = dead[k]; else { memset(dead[k].p, 0xDD, 16); free(dead[k].p); live--; }
            }
            ndead = left;
        }
        for (int q = 0; q < VERS; q++) if (old[q].held) compare(&old[q].ids, old[q].val, old[q].rows, old[q].n, "an old version at the end", way == 1), old[q].held = false, free(old[q].rows);
        for (i64 k = 0; k < ndead; k++) free(dead[k].p), live--;
        ndead = 0;
        s.since = 0; byid_free(&s, &ids, 0, 0, 0); byval_free(&s, val, 0); ids = (ById){0}, val = 0;
        if (live) DIE("%lld nodes are left over", (long long)live);
        printf("%s: %lld steps, %lld comparisons, %lld levels at most, %lld nodes for one change at most, %lld nodes made\n", (const char *[]){"in place", "versions", "in place, then versions"}[way], (long long)steps, (long long)checks, (long long)heights / 6 + 1, (long long)most, (long long)taken); if (most > TREE_NODES) DIE("TREE_NODES is too small"); taken = most = 0;
    }
    printf("TREES OK\n");
    return 0;
}
