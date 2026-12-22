// Random changes of the two trees (native/rt/trees.c) against plain arrays, with old versions that must stay as they were.
//   trees SEED STEPS IDS VALUES      IDS: ids are taken from so many; 0: also negative and very far apart; -1: as programs do it, each id
//                                    is the last one + 1, and mostly the oldest rows go
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../../native/rt/trees.h"

#define DIE(...) (printf(__VA_ARGS__), printf("\n"), exit(1))
static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }

// Blocks are made and dropped as a commit does it: what was made in this version is freed at once, the rest when no version
// needs it any more. The two addresses of a block differ, and the one to read is made unreadable to writers by `const` only.
static i64 live, taken, quiet;
typedef struct Dead { void *p; u64 made, until; } Dead;
static Dead *dead; static i64 ndead, cdead;
static void *take(Space *s, u64 size) { (void)s; live++, taken++; char *p = malloc(size); memset(p, 0xA5, size); return p; }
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

// Everything that can be asked, against rows that are sorted by id.
static void compare(const ById *ids, ByVal val, const Row *rows, i64 n, const char *what, bool trimmed) {
    i64 k, nodes; const char *bad = byid_check(ids, &k, &nodes);
    if (bad && trimmed) DIE("%s: rows by id: %s", what, bad);
    if (k != n && !bad) DIE("%s: %lld rows and not %lld", what, (long long)k, (long long)n);
    bad = byval_check(val, &k, &nodes);
    if (bad || k != n || byval_all(val) != n) DIE("%s: ids by value: %s, %lld of %lld", what, bad ? bad : "", (long long)k, (long long)n);
    const void **all = malloc(8 * (u64)n + 8); all[n] = "end"; byid_all(ids, all);
    if (strcmp(all[n], "end")) DIE("%s: too many rows at once", what);
    ByIdScan c; byid_scan(&c, ids, INT64_MIN);
    for (i64 i = 0; i < n; i++) { const Row *r = byid_next(&c); if (!r || r->id != rows[i].id || r->h != rows[i].h) DIE("%s: row %lld of the scan", what, (long long)i); if (all[i] != r) DIE("%s: row %lld of all at once", what, (long long)i); if (byid_leaf(ids, r->id)[(u64)r->id % BYID_FAN] != r) DIE("%s: leaf", what); if (byid_get(ids, r->id) != r) DIE("%s: get", what); }
    if (byid_next(&c)) DIE("%s: the scan does not end", what);
    for (int t = 0; t < 5; t++) { // from an id in the middle, which may be missing
        i64 from = n && rnd() % 4 ? rows[rnd() % (u64)n].id + (i64)(rnd() % 3) - 1 : (i64)rnd(), i = 0;
        while (i < n && rows[i].id < from) i++;
        byid_scan(&c, ids, from);
        for (int q = 0; q < 3; q++, i++) { const Row *r = byid_next(&c); if ((r ? r->id : 0) != (i < n ? rows[i].id : 0) || !r != (i >= n)) DIE("%s: scan from %lld", what, (long long)from); }
    }
    Row *b = malloc((size_t)(n + 1) * sizeof *b); memcpy(b, rows, (size_t)n * sizeof *b); qsort(b, (size_t)n, sizeof *b, by_h);
    ByValScan v; Pair p; byval_scan(&v, val, (Pair){0, INT64_MIN});
    for (i64 i = 0; i < n; i++) if (!byval_next(&v, &p) || p.h != b[i].h || p.id != b[i].id) DIE("%s: pair %lld", what, (long long)i);
    if (byval_next(&v, &p)) DIE("%s: the scan of pairs does not end", what);
    for (i64 i = 0, j; i < n; i = j) { // each value
        for (j = i; j < n && b[j].h == b[i].h; j++) {}
        i64 first = 1 + b[i].id, count = byval_count(val, b[i].h, &first);
        if (count != j - i) DIE("%s: count of a value: %lld and not %lld", what, (long long)count, (long long)(j - i));
        if (first != b[i].id) DIE("%s: the first id of a value", what);
        byval_scan(&v, val, (Pair){b[i].h, INT64_MIN}); if (!byval_next(&v, &p) || p.id != b[i].id || p.h != b[i].h) DIE("%s: first of a value", what);
        byval_scan(&v, val, (Pair){b[i].h, INT64_MIN}); const Pair *run; i64 at = i;
        for (u32 m; (m = byval_run(&v, b[i].h, &run)); at += m) for (u32 q = 0; q < m; q++) if (at + q >= j || run[q].id != b[at + q].id || run[q].h != b[i].h) DIE("%s: a run", what);
        if (at != j) DIE("%s: runs of a value: %lld pairs and not %lld", what, (long long)(at - i), (long long)(j - i));
        if (byval_run(&v, b[i].h, &run)) DIE("%s: a run after the end", what);
        if (b[i].h + 1 != (j < n ? b[j].h : 0) && byval_count(val, b[i].h + 1, 0)) DIE("%s: a value that is not there", what);
    }
    free(b); free(all);
}

int main(int argc, char **argv) {
    seed = strtoull(argv[1], 0, 10) * 0x9E3779B97F4A7C15ull + 1; i64 steps = atoll(argv[2]), range = atoll(argv[3]), values = atoll(argv[argc > 4 ? 4 : 3]);
    for (int mode = 0; mode < 2; mode++) { // 0: every node is changed in place; 1: versions
        Space s = {mode, 1, 0, take, drop, ready};
        ById ids = {0}; ByVal val = 0; Row **have = calloc(MAXROWS, sizeof *have); i64 n = 0; u64 grow = 60; i64 checks = 0, heights = 0;
        i64 next = 1;
        for (i64 i = 0; i < steps; i++) {
            if (i % 4096 == 0) grow = rnd() % 3 ? 75 - 50 * (rnd() % 2) : 5; // the table grows, shrinks, or nearly vanishes
            bool add = n == 0 || (rnd() % 100 < grow && n < MAXROWS);
            if (add) {
                i64 id = range < 0 ? next++ : !range ? (rnd() % 3 ? next++ : rnd() % 2 ? (i64)rnd() : (i64)rnd() >> (rnd() % 60)) : (i64)(rnd() % (u64)range) - range / 4;
                if (byid_get(&ids, id)) continue;
                Row *r = malloc(sizeof *r); r->id = id; r->h = rnd() % (u64)values; if (rnd() % 8 == 0) r->h = r->h * 0x9E3779B97F4A7C15ull; if (rnd() % 64 == 0) r->h = rnd() % 2 ? ~0ull : ~0ull - 1;
                bool room = byid_place(&ids, id);
                if (!mode && rnd() % 2) { byid_room(&s, &ids, id); if (!byid_place(&ids, id)) DIE("no place after byid_room"); i64 t = taken; byid_set(&s, &ids, id, r); if (t != taken) DIE("byid_set took a node after byid_room"); }
                else { byid_set(&s, &ids, id, r); if (room && !byid_place(&ids, id)) DIE("the place is gone"); }
                i64 others = byval_count(val, r->h, 0); bool mates = false;
                if (!byval_add(&s, &val, (Pair){r->h, id}, &mates)) DIE("a new pair was there");
                if (others && !mates) DIE("nothing was said of the %lld other pairs", (long long)others);
                if (!mates) quiet++;
                if (rnd() % 16 == 0 && byval_add(&s, &val, (Pair){r->h, id}, &mates)) DIE("a pair was added twice");
                if (*(const u64 *)ids.top != s.now && mode) DIE("a node that was made now has an old time");
                have[n++] = r;
            } else {
                i64 k = (i64)(rnd() % (u64)n); if (range < 0 && rnd() % 8) for (int t = 0; t < 64; t++) { i64 q = (i64)(rnd() % (u64)n); if (have[q]->id < have[k]->id) k = q; } Row *r = have[k];
                if (!mode) { i64 t = taken; byid_set(&s, &ids, r->id, 0); if (!byval_cut(&s, &val, (Pair){r->h, r->id})) DIE("a pair is missing"); if (t != taken) DIE("taking out needs memory"); }
                else { byid_set(&s, &ids, r->id, 0); if (!byval_cut(&s, &val, (Pair){r->h, r->id})) DIE("a pair is missing"); }
                if (byid_get(&ids, r->id)) DIE("a row is still there");
                byid_trim(&s, &ids, r->id);
                if (byval_cut(&s, &val, (Pair){r->h, r->id})) DIE("a pair was taken out twice");
                have[k] = have[--n]; // (the row itself stays: old versions show it)
            }
            if (ids.shift > heights) heights = ids.shift;
            if (rnd() % (mode ? 64 : 512)) continue;
            Row *rows = malloc((size_t)(n + 1) * sizeof *rows); for (i64 k = 0; k < n; k++) rows[k] = *have[k];
            qsort(rows, (size_t)n, sizeof *rows, by_id);
            if (rnd() % 8 == 0 || n < 200) compare(&ids, val, rows, n, "the newest version", true), checks++;
            if (!mode) { free(rows); continue; }
            Old *o = &old[rnd() % VERS]; // this version is kept in the place of another one, which must still be what it was
            if (o->held) compare(&o->ids, o->val, o->rows, o->n, "an old version", true), free(o->rows), checks++;
            *o = (Old){true, s.now, ids, val, n, rows};
            s.now++, s.since = s.now;
            i64 left = 0;
            for (i64 k = 0; k < ndead; k++) {
                bool seen = false; for (int q = 0; q < VERS && !seen; q++) seen = old[q].held && dead[k].made <= old[q].no && old[q].no < dead[k].until;
                if (seen) dead[left++] = dead[k]; else { memset(dead[k].p, 0xDD, 16); free(dead[k].p); live--; }
            }
            ndead = left;
        }
        for (int q = 0; q < VERS; q++) if (old[q].held) compare(&old[q].ids, old[q].val, old[q].rows, old[q].n, "an old version at the end", true), old[q].held = false, free(old[q].rows);
        for (i64 k = 0; k < ndead; k++) free(dead[k].p), live--;
        ndead = 0;
        s.since = 0; byid_free(&s, &ids, 0, 0); byval_free(&s, &val);
        if (live) DIE("%lld nodes are left over", (long long)live);
        printf("%s: %lld steps, %lld comparisons, %lld levels at most, %lld times surely alone, %lld nodes made\n", mode ? "versions" : "in place", (long long)steps, (long long)checks, (long long)heights / 6 + 1, (long long)quiet, (long long)taken); taken = quiet = 0;
    }
    printf("TREES OK\n");
}
