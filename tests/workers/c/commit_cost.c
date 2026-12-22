// What a commit costs under the lock, without the journal line and without checking what a run has looked at (macOS counts instructions):
//   cc -std=gnu11 -O2 -Wno-misleading-indentation -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt -o build/commit-cost tests/workers/c/commit_cost.c native/rt/trees.c
#define COST
#define main test_main
#include "versions.c"
#undef main
#include <libproc.h>
#include <sys/resource.h>
static u64 ins(void) { struct rusage_info_v4 r; proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r); return r.ri_instructions; }
static double sec(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec; }
static void one(const char *name, i64 rows, i64 vals, i64 each, bool same, i64 commits) {
    u64 a = ins(); double t = sec();
    for (i64 c = 0; c < commits; c++) {
        Space s; Version *w = commit_begin(&s); if (!w) DIE("no memory");
        for (i64 k = 0; k < each; k++) { i64 id = 1 + (i64)(rnd() % (u64)rows); const Row *p = byid_get(&((const Table *)w->part[0])->rows, id); if (!put_row(&s, w, 0, id, same ? p->h : hash((i64)(rnd() % (u64)vals)), 0)) DIE("no memory"); }
        w->end++; if (!commit_publish(w)) DIE("no memory"); versions_synced(0, ~(u64)0);
    }
    printf("%-46s %7llu instructions, %6.0f ns per commit; %llu MB\n", name, (unsigned long long)((ins() - a) / (u64)commits), 1e9 * (sec() - t) / (double)commits, (unsigned long long)shared_used() >> 20);
}
int main(void) {
    seed = 77; mine = malloc(8); if (!shared_open(4ull << 30) || !versions_open(8, 3)) DIE("no memory");
    for (i64 rows = 0; rows < 100000;) { Space s; Version *w = commit_begin(&s); for (i64 k = 0; k < 1000; k++) { rows++; if (!put_row(&s, w, 0, rows, hash((i64)(rnd() % 20000)), 0)) DIE("no memory"); } if (!commit_publish(w)) DIE("no memory"); versions_synced(0, ~(u64)0); }
    printf("100,000 rows of about 80 bytes, an index with 20,000 values\n");
    one("nothing", 100000, 20000, 0, true, 200000);
    one("one row, value stays", 100000, 20000, 1, true, 200000);
    one("one row, another value", 100000, 20000, 1, false, 200000);
    one("two rows, value stays", 100000, 20000, 2, true, 200000);
    one("20 rows, value stays", 100000, 20000, 20, true, 20000);
    one("1,000 rows, value stays", 100000, 20000, 1000, true, 500);
}
