// The shared memory (native/rt/shared.c, or the file named by SHARED): random commits against a model of all blocks.
//   shared steps SEED COMMITS MB     each commit dies at every store that others would see; after the repair all must be as it was before
//   shared runs SEED COMMITS MB      large blocks come and go: there is no memory only if no free run is long enough
//   shared kills SEED KILLS MB       a process that commits is ended with kill -9 at a random moment, then another one goes on
#define SHARED_TEST
#ifndef SHARED
#define SHARED "../../../native/rt/shared.c"
#endif
#include SHARED
#include <setjmp.h>
#include <stdatomic.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define DIE(...) (printf(__VA_ARGS__), printf("\n"), exit(1))
#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif
static u64 seed;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }
static i64 left = -1; static jmp_buf death;
void shared_step(void) { if (left >= 0 && left-- == 0) longjmp(death, 1); }

typedef struct Block { const u8 *p; u64 size, mark; } Block;
enum { MOST = 20000 };
static Block have[MOST], was[MOST]; static i64 n, nwas;

static u64 some_size(void) { u64 k = rnd() % 100; return k < 60 ? 1 + rnd() % 200 : k < 90 ? 1 + rnd() % 1100 : k < 97 ? 1 + rnd() % 9000 : 1 + rnd() % 300000; }
static void fill(void *w, u64 size, u64 mark) { u8 *p = w; for (u64 i = 0; i < size; i += i < 64 ? 1 : 61) p[i] = (u8)(mark + i); p[size - 1] = (u8)mark; }
static bool filled(const u8 *p, u64 size, u64 mark) { for (u64 i = 0; i < size - 1; i += i < 64 ? 1 : 61) if (p[i] != (u8)(mark + i)) return false; return p[size - 1] == (u8)mark; }

static int by_place(const void *a, const void *b) { const u8 *x = ((const Block *)a)->p, *y = ((const Block *)b)->p; return (x > y) - (x < y); }
static Block sorted[MOST]; static i64 seen;
static void see(void *arg, const void *p, u64 size) {
    (void)arg; if (seen >= n || sorted[seen].p != p) DIE("a block is there that nobody has, or one is missing");
    if (sorted[seen].size > size || shared_size(p) != size) DIE("a block is too small"); seen++;
}
static void compare(const char *when) {
    memcpy(sorted, have, (size_t)n * sizeof *have); qsort(sorted, (size_t)n, sizeof *sorted, by_place); seen = 0;
    const char *bad = shared_check(see, 0); if (bad) DIE("%s: %s", when, bad); if (seen != n) DIE("%s: %lld blocks and not %lld", when, (long long)seen, (long long)n);
    for (i64 i = 0; i < n; i++) if (!filled(have[i].p, have[i].size, have[i].mark)) DIE("%s: a block has been overwritten", when);
}

// `No memory` must be true: there is no room for notes, or no free run is long enough.
enum { WORDS = 100 };
static void need(u64 size) {
    if (!calm()) return;
    u64 pages_ = size > SMALL ? (size + SPAGE - 1) / SPAGE : 1, most = 0;
    for (u64 pg = 1; pg < npages; pg += PAGES(pages[pg].what)) if (KIND(pages[pg].what) == FREE && PAGES(pages[pg].what) > most) most = PAGES(pages[pg].what);
    if (most >= pages_) DIE("no memory for %llu bytes, but %llu pages are free in one piece", (unsigned long long)size, (unsigned long long)most);
}
static void *get(u64 size) { u64 had = head->notes; void *w = shared_take(size); if (!w) need(size); if (head->notes - had > CALM) DIE("%llu notes for one block", (unsigned long long)(head->notes - had)); return w; }
static bool put_back(const void *p) { u64 had = head->notes; bool good = shared_give(p); if (!good && calm()) DIE("a block is not taken back"); if (head->notes - had > CALM) DIE("%llu notes for one block", (unsigned long long)(head->notes - had)); return good; }

static bool some_words(void) {
    u64 *words = shared_area();
    for (i64 k = (i64)(rnd() % 4); k > 0; k--) { u64 i = rnd() % WORDS; if (!shared_note(&words[i])) return false; shared_step(); words[i] = rnd(); }
    return true;
}

// The same commit every time that it is called with the same seed.
static bool commit(u64 version, u64 how, i64 most) {
    seed = how; shared_begin(version); if (!some_words()) return false;
    i64 gives = (i64)(rnd() % (u64)most), takes = (i64)(rnd() % (u64)(version / 32 % 2 ? 8 * most : most)); if (rnd() % 16 == 0) gives = n; else if (version / 32 % 2) gives /= 4; // at times it only grows, until there is no memory
    for (; gives > 0 && n > 0; gives--) { if (rnd() % 8 == 0 && !some_words()) return false; i64 k = (i64)(rnd() % (u64)n); fill(to_write(have[k].p), have[k].size, 1); if (!put_back(have[k].p)) return false; have[k] = have[--n]; }
    for (; takes > 0 && n < MOST; takes--) {
        u64 size = some_size(); void *w = get(size); if (!w) return false;
        have[n] = (Block){to_read(w), size, rnd()}; fill(w, size, have[n].mark); n++;
    }
    return true;
}

static u8 *before, *after; static u64 admin;
static void picture(u8 *to) { // all of the administration but what is allowed to differ
    memcpy(to, head, sizeof(Head)); Head *h = (Head *)to; h->attempt = h->version = h->notes = h->used.noted = 0, h->top = h->gone = h->marks = 0;
    for (int i = 0; i < CLASSES; i++) h->room[i].noted = 0;
    for (int i = 0; i < BINS; i++) h->runs[i].noted = 0;
    memcpy(to + sizeof(Head), pages, npages * sizeof(Page)); memcpy(to + sizeof(Head) + npages * sizeof(Page), shared_area(), 8 * WORDS);
    Page *p = (Page *)(to + sizeof(Head));
    for (u64 i = 0; i < npages; i++) { p[i].noted = p[i].gone = 0; if (KIND(p[i].what) != BLOCKS) memset(p[i].bits, 0, sizeof p[i].bits); if (KIND(p[i].what) != BLOCKS && KIND(p[i].what) != FREE) p[i].links = 0; }
    for (u64 i = 1; i < npages; i++) for (u64 len = PAGES(p[i].what), k = 1; k < len; k++) { Page *q = &p[i + k]; q->links = 0; if (k + 1 < len || KIND(p[i].what) == LARGE) q->what = 0; if (k + 1 == len) i += k; } // inside of a run anything may stand
}

static void steps(u64 start, i64 commits) {
    admin = sizeof(Head) + npages * sizeof(Page) + 8 * WORDS; before = malloc(admin), after = malloc(admin); volatile i64 deaths = 0, full = 0, notes_full = 0;
    volatile u64 version = 1; u64 room = most_notes;
    for (volatile i64 c = 0; c < commits; c++) {
        volatile u64 how = (start + (u64)c) * 0x9E3779B97F4A7C15ull | 1; volatile i64 most = c % 8 ? 6 : c % 64 ? 60 : 2000;
        memcpy(was, have, (size_t)n * sizeof *have); nwas = n; picture(before);
        most_notes = c % 5 == 4 ? CALM + 100 : room; // at times there is little room for notes
        volatile i64 all = 0; left = 1ll << 40; volatile bool good = commit(version + 1, how, most); all = (1ll << 40) - left; left = -1; // how many stores it has
        if (head->notes > most_notes) DIE("more notes than there is room for");
        if (!good) full++, notes_full += !calm();
        for (volatile i64 k = -1; k < all; k += all > 2000 ? 1 + (i64)(rnd() % 9973) : most > 100 ? 1 + (i64)(rnd() % 997) : most > 10 ? 1 + (i64)(rnd() % 7) : 1) {
            if (k >= 0) { left = k; if (!setjmp(death)) { commit(version + 1, how, most); left = -1; } else deaths++; }
            left = -1;
            if (k >= 0 && rnd() % 4 == 0) { left = (i64)(rnd() % 50); if (!setjmp(death)) shared_repair(version); left = -1; } // who repairs dies too
            shared_repair(version); picture(after);
            if (memcmp(before, after, admin)) DIE("commit %lld, death at store %lld of %lld: it is not as it was", (long long)c, (long long)k, (long long)all);
            memcpy(have, was, (size_t)nwas * sizeof *have); n = nwas;
            for (i64 i = 0; i < n; i++) fill(to_write(have[i].p), have[i].size, have[i].mark); // (the commit has overwritten what it gave)
        }
        if (good) { commit(version + 1, how, most); version++; if (rnd() % 2) shared_done(); else shared_repair(version); } // published: it counts, also after a death
        compare("after a commit");
        if (rnd() % 3 == 0) { // free pages go back, and that dies too
            left = rnd() % 2 ? (i64)(rnd() % 300) : -1; if (!setjmp(death)) shared_shrink(rnd() % 2 ? 0 : rnd() % (npages * SPAGE)); else deaths++; left = -1;
            shared_repair(version); compare("after giving pages back");
        }
    }
    most_notes = room; shared_begin(version + 1); while (n) if (!shared_give(have[--n].p)) { n++; shared_done(); shared_begin(version + 1); } shared_done();
    compare("at the end"); if (shared_used()) DIE("something is left over");
    printf("steps: %lld commits, %lld deaths, %lld times no memory, %lld times no room for notes\n", (long long)commits, (long long)deaths, (long long)(full - notes_full), (long long)notes_full);
}

static void shrunk(void) { // what is free in pieces of 64 KB is not held any more
    u64 pages_ = 1, free = shared_free(), keep = rnd() % (npages * SPAGE); shared_shrink(keep); if (shared_free() < (free < keep ? free : keep)) DIE("more has gone back than may go"); shared_shrink(0);
    for (u64 pg = 1; pg < head->top; pg += PAGES(pages[pg].what)) { u64 k = PAGES(pages[pg].what); if (KIND(pages[pg].what) != FREE || k < 4) pages_ += pg + k < head->top ? k : head->top - pg; }
    if (shared_held() > pages_ * SPAGE || shared_free() > 3 * npages * SPAGE / 4) DIE("%llu KB held after giving back, and not %llu", (unsigned long long)shared_held() >> 10, (unsigned long long)pages_ * SPAGE >> 10);
}

static void bound(void) { // ten pages may come and no more, and those that were there before count only once
    void *q[16]; shared_begin(2); shared_most(10 * SPAGE + 5);
    for (int again = 0; again < 3; again++) {
        i64 k = 0; while (k < 16 && (q[k] = shared_take(SPAGE))) k++; // (get would say that there is more)
        if (k != 10 || shared_held() != 11 * SPAGE) DIE("the bound: %lld pages, %llu bytes held", (long long)k, (unsigned long long)shared_held());
        while (k--) put_back(to_read(q[k]));
        if (again) shared_most(0);
    }
    shared_most(~(u64)0); if (!(q[0] = get(30 * SPAGE)) || shared_held() != 31 * SPAGE) DIE("no bound: %llu bytes held", (unsigned long long)shared_held());
    put_back(to_read(q[0])); shared_done(); compare("the bound");
    shrunk(); if (shared_held() != SPAGE) DIE("all is free, and %llu bytes are held", (unsigned long long)shared_held());
    shared_begin(2); shared_most(6 * SPAGE); i64 k = 0; while (k < 16 && (q[k] = shared_take(4 * SPAGE - k * SPAGE))) k++; // pages that come back count like new ones
    if (k != 1 || shared_held() != 5 * SPAGE || shared_take(3 * SPAGE) || !(q[1] = shared_take(2 * SPAGE)) || shared_held() != 7 * SPAGE) DIE("the bound after giving back: %lld blocks, %llu bytes held", (long long)k, (unsigned long long)shared_held());
    shared_most(~(u64)0); put_back(to_read(q[0])), put_back(to_read(q[1])); shared_done(); shrunk(); compare("the bound after giving back");
}

static void runs(i64 commits) {
    bound();
    i64 none = 0, m = 0; static void *p[1 << 16]; // a long run behind many short ones, and nothing else is free
    shared_begin(2); p[m++] = get(7 * SPAGE); for (i64 i = 0; i < 80; i++) p[m++] = get((i % 2 ? 4 : 1) * SPAGE); while ((p[m] = get(SPAGE))) m++;
    put_back(to_read(p[0])); for (i64 i = 2; i <= 80; i += 2) put_back(to_read(p[i])), p[i] = 0;
    if (!(p[0] = get(7 * SPAGE))) DIE("no memory"); for (i64 i = 0; i < m; i++) if (p[i]) put_back(to_read(p[i])); shared_done(); compare("runs");
    for (i64 c = 0; c < commits; c++) {
        shared_begin((u64)c + 2); i64 kind = c / 1000 % 4; // of all kinds; only of 4 pages; half of them go; then some that are a little longer
        u64 full = npages * SPAGE * (kind == 0 ? 60 + (u64)c / 4000 % 40 : kind == 2 ? 50 : 98) / 100;
        for (i64 k = (i64)(rnd() % 8); k > 0; k--) {
            if (n && (shared_used() > full || kind == 2 || rnd() % 4 < (kind == 0 ? 2 : kind == 3))) { i64 i = (i64)(rnd() % (u64)n); if (!put_back(have[i].p)) DIE("no room for notes"); have[i] = have[--n]; continue; }
            u64 size = kind == 0 ? 1 + rnd() % (rnd() % 4 ? 40000 : 300000) : kind == 1 ? 4 * SPAGE : 4 * SPAGE + 1 + rnd() % (3 * SPAGE); void *w = get(size); if (!w) { none++; continue; } if (n == MOST) DIE("MOST is too small"); have[n] = (Block){to_read(w), size, rnd()}; fill(w, size, have[n].mark); n++;
        }
        shared_done(); if (c % 1000 == 0) compare("large blocks");
        if (c % 97 == 0) { shrunk(); if (c % 7 == 0) compare("large blocks after giving back"); }
    }
    printf("runs: %lld commits, %lld times no memory\n", (long long)commits, (long long)none);
}

// A version is a block with the places and marks of all others; it is published by one store. What it replaces is given back by the
// commit after it: if that one dies, this version is still the newest, and the blocks that it needs must be as they were.
enum { SLOTS = 400 };
typedef struct Version { u64 no, nold; const u8 *old[SLOTS + 1]; const u8 *p[SLOTS]; u64 size[SLOTS], mark[SLOTS]; } Version;
typedef struct Area { const Version *_Atomic cur; } Area;

static _Noreturn void work(u64 how) {
    Area *a = shared_area();
    for (;;) {
        const Version *v = a->cur; u64 no = v ? v->no : 0; seed = (how + no) * 0x9E3779B97F4A7C15ull | 1;
        shared_begin(no + 1);
        Version *w = shared_take(sizeof *w); if (!w) DIE("no memory"); if (v) memcpy(w, v, sizeof *w); else memset(w, 0, sizeof *w); w->no = no + 1, w->nold = 0;
        for (u64 i = 0; v && i < v->nold; i++) { fill(to_write(v->old[i]), shared_size(v->old[i]), 0xDD); if (!shared_give(v->old[i])) DIE("too many notes"); }
        for (u64 t = 1 + rnd() % (rnd() % 16 ? 8 : 300); t > 0; t--) {
            u64 k = rnd() % SLOTS; if (v && w->p[k] == v->p[k] && w->p[k]) w->old[w->nold++] = w->p[k], w->p[k] = 0; else if (w->p[k]) continue;
            if (rnd() % 3 == 0) continue;
            u64 size = some_size(), mark = rnd(); void *q = shared_take(size); if (!q) DIE("no memory");
            fill(q, size, mark), w->p[k] = to_read(q), w->size[k] = size, w->mark[k] = mark;
        }
        if (v) w->old[w->nold++] = (const u8 *)v;
        atomic_store_explicit(&a->cur, to_read(w), memory_order_release);
        shared_done();
    }
}

static void kills(u64 start, i64 many) {
    Area *a = shared_area(); u64 last_no = 0; i64 inside = 0, done = 0;
    for (i64 i = 0; i < many; i++) {
        pid_t p = fork(); if (!p) work(start * 1000 + (u64)i);
        nanosleep(&(struct timespec){0, (long)(rnd() % 3000000)}, 0); kill(p, SIGKILL); int st; waitpid(p, &st, 0);
        if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGKILL) DIE("the process ended by itself, %x", st);
        const Version *v = a->cur; u64 no = v ? v->no : 0; bool in = head->notes; inside += in && head->version > no, done += in && head->version <= no;
        shared_repair(no); if (no < last_no) DIE("an older version is the newest"); last_no = no; n = 0;
        if (v) { have[n++] = (Block){(const u8 *)v, sizeof *v, 0}; for (int k = 0; k < SLOTS; k++) if (v->p[k]) { if (!filled(v->p[k], v->size[k], v->mark[k])) DIE("kill %lld: a block has been overwritten", (long long)i); have[n++] = (Block){v->p[k], v->size[k], v->mark[k]}; }
            for (u64 k = 0; k < v->nold; k++) have[n++] = (Block){v->old[k], 1, 0}; }
        memcpy(sorted, have, (size_t)n * sizeof *have); qsort(sorted, (size_t)n, sizeof *sorted, by_place); seen = 0;
        const char *bad = shared_check(see, 0); if (bad || seen != n) DIE("kill %lld: %s", (long long)i, bad ? bad : "a block is lost");
    }
    printf("kills: %lld, of them %lld in a commit and %lld just after one was published; %llu commits\n", (long long)many, (long long)inside, (long long)done, (unsigned long long)last_no);
}

int main(int argc, char **argv) {
    seed = strtoull(argv[2], 0, 10) * 0x9E3779B97F4A7C15ull | 1; i64 many = atoll(argv[3]);
    if (argc < 5 || !shared_open((u64)atoll(argv[4]) << 20)) DIE("no memory");
    if (argv[1][0] == 's') steps(seed, many); else if (argv[1][0] == 'r') runs(many); else kills(seed, many);
    printf("SHARED OK\n");
    return 0;
}
