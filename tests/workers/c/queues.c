// The lists of what is no longer needed (native/rt/versions.c, or the file named by VERSIONS), with GONES blocks in a chunk and a memory
// of a few pages: commits that change or remove rows, holders, a disk that lags, stepping back, commits that find no memory, deaths.
//   queues all DEPTH PAGES                       every order of so many steps
//   queues random SEED STEPS PAGES DEATHS RUNS   long ones; one step in DEATHS dies at one store after the other, and the repair too
// After every step each version that is held, the stored and the newest one are as they were, each block has one place, and the counts of
// the lists are right. After a commit that found no memory nothing waits that nobody needs, and the lists have no chunk too many. In half of
// the long ones there is room for few notes, so that giving back takes several goes; and at times somebody announces a record that is
// something else by now, with any number in it, and sees that himself a little later. At other times the one who holds the oldest version
// leaves in the middle of a commit: if there was no memory, a few good commits later nothing is among the slow ones that nobody needs.
// The same after a death, if it is so without the death; with DEATHS some are tried where many wait for one who has just left.
#define SHARED_TEST
#ifndef VERSIONS
#define VERSIONS "../../../native/rt/versions.c"
#endif
#include "../../../native/rt/shared.c"
#include VERSIONS
#undef shared_step
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif

enum { ROWS = 6, HOLDERS = 4, ODD = HOLDERS, MOST = 4000, MOST_HELD = 64, MEMORY = 16 << 20, PATH = 64 };
typedef unsigned long long big;
u64 LITTLE = 20000; // (of versions.c)
static u64 seed = 1;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull; }
static i64 countdown = -1;
static jmp_buf death;
static i64 odd_from, odd_to; // so many stores until he announces it, and until he sees it; 0: not now
static Version odd;
static void announce_odd(const Version *v) { atomic_store_explicit(&area->holder[ODD].coming, v, memory_order_release); }
static int leaver; static i64 leave_at; // so many stores until this holder leaves; 0: not now
static void leaves(void);
void shared_step(void) {
    if (leave_at && !--leave_at) leaves();
    if (odd_from && !--odd_from) announce_odd(&odd);
    if (odd_to && !--odd_to) announce_odd(0);
    if (countdown >= 0 && countdown-- == 0) longjmp(death, 1);
}
void versions_walk(void) {}

typedef struct Row { u64 made, id; } Row; // the id is in its last word, too
typedef struct Table { u64 made; const Row *row[ROWS]; const void *ballast; } Table;
static struct Model { // what must be true
    u64 ids;
    struct { const Version *at; u64 print; } version[MOST];
    i64 nheld[HOLDERS];
    u64 held[HOLDERS][MOST_HELD];
} model;
static int path[PATH], npath; // the steps so far
static const char *when = "";
static bool no_memory;        // the last step found none
static u64 checks, refusals, deaths, backs;

static u64 idle_slow;         // so many of the slow ones nobody needs

#define DIE(...) (printf(__VA_ARGS__), give_up())
static _Noreturn void give_up(void) {
    printf(" (%ssteps", when);
    for (int i = 0; i < npath; i++) printf(" %d", path[i]);
    printf(")\n"), fflush(stdout), exit(1);
}

static void leaves(void) { version_leave(leaver), model.nheld[leaver] = 0; }

// --- rows and versions ---

static u64 size_of(u64 id) { static const u64 s[] = {8192, 16000, 104, 4096, 4096}; return s[id % 5]; }
static u64 last_word(const Row *r) { return ((const u64 *)r)[size_of(r->id) / 8 - 1]; }
static u64 add_up(u64 h, u64 v) { return (h ^ v) * 0x9E3779B97F4A7C15ull + 1; }
static u64 content(const Version *v) {
    const Table *t = v->part[0]; u64 h = v->end;
    for (int i = 0; t && i < ROWS; i++) if (t->row[i]) h = add_up(add_up(add_up(add_up(h, (u64)t->row[i]), t->row[i]->made), t->row[i]->id), last_word(t->row[i])); else h = add_up(h, 0);
    return h;
}
static u64 print(const Version *v) { return add_up(content(v), v->no); }
static void remember(const Version *v) { if (v->no >= MOST) DIE("too many versions"); model.version[v->no].at = v, model.version[v->no].print = print(v); }

static bool publish(Version *w) {
    w->end++; bool sound = commit_sound(); if (sound) remember(to_read(w));
    bool good = commit_publish(w); if (good != sound) DIE("commit_sound says %d, commit_publish %d", sound, good);
    return good;
}
static bool change(int n, bool remove) { // so many rows
    Space s; Version *w = commit_begin(&s); if (!w) return false;
    Table *t = commit_part(w, 0, sizeof *t); if (!t) return commit_undo(), false;
    for (int k = 0; k < n; k++) {
        int i = (int)((now * 5 + (u64)k) % ROWS); const Row *was = t->row[i]; Row *r = 0;
        if (!remove) { u64 id = model.ids++; if (!(r = commit_take(size_of(id)))) return commit_undo(), false; r->id = ((u64 *)r)[size_of(id) / 8 - 1] = id; }
        t->row[i] = r ? to_read(r) : 0; if (was && !commit_drop(was, was->made)) return commit_undo(), false;
    }
    return publish(w);
}
static void newer(Space *s, i64 i, const void *part, u64 since, void *arg) {
    (void)s, (void)i, (void)arg; const Table *t = part;
    for (int k = 0; k < ROWS; k++) if (t->row[k] && t->row[k]->made >= since) commit_drop(t->row[k], t->row[k]->made);
}
static bool step_back(void) {
    u64 was = content(area->stored), no = area->cur->no; backs++;
    if (!commit_back(1, newer, 0)) { if (area->cur->no != no) DIE("it says that it has not stepped back, but it has"); return false; }
    if (content(area->cur) != was || area->stored != area->cur) DIE("it has stepped back to something else");
    return remember(area->cur), true;
}

// --- the steps ---

enum { STEPS = 12 };
static void hold(int h, bool newest) { if (model.nheld[h]) version_leave(h), model.nheld[h] = 0; else model.held[h][0] = version_hold(h, newest)->no, model.nheld[h] = 1; }
static bool step(int o) { // false: it does not go now
    bool good = true, behind = area->stored != area->cur; no_memory = false;
    switch (o) {
    case 0: good = change(1, false); break;
    case 1: good = change(4, false); break;
    case 2: good = change(6, false); break;
    case 3: good = change(2, true); break;
    case 4: hold(1, true); break;
    case 5: hold(2, true); break;
    case 6: hold(3, false); break;
    case 7: if (!model.nheld[1] || model.nheld[1] == MOST_HELD || area->holder[1].last == area->cur) return false; model.held[1][model.nheld[1]++] = version_forward(1)->no; break;
    case 8: if (!behind) return false; versions_synced(0, area->cur->end); break;
    case 9: if (!behind) return false; versions_synced(0, area->stored->next->end); break;
    case 10: if (!behind) return false; good = step_back(); break;
    case 11: { Space s; if (commit_begin(&s)) commit_take(1ull << 40), commit_undo(); good = false; break; }
    }
    return no_memory = !good, true;
}

// --- the checks ---

static u32 mark[MEMORY / 16], epoch; static u64 nblocks, nplaces;
static u32 *mark_of(const void *p) { return &mark[((const u8 *)p - shared_base) / 16]; }
static void there(void *arg, const void *p, u64 size) { (void)arg, (void)size; nblocks++, *mark_of(p) = epoch; }
static void place(void *arg, const void *p, bool later) {
    (void)arg; if (*mark_of(p) == epoch + 1) DIE("a block has two places"); if (*mark_of(p) != epoch) DIE("a block that %s is not there any more", later ? "waits" : "is needed");
    *mark_of(p) = epoch + 1, nplaces++;
}
static bool lives(const void *p) { return *mark_of(p) - epoch < 2; }
static void same(const Version *v, u64 no, const char *who) {
    if (!lives(v) || v->no != no || model.version[no].at != v) DIE("the record of the %s version %llu is gone", who, (big)no);
    const Table *t = v->part[0]; if (t && !lives(t)) DIE("the table of the %s version %llu is gone", who, (big)no);
    for (int i = 0; t && i < ROWS; i++) if (t->row[i] && !lives(t->row[i])) DIE("a row of the %s version %llu is gone", who, (big)no);
    if (print(v) != model.version[no].print) DIE("the %s version %llu has changed", who, (big)no);
}
static bool anybody_needs(const Gone *g) { // what holders() has to find out
    bool is = !g->block || g->until > area->stored->no;
    for (int h = 0; h < HOLDERS; h++) if (model.nheld[h]) is |= model.held[h][0] < g->until && g->made <= model.held[h][model.nheld[h] - 1];
    return is;
}
static void lists(void) {
    for (int k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due; const char *name = k ? "slow" : "due"; u64 n = 0, bytes = 0, chunks = 0, idle = 0, at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0, chunks++)
            for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++, n++) if (c->g[i].block) bytes += shared_size(c->g[i].block), idle += !anybody_needs(&c->g[i]);
        if (n != q->count || bytes != q->bytes) DIE("%s has %llu blocks with %llu bytes, and counts %llu with %llu", name, (big)n, (big)bytes, (big)q->count, (big)q->bytes);
        if (k) idle_slow = idle;
        if (no_memory && idle) DIE("there was no memory, and in %s %llu blocks wait that nobody needs", name, (big)idle);
        if (no_memory && (q->used != q->first || chunks > n / GONE + 2)) DIE("there was no memory, and %s has %llu chunks for %llu blocks", name, (big)chunks, (big)n);
    }
}
static void check(void) {
    checks++, refusals += no_memory, epoch += 2, nblocks = nplaces = 0; const char *bad = shared_check(there, 0); if (bad) DIE("%s", bad);
    versions_blocks(place, 0); const Table *t = area->cur->part[0]; place(0, t, false), place(0, t->ballast, false);
    for (int i = 0; i < ROWS; i++) if (t->row[i]) place(0, t->row[i], false);
    if (nplaces != nblocks) DIE("%llu blocks belong to nobody", (big)(nblocks - nplaces));
    same(area->cur, area->cur->no, "newest"), same(area->stored, area->stored->no, "stored"); if (area->before != area->cur) DIE("something is left to do after the last commit");
    for (int h = 0; h < HOLDERS; h++) for (i64 i = 0; i < model.nheld[h]; i++) same(model.version[model.held[h][i]].at, model.held[h][i], "held");
    lists();
}

static bool gets_short(void) { // the list of the slow ones, by good commits
    for (u64 n = area->state.slow.count / 16 + 3; n; n--) step(0), check();
    return !idle_slow;
}
static int oldest(void) { // who holds an older version than all others; -1: nobody
    int who = -1; bool alone = false;
    for (int h = 0; h < HOLDERS; h++) if (model.nheld[h]) { u64 no = model.held[h][0], best = who < 0 ? ~(u64)0 : model.held[who][0]; if (no <= best) alone = no < best, who = no < best ? h : who; }
    return alone ? who : -1;
}

// --- going back to an earlier state. All pages but a few are one block, the ballast, which is not copied ---

static struct { void *at; u64 size; } region[6]; static int nregions; static u64 snap_size;
static void regions(u64 from, u64 pages_of_it) {
    u64 to = from + pages_of_it; int n = 0;
#define REGION(P, Z) (region[n].at = (P), region[n++].size = (Z), snap_size += (Z))
    REGION(&model, sizeof model), REGION(head, sizeof(Head)), REGION(shared_area(), sizeof(Area) + (HOLDERS + 1) * sizeof(Holder));
    REGION(pages, (from + 1) * sizeof(Page)), REGION(pages + to - 1, (npages - to + 1) * sizeof(Page)), REGION(data + SPAGE, (from - 1) * SPAGE);
    if (to != npages) DIE("the ballast should be at the end"); nregions = n;
}
static u8 *snap(void) { u8 *s = malloc(snap_size), *p = s; if (!s) DIE("no memory for the test"); for (int i = 0; i < nregions; p += region[i++].size) memcpy(p, region[i].at, region[i].size); return s; }
static void new_process(void) { memset(&st, 0, sizeof st); now = dropped = 0, failed = false, astray = 0, last = 0; }
static void load(const u8 *s) { for (int i = 0; i < nregions; s += region[i++].size) memcpy(region[i].at, s, region[i].size); new_process(); }

static void all(int depth) {
    if (!depth) return;
    u8 *s = snap();
    for (int o = 0; o < STEPS; o++) { path[npath++] = o; if (step(o)) check(), all(depth - 1), load(s); npath--; }
    free(s);
}

static void much_waits(void) { // for somebody who has just left, but not for the one who is older than what comes now
    for (int h = 1; h < HOLDERS; h++) if (model.nheld[h]) version_leave(h), model.nheld[h] = 0;
    hold(1, true); for (int i = 0; i < 12; i++) step(2), step(8), step(7);
    hold(2, true), step(2), step(8), version_leave(1), model.nheld[1] = 0;
}

static void die_in(int o) { // at one store after the other
    u8 *s = snap(); u64 no = area->cur->no, stored = content(area->stored); bool shorter = o == STEPS - 1 && gets_short();
    for (i64 k = (i64)(rnd() % 4);; k += 1 + (i64)(rnd() % 6)) {
        load(s), countdown = k;
        if (!setjmp(death)) { step(o), countdown = -1; break; }
        deaths++;
        for (volatile int again = 0; again < 3; again++) { new_process(), countdown = again < 2 ? (i64)(rnd() % 200) : -1; if (!setjmp(death)) { versions_repair(); break; } }
        countdown = -1, new_process(), when = "after a death, ", no_memory = false;
        if (area->cur->no != no) { if (o == 10 && content(area->cur) != stored) DIE("it has stepped back to something else"); remember(area->cur); }
        check();
        if (!shorter || rnd() % 2) step(STEPS - 1), check();
        else if (!gets_short()) DIE("good commits leave %llu slow blocks that nobody needs", (big)idle_slow);
        when = "";
    }
    load(s), free(s);
}

int main(int argc, char **argv) {
    bool random = argc > 1 && argv[1][0] == 'r'; if (argc < (random ? 7 : 4)) return printf("queues all DEPTH PAGES | random SEED STEPS PAGES DEATHS RUNS\n"), 2;
    i64 a[6] = {0}; for (int i = 2; i < argc && i < 8; i++) a[i - 2] = atoll(argv[i]);
    if (!shared_open(MEMORY) || !versions_open(HOLDERS + 1, 1)) DIE("it does not start");
    remember(area->cur); Space s; Version *w = commit_begin(&s); Table *t = commit_part(w, 0, sizeof *t); commit_drop(to_read(commit_take(100)), now);
    u64 most = 0; for (u64 p = 1; p < npages; p += PAGES(pages[p].what)) if (KIND(pages[p].what) == FREE && PAGES(pages[p].what) > most) most = PAGES(pages[p].what);
    u64 few = (u64)a[random ? 2 : 1]; void *gap = commit_take(few * SPAGE), *ballast = commit_take((most - few) * SPAGE); if (!ballast) DIE("no room for the ballast");
    t->ballast = to_read(ballast), commit_drop(to_read(gap), now); if (!publish(w)) DIE("no memory at the start");
    regions(page_of(t->ballast), most - few), versions_synced(0, area->cur->end); if (!change(ROWS, false)) DIE("no memory for the first rows"); versions_synced(0, area->cur->end), check();
    if (random) {
        seed = (u64)a[0] * 0x9E3779B97F4A7C15ull | 1; const u8 *start = snap();
        const u64 room = most_notes;
        for (i64 r = 0; r < a[4]; r++) {
            load(start), npath = 0, most_notes = r % 2 ? 180 : room;
            for (i64 i = 0; i < a[1]; i++) {
                int o = (int)(rnd() % STEPS); if (npath == PATH) memmove(path, path + 1, sizeof path - sizeof *path), npath--;
                path[npath++] = o; if (a[3] && rnd() % (u64)a[3] == 0) die_in(o);
                if (a[3] && rnd() % (4 * (u64)a[3]) == 0) { u8 *was = snap(); much_waits(), check(), die_in(STEPS - 1), load(was), free(was); }
                leaver = oldest(); bool goes = leaver >= 0 && (o < 4 || o == STEPS - 1) && rnd() % 4 == 0; if (goes) leave_at = 1 + (i64)(rnd() % 300);
                bool may = !goes && rnd() % 8 == 0; if (may) odd_from = 1 + (i64)(rnd() % 300), odd_to = odd_from + 1 + (i64)(rnd() % 300), odd.no = rnd() % (area->cur->no + 3);
                bool went = step(o), met = may && !odd_from; odd_from = odd_to = 0, announce_odd(0);
                if (goes && !leave_at && no_memory) { no_memory = false, check(), when = "the oldest one left in the last step, "; if (!gets_short()) DIE("good commits leave %llu slow blocks that nobody needs", (big)idle_slow); when = ""; continue; }
                leave_at = 0;
                if (!went) npath--; else if (!met) check(); else no_memory = false, check(), step(STEPS - 1), check();
            }
        }
    } else all((int)a[0]);
    printf("%d in a chunk, %llu pages: %llu checks, %llu without memory, %llu deaths, %llu times back\nQUEUES OK\n", (int)GONE, (big)few, (big)checks, (big)refusals, (big)deaths, (big)backs);
}
