// The real store of the runtime under a schedule: sched DIR SECONDS [SEED [CASES]] > TRACE
// Workers and the journal process are real processes, forked as web_serve does it, but only one runs at a time, from one stop
// (store.h) to the next, and a random generator says which. All can be killed at any stop; then the file loses a part of what no
// fsync covers, and new processes start from it. The trace has one line for every step of Model.lean, with what the C code gave;
// Replay.lean makes the same steps in the model and compares. The routes are random lists of the operations below, which
// Replay.lean has too. What web.c does around a route (attempt, coro_yield, flush_queued) is written again here, in `section`
// and `main`: nothing else of web.c is needed.
#define ZEPTO_RT_VISIBLE // it is linked with libc
#include "store.h"
#include "strings.h"
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { LIST, LOOP, COUNT, COUNTK, ALLK, FIND, GET, TWO, NOW, READS, ADD = READS, TRYADD, SET, TRYSET, PUSH, SAME, DEL, FILL, FAIL, OPS };
enum { WORKERS = 4, CONNS = 8, J = WORKERS, MAXOPS = 8, MAXSECS = 3, LOOK = 64, LAST = 0, FETCH, SEND };
typedef struct Op { i32 k, t, i, x, y; } Op; // operation, table, id, key, name
typedef struct Route { i32 reads, nsecs, nops[MAXSECS], then[MAXSECS]; Op ops[MAXSECS][MAXOPS]; } Route; // then: how a section ends
typedef struct Go { i64 sec, snapshot, fine, arena, part, clock; u64 acc, look[LOOK]; Route r; } Go; // to a process
typedef struct Note { i64 why, locked, clocked, wait, failed; u64 out, saw[LOOK]; Seen s; } Note; // from a process; saw: what stands at `look`

// --- a process: what a route does ---

static int in, out; // the pipes of this process
static Go go;
static Note note;
static TableDecl T[2];
static u64 acc;

static bool get(int fd, void *p, i64 n) { // all of it: a pipe may give a part
    for (i64 k; n > 0; p = (u8 *)p + k, n -= k) if ((k = read(fd, p, n)) <= 0) return false;
    return true;
}
static bool put(int fd, const void *p, i64 n) {
    for (i64 k; n > 0; p = (const u8 *)p + k, n -= k) if ((k = write(fd, p, n)) <= 0) return false;
    return true;
}

void stop(i64 why) {
    note.why = why, note.locked = store_locked();
    store_seen(&note.s);
    for (i64 i = 0; i < LOOK; i++) note.saw[i] = go.look[i] ? store_word(go.look[i]) : 0;
    if (!put(out, &note, sizeof note) || !get(in, &go, sizeof go)) _exit(0); // the scheduler has gone
    store_fine = go.fine;
}

typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern TryFrame *rt_route_frame;
extern i64 rt_fail_status;
void list_clear(List *l);
_Noreturn void failStatus(i64 status, Str *msg);

static void mix(u64 x) { acc = (acc ^ x) * 1099511628211u, acc ^= acc >> 29; }

// The name with a number: "n12xxx"; the length depends on the number, so that blocks of many sizes are freed and used again.
static i64 name_len(i64 n) { return n % 11 == 0 ? 745 : n % 7 == 0 ? 3000 : 8 + n * 37 % 90; }
static Str *name(i64 n) {
    static char b[3001];
    memset(b, 'x', sizeof b), b[snprintf(b, sizeof b, "n%lld", (long long)n)] = 'x';
    return str_new((u8 *)b, name_len(n));
}
static u64 name_no(Str *s) { // or a number that no name has
    if (s->len < 8 || s->len > 3000 || s->p[0] != 'n') return ~0ull;
    i64 n = 0, i = 1;
    while (i < s->len && s->p[i] >= '0' && s->p[i] <= '9') n = n * 10 + (s->p[i++] - '0');
    if (s->len != name_len(n)) return ~1ull;
    for (; i < s->len; i++) if (s->p[i] != 'x') return ~2ull;
    return (u64)n;
}

static void row(Row r) {
    if (!r) return mix(0);
    List *l = (List *)r[3];
    mix(r[0]), mix(r[1]), mix(name_no((Str *)r[2])), mix(l->len);
    for (i64 i = 0; i < l->len && i < 100; i++) mix(list_get(l, i));
}
static void rows(List *l) { for (i64 i = 0; i < l->len; i++) row((Row)list_get(l, i)); mix(l->len); }
static u64 as_word(Str *s) { return (u64)s; }

static void operation(Op o) {
    TableDecl *t = &T[o.t];
    u64 c[4] = {1, (u64)o.x, 2, 0};
    switch (o.k) {
    case LIST: rows(table_list(t)); return;
    case LOOP: {
        i64 pos = 0, n = 0;
        for (Row r; (r = table_next(t, &pos)); n++) { if (n % 256 == 5) stop(S_MORE); row(r); }
        mix(n);
        return;
    }
    case COUNT: mix(table_count(t, 0, 0)); return;
    case COUNTK: mix(table_count(t, 1, c)); return;
    case ALLK: rows(table_all(t, 1, c)); return;
    case FIND: c[3] = as_word(name(o.y)), row(table_find(t, 1, c + 2)); return;
    case GET: row(table_get(t, o.i)); return;
    case TWO: c[3] = as_word(name(o.y)), rows(table_all(t, 2, c)); return;
    case NOW: store_clock(), note.clocked = 1, mix(go.clock); return;
    case ADD: case FILL: case TRYADD: {
        TryFrame f;
        if (o.k == TRYADD && rt_try_enter(&f)) return mix(409);
        for (i64 j = 0; j < (o.k == FILL ? o.i : 1); j++) {
            if (j % 256 == 5) stop(S_MORE);
            u64 w[4] = {0, (u64)(o.k == FILL ? j % 5 : o.x), as_word(name(o.y + j)), (u64)list_new(0, 8, ATOMIC)};
            mix(table_add(t, w)[0]);
        }
        if (o.k == TRYADD) rt_try_leave(&f);
        return;
    }
    case FAIL: failStatus(418, S("refused"));
    }
    Row r = table_get(t, o.i);
    if (!r) return mix(0);
    if (o.k == DEL) table_delete(t, r);
    else {
        TryFrame f;
        if (o.k == TRYSET && rt_try_enter(&f)) return mix(409);
        Str *s = name(o.y);
        table_before(t, r);
        List *l = (List *)r[3];
        if (o.k == PUSH) { if (l->len >= 8) list_clear(l); list_push(l, o.x); }
        else if (o.k == SAME) { // row.tags = [x for x in row.tags]
            List *n = list_new(l->len, 8, ATOMIC);
            for (i64 i = 0; i < l->len; i++) list_set(n, i, list_get(l, i));
            r[3] = (u64)n;
        } else r[1] = (u64)o.x, r[2] = as_word(s);
        table_after(t, r);
        if (o.k == TRYSET) rt_try_leave(&f);
    }
    mix(1);
}

// One section of a route, as `attempt` and `coro_yield` of web.c run it.
static void section(void) {
    Route r = go.r;
    i64 sec = go.sec, snapshot = go.snapshot, then = r.then[sec];
    acc = go.acc, note = (Note){0};
    i64 arena = go.arena ? rt_arena_begin() : -1;
    rt_arena_cur = arena, rt_arena_on = arena >= 0;
    TryFrame f, *saved = rt_route_frame;
    store_begin(snapshot, !r.reads);
    if (snapshot) stop(S_SNAP);
    rt_route_frame = &f, rt_fail_status = 0;
    i64 why = S_END;
    if (!rt_try_enter(&f)) {
        for (i64 i = 0; i < r.nops[sec]; i++) operation(r.ops[sec][i]), stop(S_MORE);
        if (then) store_effect();
        if (then != FETCH) note.wait = tx_commit(); // `fetch` is not allowed after a change, and does not commit
        rt_try_leave(&f);
    } else if (store_again()) why = S_AGAIN;
    else tx_undo(), mix(666), note.failed = 1, note.wait = tx_commit();
    store_end();
    rt_route_frame = saved;
    rt_arena_on = false;
    if (arena >= 0) rt_arena_end(arena);
    note.out = acc, note.clocked = 0;
    stop(why);
}

static i64 sync_(const u8 *p, i64 n) {
    stop(S_SEALED);
    return store_write(p, go.part ? 1 + go.part % n : n); // a part: it will be killed in the middle of this
}

// --- a process: the start ---

static struct { i64 kind, n; void *args[1]; } Int = {K_INT}, Text = {K_STR}, Ints = {K_LIST, 1, {&Int}};
static void declare(void) {
    static struct { i64 kind, n; void *args[1 + 4 * 4]; } d[2];
    static ColumnDecl cols[2][4];
    static ProgramDecl p;
    static TableDecl *ts[2] = {&T[0], &T[1]};
    static const char *names[] = {"id", "key", "name", "tags"}, *types[] = {"int", "int", "str", "[int]"};
    void *descs[] = {&Int, &Int, &Text, &Ints};
    for (i64 i = 0; i < 2; i++) {
        T[i].name = i ? S("B") : S("A"), T[i].at = S("t.zepto:1"), T[i].row = (Desc *)&d[i], T[i].ncols = 4, T[i].cols = cols[i];
        d[i].kind = K_STRUCT, d[i].n = 4, d[i].args[0] = T[i].name;
        for (i64 c = 0; c < 4; c++) {
            i64 flags = COL_INDEX | (c == 2 ? COL_UNIQUE : 0);
            cols[i][c] = (ColumnDecl){.name = str_c(names[c]), .type = str_c(types[c]), .at = T[i].at, .flags = flags};
            d[i].args[1 + 2 * c] = cols[i][c].name, d[i].args[2 + 2 * c] = descs[c];
        }
    }
    p.ntables = 2, p.tables = ts, p.serves = 1;
    tables_init(&p);
}

static const char *folder;
static i64 workers;
static int to[J + 1][2], from[J + 1][2]; // the pipes to and from the processes

static void take_pipes(i64 me) { // the others are closed: the scheduler sees the end of a process by its pipe
    for (i64 i = 0; i <= J; i++) {
        if (i == me) in = to[i][0], out = from[i][1];
        else close(to[i][0]), close(from[i][1]);
        close(to[i][1]), close(from[i][0]);
    }
}

i64 table_last(TableDecl *t); // journal.h
static void life(void) { // the first process: reads the data, starts the workers, and is the journal process from then on
    declare();
    data_open(str_c(folder));
    for (i64 i = 0; i < 2; i++) rows(table_list(&T[i])), mix(table_last(&T[i]));
    store_open(workers);
    for (i64 i = 0; i < workers; i++)
        if (fork() == 0) {
            take_pipes(i), store_worker(i);
            for (stop(S_READY);;) section();
        }
    take_pipes(J);
    note.out = acc;
    for (stop(S_READY);;) store_batch(sync_), stop(S_DONE);
}
static void nothing(void) {}

typedef struct ProgInfo { // core.c
    void (*main)(void), (*init)(void);
    u8 *globals, *globals_end, *rtdata, *rtdata_end;
    i64 os;
    u8 *text, *lines;
    void *calls;
} ProgInfo;
_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);
#ifdef __APPLE__
extern u8 data_from[] __asm("segment$start$__DATA"), data_to[] __asm("segment$end$__DATA");
#else
extern u8 data_from[] __asm("__data_start"), data_to[] __asm("_end");
#endif
extern char **environ;

// --- the scheduler ---

static u64 seed;
static u64 rnd(u64 n) { seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17; return (seed * 0x2545F4914F6CDD1Du >> 20) % n; }
static bool one_in(u64 n) { return rnd(n) == 0; }

static pid_t pid;
static char file[4096];
static i64 now, holder, steps, lines0, synced; // the process with the lock or -1; lines at the start; what the last fsync covers
static bool big;
static i64 known; // SCHED_KNOWN=N: let the known mistake N of the prototype happen (run.sh lists them); 9: 1 and 2, for a repaired store
static i64 names_used, fills;
static struct Proc { bool busy, wants, clocked; i64 conn, weight, why; } P[J + 1];
static struct Conn { enum { IDLE, READY, RUNS } at; i64 sec, must, nwait, wait[MAXSECS + 1]; u64 acc; Route r; } C[CONNS];
static Seen seen;
static i64 stage; // of the journal process: 0 nothing, 1 sealed, 2 written, 3 synced, 4 half shown; -1 a batch without lines, only an index
static bool all_fine; // worker 0 stops at every S_FINE
static struct { u64 at, epoch; } shown[LOOK]; // known 3: the snapshots that were shown and lie still in their blocks
static bool begins;                           // known 3: write what mc_begin and the snapshots do (lines "p", for Reclaim.lean)

static _Noreturn void end(const char *what, i64 who) { // the store has done what it never may
    printf("%s %lld\n", what, (long long)who), fflush(stdout);
    if (pid) kill(-pid, SIGKILL);
    fprintf(stderr, "sched: %s: process %lld after %lld steps\n", what, (long long)who, (long long)steps);
    exit(3);
}

static Note hear(i64 p) {
    Note n;
    struct pollfd f = {from[p][0], POLLIN, 0};
    if (poll(&f, 1, 60000) == 0) end("hangs", p);
    if (!get(from[p][0], &n, sizeof n)) end("died", p);
    seen = n.s, P[p].why = n.why;
    P[p].wants = n.why == S_LOCK, P[p].clocked = n.clocked;
    if (n.locked) holder = p;
    else if (holder == p) holder = -1;
    for (i64 i = 0; i < LOOK; i++)
        if (shown[i].at && n.saw[i] != shown[i].epoch) printf("p free %llu\n", (unsigned long long)shown[i].at), shown[i].at = 0;
    return n;
}
static Note say(i64 p, Go *g) {
    g->clock = now;
    for (i64 i = 0; i < LOOK; i++) g->look[i] = shown[i].at;
    if (!put(to[p][1], g, sizeof *g)) end("died", p);
    return hear(p);
}
#define LINE(...) (printf(__VA_ARGS__), printf(" | %lld %lld\n", (long long)seen.cur, (long long)seen.dur), steps++)

static i64 file_lines(void) {
    static char b[1 << 16];
    i64 n = 0, fd = open(file, O_RDONLY);
    for (i64 k; (k = read(fd, b, sizeof b)) > 0;) for (i64 i = 0; i < k; i++) n += b[i] == '\n';
    return close(fd), n;
}
static i64 file_size(void) { i64 fd = open(file, O_RDONLY), n = lseek(fd, 0, SEEK_END); return close(fd), n; }

static void begin_life(void) {
    for (i64 i = 0; i <= J; i++) if (pipe(to[i]) || pipe(from[i])) exit(4);
    fflush(stdout);
    if (!(pid = fork())) {
        setpgid(0, 0), signal(SIGPIPE, SIG_IGN);
        ProgInfo info = {life, nothing, data_from, data_to, 0, 0,
#ifdef __APPLE__
            1
#endif
        };
        static char *argv[] = {"sched", 0};
        rt_start(1, argv, environ, &info);
    }
    setpgid(pid, pid);
    for (i64 i = 0; i <= J; i++) close(to[i][0]), close(from[i][1]);
    memset(P, 0, sizeof P), memset(C, 0, sizeof C), memset(shown, 0, sizeof shown), holder = -1, stage = 0, begins = false;
    for (i64 i = 0; i <= J; i++) P[i].weight = 8;
    for (i64 i = 0; i < workers; i++) hear(i);
    Note n = hear(J);
    lines0 = file_lines();
    static ino_t was;
    struct stat st;
    stat(file, &st);
    if (st.st_ino != was) was = st.st_ino, synced = st.st_size; // it was written anew, which ends with an fsync
    LINE("open %lld %llu %lld", (long long)seen.seq0, (unsigned long long)n.out, (long long)seen.last);
}

static void end_life(void) {
    kill(-pid, SIGKILL), waitpid(pid, 0, 0);
    char c;
    for (i64 i = 0; i <= J; i++) { while (read(from[i][0], &c, 1) > 0) {} close(from[i][0]), close(to[i][1]); }
    int fd = open(folder, O_RDONLY); // the lock on the folder goes with the last of them
    flock(fd, LOCK_EX), close(fd);
}

static Op any_op(bool write) {
    Op o = {0};
    o.k = write ? ADD + rnd(OPS - ADD) : rnd(big ? NOW + 1 : READS);
    if (write && o.k >= FILL && !one_in(3)) o.k = SET;
    if (o.k == SAME && known != 1 && known != 9) o.k = PUSH; // see new_route
    if (big && (o.k == LIST || o.k == LOOP) && one_in(2)) o.k = GET;
    o.t = one_in(4), o.x = rnd(5);
    i64 top = seen.top[o.t];
    o.i = one_in(2) ? 1 + rnd(top + 2) : top > 8 ? top - rnd(8) : 1 + rnd(8);
    o.y = rnd(big && one_in(3) ? 200000 : 40);
    if (o.k == FILL) o.i = big ? 1 + rnd(500) : 1 + rnd(9), o.y = names_used, names_used += o.i;
    return o;
}

static void give(i64 c) { // the connection takes C[c].r as its next request
    Route *r = &C[c].r;
    printf("route %lld %d %d", (long long)c, r->reads, r->nsecs);
    for (i64 s = 0; s < r->nsecs; s++) {
        printf(" %d %d", r->then[s], r->nops[s]);
        for (Op *o = r->ops[s]; o < r->ops[s] + r->nops[s]; o++) printf(" %d %d %d %d %d", o->k, o->t, o->i, o->x, o->y);
    }
    LINE("%s", "");
    C[c].at = READY, C[c].sec = C[c].must = C[c].acc = 0;
}

static void new_route(i64 c) {
    Route *r = &C[c].r;
    *r = (Route){.reads = one_in(3), .nsecs = one_in(4) ? 2 + rnd(2) : 1};
    bool writes = !r->reads && !one_in(5);
    for (i64 s = 0; s < r->nsecs; s++) {
        bool last = s == r->nsecs - 1, w = writes && one_in(2);
        r->then[s] = last ? LAST : w || one_in(2) ? SEND : FETCH;
        r->nops[s] = s && !r->reads && one_in(6) ? 0 : 1 + rnd(MAXOPS - 1); // none: it does not even look at a table after the pause
        for (i64 i = 0; i < r->nops[s]; i++) r->ops[s][i] = any_op(i > 0 && (w || (last && writes)) && !one_in(3));
        if (r->reads && r->nsecs == 1 && one_in(20)) r->ops[s][r->nops[s] - 1] = any_op(true); // the flag is only a hint
    }
    if (writes && one_in(8)) // row.tags = the same list again: only in routes that cannot fail, and with an arena (known 1 and 2)
        for (i64 i = 0; i < r->nops[0]; i++) {
            i32 *k = &r->ops[0][i].k;
            *k = *k == ADD ? TRYADD : *k == SET ? TRYSET : *k == FILL || *k == FAIL ? SAME : *k, r->nsecs = 1, r->then[0] = LAST;
        }
    if (++fills < 9) // rows to begin with
        *r = (Route){.nsecs = 1, .nops = {1}, .ops = {{{FILL, fills & 1, big ? 800 : 4, 0, names_used}}}}, names_used += 800;
    give(c);
}

static void leave(i64 c) {
    struct Conn *x = &C[c];
    if (x->wait[0] <= seen.dur + seen.seq0) memmove(x->wait, x->wait + 1, --x->nwait * sizeof(i64)), LINE("leave %lld", (long long)c);
    else LINE("stay %lld", (long long)c);
}

static void show(void) { // a snapshot has become the newest one
    if (!begins) return;
    i64 i = 0;
    while (i < LOOK && shown[i].at) i++;
    if (i == LOOK) end("too many snapshots", J);
    shown[i].at = seen.block, shown[i].epoch = seen.epoch;
    printf("p publish %llu %llu\n", (unsigned long long)seen.block, (unsigned long long)seen.epoch);
}

static void journal(void) {
    Go g = {.fine = one_in(4)};
    if (!P[J].busy) P[J].busy = true, stage = 0, P[J].weight = 1 << 2 * rnd(4);
    u64 was = seen.block;
    Note n = say(J, &g);
    if (n.why == S_SEALED) stage = 1, LINE("seal %lld", (long long)seen.last);
    else if (n.why == S_WRITTEN) stage = 2, LINE("write");
    else if (n.why == S_FINE && stage == 3 && seen.block != was) stage = 4, show(), LINE("show1"); // M->cur is new, M->shown is not yet
    else if (n.why == S_SHOW || (n.why == S_DONE && stage)) {
        if (stage == 2) stage = 3, synced = file_size(), LINE("fsync");
        else if (stage == 3) stage = 4, show(), LINE("show1");
        else if (stage == 4) { if (n.why == S_DONE) stage = 0, LINE("show2"); }
        else show(), stage = -1, LINE("index");
    }
    if (n.why == S_DONE) P[J].busy = false;
}

static bool has(Route *r, i32 k) {
    for (i64 s = 0; s < r->nsecs; s++)
        for (i64 i = 0; i < r->nops[s]; i++) if (r->ops[s][i].k == k) return true;
    return false;
}

static bool slow_one(void) { for (i64 p = 0; p < workers; p++) if (P[p].busy && !P[p].weight) return true; return false; }
static void worker(i64 p, i64 c) { // goes on, or begins the next section of c
    struct Conn *x = &C[c];
    Go g = {.fine = (all_fine && p == 0) || one_in(4)};
    if (!P[p].busy) {
        P[p].weight = workers > 1 && !slow_one() && one_in(x->r.reads ? 12 : 40) ? 0 : 1 << 2 * rnd(4);
        P[p].busy = true, P[p].conn = c;
        g.r = x->r, g.sec = x->sec, g.acc = x->acc, g.arena = !one_in(10) || (known != 9 && has(&x->r, SAME));
        if (known == 2) g.arena = !has(&x->r, SAME);
        g.snapshot = !x->must && (x->r.reads || one_in(2));
        x->at = RUNS;
    } else if (P[p].wants) LINE("lock %lld", (long long)c);
    Note n = say(p, &g);
    if (n.why == S_SNAP) LINE("snap %lld %lld", (long long)c, (long long)seen.snap);
    if (n.why == S_AGAIN) LINE("again %lld", (long long)c), x->at = READY, x->must = 1, x->sec = x->acc = 0;
    if (n.why == S_END) {
        i64 then = x->r.then[x->sec];
        LINE("end %lld %lld %lld %llu %lld %lld", (long long)c, (long long)then, (long long)n.wait, (unsigned long long)n.out,
             (long long)n.failed, (long long)seen.last);
        x->wait[x->nwait++] = n.wait, x->acc = n.out, x->sec++, x->must = !x->r.reads;
        x->at = then && !n.failed ? READY : IDLE;
    }
    if (n.why == S_END || n.why == S_AGAIN) P[p].busy = false;
}

static bool running(void) { for (i64 p = 0; p < workers; p++) if (P[p].busy) return true; return false; }

static void crash(void) {
    i64 cut = 0;
    if (stage == 1 && one_in(2)) say(J, &(Go){.part = 1 + rnd(1 << 30)}); // in the middle of the write
    end_life();
    i64 size = file_size();
    if (size > synced && one_in(2)) cut = 1, truncate(file, size = synced + rnd(size - synced + 1)), synced = size;
    LINE("%s %lld", cut ? "power" : "kill", (long long)(file_lines() - lines0));
    begin_life();
}

// Known 3, a schedule by hand, the one of `prototype_wrong` in Reclaim.lean: a reader has loaded M->cur and stands still while x
// snapshots come and go, then it reads the epoch of its own and stands still for y more before it announces it. Is what it reads from
// then on kept for it? (13: the same stops in another mc_begin, without the lines for Reclaim.lean.)
static void others(i64 n) { // transactions of worker 1, up to three for one batch; the names have the size of a snapshot
    while (n-- > 0) {
        for (i64 k = rnd(3), c = 1; k >= 0; k--, c += 2) { // connections 1, 3 and 5
            C[c].r = (Route){.nsecs = 1, .nops = {1}, .ops = {{{SET, 0, 1 + rnd(3), 1, 11 * ++names_used}}}}, give(c), C[c].must = 1;
            do worker(1, c); while (P[1].busy);
        }
        do journal(); while (P[J].busy);
        for (i64 c = 1; c < 7; c += 2) if (C[c].nwait) leave(c);
    }
}
static bool reader_on(void) { worker(0, 0); return P[0].why == S_SNAP; } // to its next stop: does it have a snapshot?
#define TELL(...) (begins ? printf(__VA_ARGS__) : 0)
static void stale(void) {
    i64 x = 1 + rnd(16), y = 1 + rnd(24);
    C[1].r = (Route){.nsecs = 1, .nops = {1}, .ops = {{{FILL, 0, 70, 0, 1000000}}}}, names_used = 1, give(1), C[1].must = 1;
    do worker(1, 1); while (P[1].busy);
    do journal(); while (P[J].busy);
    leave(1), others(1);
    all_fine = true, begins = known == 3, show();
    C[0].r = (Route){.reads = 1, .nsecs = 1, .nops = {2}, .ops = {{{LIST}, {ALLK, 0, 0, 1}}}}, give(0);
    worker(0, 0);
    for (;;) { // once around the loop of mc_begin: load, read the epoch, announce it, look again
        if (reader_on()) break;
        TELL("p load %llu\n", (unsigned long long)seen.block), others(x), x = 0;
        if (reader_on()) break;
        TELL("p number\n"), others(y), y = 0;
        if (reader_on()) break;
        TELL("p announce %llu\n", (unsigned long long)seen.says), others(rnd(4));
        bool has_it = reader_on();
        TELL("p check %d\n", has_it);
        if (has_it) break;
        others(rnd(4));
    }
    others(12);
    begins = false, memset(shown, 0, sizeof shown);
    while (P[0].busy) worker(0, 0);
    all_fine = false;
}

int main(int argc, char **argv) {
    if (argc < 3) return fprintf(stderr, "usage: sched DIR SECONDS [SEED [CASES]] > TRACE\n"), 2;
    static char dir[4000];
    time_t until = time(0) + atoi(argv[2]);
    i64 first = argc > 3 ? atoll(argv[3]) : 1, cases = argc > 4 ? atoll(argv[4]) : 1 << 30, k;
    if (getenv("SCHED_KNOWN")) known = atoi(getenv("SCHED_KNOWN"));
    bool by_hand = known % 10 == 3;
    setenv("ZEPTO_SYNC_US", "1", 1), signal(SIGPIPE, SIG_IGN); // an fsync is a stop for us (mc.c)
    for (k = first; k < first + cases && (time(0) < until || argc > 4); k++) {
        seed = k * 0x9E3779B97F4A7C15u | 1;
        for (i64 i = 0; i < 9; i++) rnd(1);
        workers = by_hand ? 2 : 1 + rnd(WORKERS), big = one_in(6), names_used = 1000000, now = 0, steps = 0, synced = 0;
        bool slow = workers > 1 && (big || one_in(4)); // a long case, in which a reader stays behind for hundreds of changes
        i64 conns = by_hand ? CONNS : workers * (1 + rnd(CONNS / WORKERS));
        i64 max = slow ? 9000 : 200 + rnd(1200), kills = slow ? 4000 : one_in(2) ? 300 : 1 << 30;
        fills = 0;
        snprintf(dir, sizeof dir, "%s/%lld", argv[1], (long long)k), folder = dir;
        snprintf(file, sizeof file, "%s/tables.jsonl", dir);
        unlink(file); // of a run that ended early
        printf("case %lld %lld\n", (long long)k, (long long)conns);
        begin_life();
        if (by_hand) stale(), max = 0, kills = 1 << 30;
        for (bool ends = false; !ends || running();) { // at the end only what runs goes on, so that a slow reader is compared too
            ends = steps >= max;
            i64 n = 0, w[CONNS + J + 4], what[CONNS + J + 4], sum = 0;
            bool clocked = false;
#define MAY(weight, x) (w[n] = (weight), sum += w[n], what[n++] = (x))
            for (i64 p = 0; p <= J; p++) {
                clocked = clocked || P[p].clocked;
                // weight 0: thousands of steps of others lie between two of its own
                if ((p == J || P[p].busy) && !(P[p].wants && holder >= 0)) MAY(P[p].weight * 256 + 1, 100 + p);
            }
            for (i64 c = 0; c < conns && !ends; c++) {
                if (C[c].at == READY && !P[c % workers].busy && !(C[c].nwait && C[c].r.then[C[c].sec - 1] != FETCH)) MAY(2048, 200 + c);
                if (C[c].at == IDLE && !C[c].nwait) MAY(2048, 300 + c);
                if (C[c].nwait) MAY(C[c].wait[0] <= seen.dur + seen.seq0 ? 2048 : 64, 400 + c);
            }
            if (!clocked && !ends) MAY(8, 500);
            i64 x = rnd(sum), i = 0;
            while (x >= w[i]) x -= w[i++];
            i64 c = what[i] % 100;
            if (one_in(kills) || (stage == 2 && one_in(kills / 10 + 1))) crash();
            else if (what[i] == 100 + J) journal();
            else if (what[i] < 200) worker(c, P[c].conn);
            else if (what[i] < 300) worker(c % workers, c);
            else if (what[i] < 400) new_route(c);
            else if (what[i] < 500) leave(c);
            else now++, LINE("tick");
        }
        crash(), end_life(); // what is in the file at the end is read once more
        unlink(file), rmdir(dir);
    }
    fprintf(stderr, "sched: %lld cases\n", (long long)(k - first));
}
