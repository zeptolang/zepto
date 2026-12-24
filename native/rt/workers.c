// The processes of a service with several workers, and the messages between them (workers.h).
#include "workers.h"
#include "shared.h"
#include "files.h"
#include "gc.h"
#include "jproc.h"
#include "limit.h"
#include "record.h"
#include "strings.h"
#include "view.h"
#include <stdatomic.h>

i64 worker_me, workers_n;

typedef struct Words { // of one process, to be read by all
    _Alignas(128) _Atomic i64 conns;
    _Atomic i64 came; // connections that main has given it
    _Atomic u64 held; // what counts in the limit
    _Atomic i64 gave; // the last time that somebody has asked, and this process has given back what it did not need
    _Atomic i64 runs;  // odd: a route runs, and until it ends or waits this process hears nothing. Each time has a number of its own
    _Atomic i64 asked; // of main: how often one of them has asked
    _Atomic bool asks; // of main: it waits for what the others give back
    _Atomic bool stops; // of main: from here on readers end, and nobody takes their place
    _Atomic i64 pid;    // of a reader, written by the template
#ifdef ZEPTO_RUNTIME_TESTS
    i64 did[DIDS];
    u64 most;
#endif
    _Alignas(128) _Atomic i64 told; // of main: clock_told. INT64_MIN: it is about to look; INT64_MAX: nothing
    _Alignas(128) _Atomic u64 quick; // for 64 routes each: whose last run was a short one
} Words;
static Words *words;
#define GET(field) atomic_load_explicit(&(field), memory_order_relaxed)
#define SET(field, v) atomic_store_explicit(&(field), v, memory_order_relaxed)
#define GET_ALL(field) atomic_load_explicit(&(field), memory_order_acquire) // and what was done before it was set
#define SET_ALL(field, v) atomic_store_explicit(&(field), v, memory_order_release)
static i64 template_pid; // for main; 0: there is none (any more)

void rt_err_str(Str *s);
Str *env_(Str *name);
void hash_seed(void); // map.c

#ifdef ZEPTO_RUNTIME_TESTS
void workers_did(i64 what) { words[worker_me].did[what]++; }
#endif

static _Atomic u64 *quick_ones(i64 route, u64 *bit) { // two routes may have the same one: it is only a guess
    *bit = (u64)1 << (route & 63);
    return &words[(route >> 6) % workers_n].quick;
}

void workers_took(i64 route, i64 ns) {
    u64 bit;
    _Atomic u64 *w = quick_ones(route, &bit);
    bool was = GET(*w) & bit, is = ns <= 5000000;
    if (is && !was) atomic_fetch_or_explicit(w, bit, memory_order_relaxed);
    if (was && !is) atomic_fetch_and_explicit(w, ~bit, memory_order_relaxed);
}

bool workers_long(i64 route) {
    u64 bit;
    return !(GET(*quick_ones(route, &bit)) & bit);
}

static i64 weight(i64 who) { return GET(words[who].conns); }

void workers_count(i64 conns) { SET(words[worker_me].conns, worker_me ? conns : 2 * conns + 1); }

bool workers_least(void) {
    i64 mine = weight(worker_me);
    for (i64 i = 0; i < workers_n; i++)
        if (weight(i) < mine) return false;
    return true;
}

// --- the clock ---

i64 wall_ms(void); // misc.c
static i64 least = INT64_MAX, most = INT64_MIN; // of this run: the first last moment of its ranges and, in a reader, the last first one
#ifdef ZEPTO_RUNTIME_TESTS
i64 clock_at;
#endif

static inline void look_here(void) { // the clock is not memory: a fence alone does not keep a look at it in its place
#if defined(__aarch64__)
    __asm__ volatile("dsb ish\n\tisb" : : : "memory");
#else
    __asm__ volatile("mfence\n\tlfence" : : : "memory");
#endif
}

void clock_before(void) {
    if (!workers_n) return;
    if (!worker_me) SET(words[0].told, INT64_MIN);
    look_here();
}

void clock_told(i64 first, i64 last) {
    if (!workers_n) return;
#ifdef ZEPTO_RUNTIME_TESTS
    if (last < least) clock_at = rt_now();
#endif
    if (last < least) least = last;
    if (!worker_me) return SET_ALL(words[0].told, least);
    look_here();
    if (first > most) most = first;
    i64 told = GET_ALL(words[0].told); // before the version: main takes it back when that one is published
    if (most > least || first > told || first > view_latest()) only_in_main();
}

i64 clock_latest(void) {
    if (!workers_n) return INT64_MAX;
    look_here();
    i64 now = wall_ms();
    return now < least ? now : least;
}

void clock_done(void) {
#ifdef ZEPTO_RUNTIME_TESTS
    clock_at = 0;
#endif
    if (least == INT64_MAX) return;
    least = INT64_MAX, most = INT64_MIN;
    if (!worker_me) SET_ALL(words[0].told, INT64_MAX);
}

// --- the limit for the memory ---

extern bool (*rt_ask)(u64 enough); // gc.c
void rt_make_room(void);
u64 rt_since_gc(void);
static u64 others; // so much of rt_held is what the other processes hold
static void rest(i64 us);

static void count_all(u64 more) { // rt_held always has the others in it, also while this process asks them
    rt_held -= others, others = 0;
    if ((i64)rt_held < 0) rt_held = 0; // a reader has given back what it had from the fork: that was not counted
    SET(words[worker_me].held, rt_held + more);
    atomic_thread_fence(memory_order_seq_cst); // of two that do this at the same time one at least sees the other: tests/workers/limit.py
#ifdef ZEPTO_RUNTIME_TESTS
    if (words[worker_me].most < rt_held) words[worker_me].most = rt_held;
#endif
    for (i64 i = 0; i < workers_n; i++)
        if (i != worker_me) others += GET(words[i].held);
    rt_held += others;
}

static void gave(i64 no) {
    if (GET(words[worker_me].gave) < no) SET_ALL(words[worker_me].gave, no);
}

static bool holds(i64 i) { return GET(words[i].held) > 1 << 19; }

static i64 bells[WORKERS_MOST][2]; // of each process: its own end, and the one that the others ring. Whoever takes the place of a dead reader has the same
i64 workers_bell(void) { return bells[worker_me][0]; }

// A route of a reader that finds no memory while main asks does not wait: main runs it again, and has the memory of this one for it.
static bool main_first(void) { return rt_not_here && GET_ALL(words[0].asks); }

static bool giving; // this process gives back what it does not need, and wants nothing

#ifdef ZEPTO_RUNTIME_TESTS
static i64 stood; // so often main has waited for long
#endif

// All that hold something give back what they do not need. Waits until they have, or there is enough: for one in a route until `end`.
// runs: which run each of them was in before.
static void ask_all(u64 enough, i64 from, i64 end, i64 *runs) {
    i64 want[WORKERS_MOST], n = 0;
    for (i64 i = 0; i < workers_n; i++) {
        runs[i] = GET(words[i].runs);
        if (i != worker_me && holds(i)) want[n++] = i;
    }
    if (!n) return;
    i64 no = atomic_fetch_add_explicit(&words[0].asked, 1, memory_order_relaxed) + 1;
    for (i64 k = 0; k < n; k++) net_send(bells[want[k]][1], (const u8 *)"", 1); // if it is full, there is enough to hear
    for (; n && rt_held > enough && !main_first(); count_all(0)) {
        i64 i = want[n - 1];
        gave(GET(words[0].asked)); // it has done so before it asked: two that ask do not wait for each other
        if (GET_ALL(words[i].gave) >= no || !holds(i)) n--; // who has died holds nothing
        else if (rt_now() < (GET(words[i].runs) & 1 ? end : from + 1000000000)) rest(100); // without a route it hears the bell as soon as it has a core
        else n--;
    }
}

// Those that hold something: 1: they still run what they ran then; 0: one of them has begun or ended something; -1: none runs anything.
static i64 same_runs(const i64 *runs) {
    i64 r = -1;
    for (i64 i = 0; i < workers_n; i++) {
        if (i == worker_me || !holds(i)) continue;
        i64 now = GET(words[i].runs);
        if (now != runs[i]) return 0;
        if (now & 1) r = 1;
    }
    return r;
}

static bool ask_others(u64 enough) {
    static i64 patient; // from this moment on
    if (!workers_n || giving || main_first()) return false;
    count_all(0);
    if (enough && (rt_held <= enough || rt_held - others > enough)) return !worker_me && rt_held <= enough; // there is, or it would not help
    i64 runs[WORKERS_MOST], from = rt_now(), end = from + (from < patient ? 10000000 : 100000000);
    if (!worker_me && from >= patient) SET_ALL(words[0].asks, true); // in vain nobody need give way
    ask_all(enough, from, end, runs);
    // All have given what they could, but some are in a route again and hold what that one needs. Main asks again when one of them has ended.
    for (i64 r; !worker_me && enough && rt_held > enough && rt_now() < end && (r = same_runs(runs)) >= 0;)
        if (r) rest(100), count_all(0);
        else ask_all(enough, from, end, runs);
    if (!worker_me) SET_ALL(words[0].asks, false);
#ifdef ZEPTO_RUNTIME_TESTS
    stood += !worker_me && rt_now() - from > 50000000;
#endif
    if (rt_held <= enough) return !worker_me;
    // Or main could stand still for each request that is refused. A short wait must not shorten the time that a long one has set.
    if (from >= patient) patient = rt_now() + 10 * (rt_now() - from);
    return false;
}

static void look_at_others(u64 more) {
    if (workers_n) count_all(more);
}

static void give(void) {
    giving = true;
    rt_make_room();
    giving = false;
    look_at_others(0);
}

void memory_next(void) {
    i64 no = GET(words[0].asked);
    if (GET(words[worker_me].gave) >= no) return;
    give();
    gave(no);
}

void memory_rung(void) {
    u8 b[64];
    while (sys_call(207, 29, workers_bell(), (i64)b, sizeof b, rt_os == 0 ? 0x40 : 0x80, 0, 0) > 0) {} // recvfrom, MSG_DONTWAIT
    memory_next();
}

void workers_run(bool on) {
    i64 was = GET(words[worker_me].runs);
    SET(words[worker_me].runs, on ? (was | 1) + 2 : was & ~(i64)1);
}

void memory_turn(bool rests) {
    static u64 made; // when it rested last
    look_at_others(0);
    if (!worker_me) return;
#ifdef ZEPTO_RUNTIME_TESTS
    static i64 keeps;
    if (!keeps) keeps = test_switch(S("ZEPTO_TEST_KEEP")) ? 1 : -1;
    if (keeps > 0) return; // a reader gives back only what main asks for
#endif
    if (rests ? rt_made() == made : rt_held <= rt_limit_grow || rt_since_gc() < rt_limit / 256) return;
    give();
    made = rt_made();
}

// --- a message with a descriptor ---

typedef struct MsgHdr { // of both systems: what is shorter on macOS has zeros behind it
    void *name;
    u64 namelen;
    void *iov;
    u64 iovlen;
    void *control;
    u64 controllen;
    i64 flags;
} MsgHdr;
typedef struct Rights { // one descriptor
    u64 w[3];
} Rights;

static u64 rights(Rights *r, i64 fd) { // gives how long it is
    i32 *w = (i32 *)r;
    *r = (Rights){{0, 0, 0}};
    if (rt_os == 0) return w[0] = 20, w[2] = 1, w[3] = 1, w[4] = (i32)fd, 24; // the length has 8 bytes; SOL_SOCKET, SCM_RIGHTS
    return w[0] = 16, w[1] = 0xffff, w[2] = 1, w[3] = (i32)fd, 16;
}

static i64 send_some(i64 s, const u8 *a, i64 an, const u8 *b, i64 bn, i64 fd) {
    u64 iov[4] = {(u64)a, (u64)an, (u64)b, (u64)bn};
    Rights r;
    MsgHdr m = {0, 0, iov, bn ? 2 : 1, 0, 0, 0};
    if (fd >= 0) m.control = &r, m.controllen = rights(&r, fd);
    i64 n;
    do n = sys_call(211, 28, s, (i64)&m, rt_os == 0 ? 0x4000 : 0, 0, 0, 0); // sendmsg, MSG_NOSIGNAL
    while (n == -E_INTR);
    return n;
}

enum { NO_FD = -1, LOST_FD = -2 }; // lost: one came, but this process may not have another one. macOS says so and gives the bytes the next time
static i64 receive_some(i64 s, u8 *p, i64 n, i64 *fd) { // at most one descriptor comes: the system gives no more than that of one message
    u64 iov[2] = {(u64)p, (u64)n};
    Rights r[2] = {0};
    MsgHdr m = {0, 0, iov, 1, r, sizeof r, 0};
    *fd = NO_FD;
    i64 got;
    do got = sys_call(212, 27, s, (i64)&m, rt_os == 0 ? 0x40000000 : 0, 0, 0, 0); // recvmsg, MSG_CMSG_CLOEXEC
    while (got == -E_INTR);
    i32 *w = (i32 *)r;
    if (got > 0 && (rt_os == 0 ? m.controllen >= 20 && w[3] == 1 : (u32)m.controllen >= 16 && w[2] == 1)) *fd = w[rt_os == 0 ? 4 : 3];
    if (*fd >= 0 && rt_os != 0) sys_darwin(92, *fd, 2, 1, 0, 0, 0); // FD_CLOEXEC
    if (rt_os == 0 ? got > 0 && *fd < 0 && m.flags & 8 : got == -24 || got == -23) *fd = LOST_FD; // MSG_CTRUNC; EMFILE, ENFILE
    return got;
}

static bool would_wait(i64 e) { return e == (rt_os == 0 ? -11 : -35); } // EAGAIN

// Nothing goes out now, but the other side is there: also no memory in the system, or (Linux) too many descriptors on their way. macOS says that the
// message is too long when the socket is so full that not even the descriptor fits in.
static bool must_wait(i64 e) { return would_wait(e) || e == -12 || (rt_os == 0 ? e == -105 || e == -109 : e == -55 || e == -40); }

static void never_wait(i64 fd) {
    i64 fl = sys_call(25, 92, fd, 3, 0, 0, 0, 0);                            // fcntl(F_GETFL)
    sys_call(25, 92, fd, 4, fl | (rt_os == 0 ? 0x800 : 4), 0, 0, 0); // F_SETFL, O_NONBLOCK
}

// --- the other side of a socket ---

typedef struct Out { // a message that has not gone out whole
    struct Out *next;
    i64 fd, at;
    Buf b;
} Out;

typedef struct Fds { // first in, first out
    i64 *p, n, cap;
} Fds;

typedef struct Peer {
    i64 fd;
    Out *first, *last;
    Fds sent;    // macOS loses a descriptor on its way when the sender closes it, so it stays open until the other side has it
    Fds arrived; // their messages have not been taken yet
    Buf in;
    i64 at;
} Peer;

static Peer *peers;
static u8 *read_here;
enum { READ_ONCE = 1 << 16 };

static void fds_add(Fds *f, i64 fd) {
    if (f->n == f->cap) {
        i64 *p = rt_alloc(8 * (u64)(f->cap ? 2 * f->cap : 16), ATOMIC);
        if (f->n) memcpy(p, f->p, 8 * (u64)f->n);
        f->p = p, f->cap = f->cap ? 2 * f->cap : 16;
    }
    f->p[f->n++] = fd;
}
static i64 fds_take(Fds *f) {
    if (!f->n) return -1;
    i64 fd = f->p[0];
    memmove(f->p, f->p + 1, 8 * (u64)--f->n);
    return fd;
}
static void fds_close(Fds *f) {
    for (i64 i = 0; i < f->n; i++)
        if (f->p[i] >= 0) sys_close(f->p[i]);
    f->n = 0;
}

static void peers_make(i64 n) {
    peers = rt_alloc(sizeof(Peer) * (u64)n, SCAN);
    for (i64 i = 0; i < n; i++) peers[i].fd = -1;
}

i64 peer_fd(i64 i) { return peers[i].fd; }

static void peer_at(i64 i, i64 fd) {
    never_wait(fd);
    peers[i].fd = fd;
}

static i64 given[WORKERS_MOST]; // how many connections main has given to each: what has not come yet is in no other number
static i64 long_one[WORKERS_MOST]; // the number of the last one whose request takes long

void workers_came(i64 conns) {
    workers_count(conns); // before it
    SET_ALL(words[worker_me].came, GET(words[worker_me].came) + 1);
}

void peer_new(i64 i, i64 fd) {
    peer_gone(i), peer_at(i, fd);
    given[i] = GET(words[i].came), long_one[i] = 0; // the one before may have died before it had all
    peer_send(i, &(Msg){.kind = MSG_HELLO}, -1, 0);
}

void peer_gone(i64 i) {
    Peer *q = &peers[i];
    if (!i && !worker_me) jproc_ends(0, 0); // main: the template ends or has ended, and later somebody else may have its number
    if (q->fd >= 0) sys_close(q->fd);
    for (Out *o = q->first; o; o = o->next)
        if (o->fd >= 0) sys_close(o->fd);
    fds_close(&q->sent), fds_close(&q->arrived);
    *q = (Peer){.fd = -1};
}

static i64 has_gone(Peer *q, i64 fd) { // with the first bytes of its message, and by them the other side knows it: not when the last ones have gone. Gives -1
    bool was = rt_reserve(true);
    if (fd >= 0 && rt_os == 0) sys_close(fd);
    else if (fd >= 0) fds_add(&q->sent, fd);
    rt_reserve(was);
    return -1;
}

void peer_send(i64 i, const Msg *m, i64 fd, const u8 *p) {
    Peer *q = &peers[i];
    i64 all = (i64)sizeof *m + m->n, n = 0;
    if (m->kind == MSG_CONN) given[i]++;
    if (q->fd >= 0 && !q->first) n = send_some(q->fd, (const u8 *)m, sizeof *m, p, m->n, fd);
    if (n > 0) fd = has_gone(q, fd);
    if (n == all) return;
    if (q->fd < 0 || (n < 0 && !must_wait(n))) { // nobody is there: peer_read will say so
        if (fd >= 0) sys_close(fd);
        return;
    }
    if (n < 0) n = 0;
    bool was = rt_reserve(true); // without it both sides would lose more than a request
    Out *o = rt_alloc(sizeof(Out), SCAN);
    o->fd = fd, o->at = n;
    buf_add(&o->b, (const u8 *)m, sizeof *m), buf_add(&o->b, p, m->n);
    rt_reserve(was);
    if (q->last) q->last->next = o;
    else q->first = o;
    q->last = o;
}

bool peer_waits(i64 i) { return peers[i].first != 0; }
bool peer_has_all(i64 i) { return peers[i].fd < 0 || (!peers[i].first && !peers[i].sent.n); }

void peer_flush(i64 i) {
    Peer *q = &peers[i];
    for (Out *o; (o = q->first);) {
        i64 n = send_some(q->fd, o->b.p + o->at, o->b.n - o->at, 0, 0, o->fd);
        if (n < 0) {
            if (!must_wait(n)) { // peer_read will say so
                if (o->fd >= 0) sys_close(o->fd);
                q->first = o->next;
                if (!q->first) q->last = 0;
                continue;
            }
            return;
        }
        o->fd = has_gone(q, o->fd);
        if ((o->at += n) < o->b.n) continue;
        if (!(q->first = o->next)) q->last = 0;
    }
}

bool peer_read(i64 i) {
    Peer *q = &peers[i];
    if (!read_here && !(read_here = sys_mmap(READ_ONCE))) failc("out of memory");
    i64 got, fd, took = 0;
    bool was = rt_reserve(true);
    while ((got = receive_some(q->fd, read_here, READ_ONCE, &fd)) > 0 || fd == LOST_FD) {
        if (fd != NO_FD) fds_add(&q->arrived, fd), took++; // a lost one has its place, too, or the next message would get the descriptor of another one
        if (got < 0) continue;
        if (q->at == q->in.n) q->at = q->in.n = 0;
        buf_add(&q->in, read_here, got);
        if (q->in.n - q->at >= 1 << 20) break; // the rest in the next turn
    }
    rt_reserve(was);
    if (took && rt_os != 0) peer_send(i, &(Msg){.kind = MSG_TOOK, .who = took}, -1, 0);
    return got > 0 || would_wait(got);
}

bool peer_next(i64 i, Msg *m, i64 *fd, const u8 **p) {
    Peer *q = &peers[i];
    while (q->in.n - q->at >= (i64)sizeof *m) {
        memcpy(m, q->in.p + q->at, sizeof *m);
        if (q->in.n - q->at < (i64)sizeof *m + m->n) return false;
        *p = q->in.p + q->at + sizeof *m;
        q->at += (i64)sizeof *m + m->n;
        if (m->kind == MSG_TOOK) {
            for (i64 k = 0; k < m->who; k++) {
                i64 done = fds_take(&q->sent);
                if (done >= 0) sys_close(done);
            }
            continue;
        }
        *fd = m->kind == MSG_CONN || m->kind == MSG_READER ? fds_take(&q->arrived) : -1;
        return true;
    }
    return false;
}

void reader_gone(i64 i) {
    view_reader_gone(i);
    SET(words[i].conns, 1 << 30); // nobody waits for this one to accept
    SET(words[i].held, 0);
}

void reader_alone(i64 i) {
    if (peers[i].fd < 0) reader_gone(i), jproc_ends(i, 0);
}

i64 workers_reader(bool is_long) {
    i64 best = 0, least = 0;
    for (i64 i = 1; i < workers_n; i++) {
        if (peers[i].fd < 0 || peers[i].first) continue;
        i64 came = GET_ALL(words[i].came), come = given[i] - came, has = weight(i) + come;
        bool runs = GET(words[i].runs) & 1 || (came < long_one[i] && long_one[i] <= given[i]); // or that connection has ended before it went
        if (runs && !is_long) continue; // it could wait there for long, and main is free
        if (come || runs) has += (i64)1 << 32;
        if (!best || has < least) best = i, least = has;
    }
    if (best && is_long) long_one[best] = given[best] + 1;
    return best;
}

typedef struct Poll {
    i32 fd;
    u16 events, revents;
} Poll;

static i64 wait_for(Poll *f, i64 n, i64 ns) { // ns < 0: as long as it takes
    i64 ts[2] = {ns / 1000000000, ns % 1000000000};
    if (rt_os == 0) return sys_linux(73, (i64)f, n, ns < 0 ? 0 : (i64)ts, 0, 8, 0); // ppoll
    return sys_darwin(230, (i64)f, n, ns < 0 ? -1 : (ns + 999999) / 1000000, 0, 0, 0);
}

void workers_hello(void) {
    Msg m;
    i64 fd;
    for (const u8 *p; !peer_next(0, &m, &fd, &p);) { // the first one that comes is it
        Poll f = {(i32)peers[0].fd, 1, 0};
        wait_for(&f, 1, -1);
        if (!peer_read(0) && peers[0].at == peers[0].in.n) sys_exit(0); // main has ended
    }
}

// --- the template ---

typedef struct Seat {
    i64 pid;
    i64 life; // a socket whose other end the reader has: it closes when the reader ends, however that happens
    i64 born, next; // not to be forked again before this time
    i64 quick; // how many in this place, one after the other, ended within a second
} Seat;
static Seat slots[WORKERS_MOST];
static Fds ends; // main's ends of the sockets to the readers, until main has them (macOS)

static void close_(i64 *fd) {
    if (*fd >= 0) sys_close(*fd);
    *fd = -1;
}

static bool no_reader(void) {
    static bool said;
    if (!said) rt_err_str(S("the system refuses the memory or the descriptors for another reader process: tried again every 0.1 s\n"));
    said = true;
    return false;
}

static bool fork_reader(i64 i, i64 main_fd) { // true in the reader
    i32 pair[2], life[2];
    Seat *s = &slots[i];
    s->next = rt_now() + 100000000; // if something fails here
    if (!two_sockets(pair)) return no_reader();
    if (!two_sockets(life)) return sys_close(pair[0]), sys_close(pair[1]), no_reader();
    i64 pid = rt_fork();
    if (pid == 0) {
        for (i64 k = 0; k < workers_n; k++) close_(&slots[k].life);
        fds_close(&ends), sys_close(main_fd), sys_close(pair[0]), sys_close(life[0]);
        jproc_let_go(); // the lines on their way to the file: nothing that goes wrong in a route may touch them
        worker_me = i;
        rt_held = others = 0;
        rt_others = look_at_others, rt_ask = ask_others;
        workers_run(false), workers_count(0); // the one before may have died in a route
        peers_make(1), peer_at(0, pair[1]);
        return true;
    }
    sys_close(pair[1]), sys_close(life[1]);
    if (pid < 0) return sys_close(pair[0]), sys_close(life[0]), no_reader();
    s->pid = pid, s->life = life[0], s->born = rt_now();
    SET(words[i].pid, pid), jproc_ends(i, pid); // before the message
    Msg m = {.kind = MSG_READER, .who = i};
    send_some(main_fd, (const u8 *)&m, sizeof m, 0, 0, pair[0]); // a small one into an empty socket: it goes as a whole
    if (rt_os == 0) sys_close(pair[0]);
    else fds_add(&ends, pair[0]);
    return false;
}

static void reader_ended(i64 i, bool stops) {
    i64 st = 0, now = rt_now();
    Seat *s = &slots[i];
    jproc_ends(i, 0); // before anybody else can have its number
    while (sys_call(260, 7, s->pid, (i64)&st, 0, 0, 0, 0) == -E_INTR) {} // wait4
    close_(&s->life);
    s->pid = 0;
    reader_gone(i);
    if (stops) return;
    s->quick = now - s->born < 1000000000 ? s->quick + 1 : 0;
    s->next = now + (s->quick < 3 ? 0 : s->quick < 6 ? 100000000 : 1000000000); // or a fault at the start would keep a core busy
    st &= 0xffff;
    if (st & 127) rt_err_str(rt_sprintf("a reader process was ended by signal %d: its connections are broken, and another one takes its place\n", st & 127));
    else if (st) rt_err_str(rt_sprintf("a reader process ended with exit code %d: its connections are broken, and another one takes its place\n", st >> 8));
}

static void template_runs(i64 main_fd) { // returns in the readers
    bool stops = false;
    for (i64 i = 0; i < workers_n; i++) slots[i] = (Seat){.life = -1};
    for (;;) {
        i64 now = rt_now(), until = 0, alive = 0;
        for (i64 i = 1; i < workers_n; i++) {
            if (!slots[i].pid && !stops && now >= slots[i].next && fork_reader(i, main_fd)) return;
            if (slots[i].pid) alive++;
            else if (!stops && (!until || slots[i].next < until)) until = slots[i].next;
        }
        if (stops && !alive) sys_exit(0);
        Poll f[WORKERS_MOST];
        f[0] = (Poll){(i32)main_fd, 1, 0};
        for (i64 i = 1; i < workers_n; i++) f[i] = (Poll){(i32)slots[i].life, 1, 0}; // -1 is skipped
        if (wait_for(f, workers_n, until ? (until > now ? until - now : 0) : -1) <= 0) continue;
        if (f[0].revents) { // first of all: when main has ended, readers end too, and that is nothing for the log
            Msg m;
            i64 none, got = receive_some(main_fd, (u8 *)&m, sizeof m, &none);
            if (got <= 0) { // a reader in a long route would keep the port, and the next program could not listen
                for (i64 i = 1; i < workers_n; i++)
                    kill_it(slots[i].pid), jproc_ends(i, 0);
                sys_exit(0);
            }
            if (m.kind == MSG_STOP) stops = true;
            for (i64 k = 0; m.kind == MSG_TOOK && k < m.who; k++) sys_close(fds_take(&ends));
        }
        for (i64 i = 1; i < workers_n; i++)
            if (f[i].revents && slots[i].pid) {
                stops |= GET_ALL(words[0].stops); // a reader may be faster than the message to this process
                reader_ended(i, stops);
            }
    }
}

// --- main ---

void workers_start(void (*child)(void)) {
    workers_n = worker_me = template_pid = 0;
    i64 n = workers_wanted();
    i32 s[2];
    rt_others = 0, rt_ask = 0;
    if (n < 2) return;
    i64 m = rt_os == 0 ? sys_linux(222, 0, (i64)sizeof(Words) * n, 3, 0x21, -1, 0) : sys_darwin(197, 0, (i64)sizeof(Words) * n, 3, 0x1001, -1, 0);
    bool ok = (m >= 0 || m <= -4096) && two_sockets(s);
    for (i64 i = 0; ok && i < n; i++) {
        i32 b[2];
        ok = two_sockets(b), bells[i][0] = b[0], bells[i][1] = b[1], never_wait(b[1]); // somebody in a long route does not listen
    }
    if (!ok) fail(S("the system refuses the memory or the descriptors for several workers"));
    words = (Words *)m, least = INT64_MAX, most = INT64_MIN;
    SET(words[0].told, INT64_MAX);
    hash_seed(); // all must find the same places in the shared trees
    workers_n = n, others = 0;
    rt_others = look_at_others, rt_ask = ask_others;
    signal_does(rt_os == 0 ? 17 : 20, 0); // SIGCHLD: who starts the program may have it ignored, and then nobody could say how a reader ended
    i64 pid = rt_fork();
    if (pid < 0) fail(rt_sprintf("the system refuses another process: %s", rt_errno_text(-pid)));
    if (pid == 0) {
        sys_close(s[0]);
        // They end with main and not before: what stops main (also Ctrl-C in a terminal) is not for them.
        signal_does(1, 1), signal_does(2, 1), signal_does(3, 1), signal_does(15, 1);
        child();
        rt_others = 0, rt_ask = 0; // it holds next to nothing, and speaks for nobody
        rt_shrink = 0; // only main changes the shared memory
        rt_make_room(); // what reading the data has left behind would go into every reader
        template_runs(s[1]);
        return;
    }
    sys_close(s[1]);
    template_pid = pid;
    peers_make(n), peer_at(0, s[0]);
    jproc_ends(0, pid); // it ends with main itself, but not while somebody has stopped it
}

void rest_a_moment(void) { rest(20000); }

static void rest(i64 us) {
    i64 t[2] = {0, rt_os == 0 ? us * 1000 : us};
    if (rt_os == 0) sys_linux(101, (i64)t, 0, 0, 0, 0, 0); // nanosleep
    else sys_darwin(93, 0, 0, 0, 0, (i64)t, 0);            // select
}

void workers_stop(void) {
    if (workers_n) SET_ALL(words[0].stops, true);
    for (i64 i = 0; i < workers_n; i++)
        if (peers[i].fd >= 0) peer_send(i, &(Msg){.kind = MSG_STOP}, -1, 0);
}

bool workers_left(void) {
    for (i64 i = 0; i < workers_n; i++)
        if (peers[i].fd >= 0) return true;
    return false;
}

static void until_ended(i64 fd) { // until the process on the other side has. Nobody wants what it has still sent
    u8 b[256];
    for (i64 now, none, got, end = rt_now() + 1000000000; (now = rt_now()) < end;) {
        got = receive_some(fd, b, sizeof b, &none);
        if (none >= 0) sys_close(none);
        if (got > 0 || none == LOST_FD) continue;
        if (!would_wait(got)) return;
        Poll f = {(i32)fd, 1, 0};
        wait_for(&f, 1, end - now);
    }
}

#ifdef ZEPTO_RUNTIME_TESTS
extern i64 loops_most; // table.c
#endif
void workers_end(void) {
    i64 st, got, until = rt_now() + 1000000000;
    peer_gone(0); // the template ends now, and before that it ends the readers that are left
    while (!(got = sys_call(260, 7, template_pid, (i64)&st, 1, 0, 0, 0)) || got == -E_INTR) { // wait4, WNOHANG
        if (rt_now() > until) kill_it(template_pid), until = INT64_MAX; // somebody has stopped it
        rest(200);
    }
    for (i64 i = 1; i < workers_n; i++) {
        if (peers[i].fd >= 0 && peer_read(i)) {
            kill_it(GET(words[i].pid)); // the template has been killed itself. The reader is there, so its number is still its own
            until_ended(peers[i].fd); // or it could still have the port
        }
        peer_gone(i), jproc_ends(i, 0);
    }
    for (i64 i = 0; i < workers_n; i++) sys_close(bells[i][0]), sys_close(bells[i][1]);
#ifdef ZEPTO_RUNTIME_TESTS
    if (test_switch(S("ZEPTO_TEST_COUNTS"))) rt_err_str(rt_sprintf("main has stood still %d times for memory\n", stood));
    if (test_switch(S("ZEPTO_TEST_COUNTS"))) rt_err_str(rt_sprintf("at most %d loops over a table at a time\n", loops_most));
    if (test_switch(S("ZEPTO_TEST_COUNTS"))) rt_err_str(rt_sprintf("the tables: %d KB, and %d KB from the system\n", (i64)shared_used() >> 10, (i64)shared_held() >> 10));
    if (test_switch(S("ZEPTO_TEST_COUNTS")))
        for (i64 i = 0; i < workers_n; i++) rt_err_str(rt_sprintf("process %d: answered %d, passed on %d, left %d, held %d KB at most\n", i, words[i].did[DID_ANSWER], words[i].did[DID_PASS], words[i].did[DID_LEAVE], (i64)(words[i].most >> 10)));
#endif
    sys_munmap(words, sizeof(Words) * (u64)workers_n);
    words = 0, workers_n = template_pid = 0;
    rt_others = 0, rt_ask = 0, rt_held -= others, others = 0;
}
