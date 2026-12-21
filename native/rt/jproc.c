// The journal process. The server is one thread: while it calls fsync itself, nobody is served. With ZEPTO_WORKERS=1 it forks
// this process, which does the writing, and an answer waits for its line and not for the disk.
//
//     server:   jproc_put copies a line into the ring; jproc_go, at the end of a turn, moves `put` behind it
//     process:  writes ring[done .. put) to the file at these places, fsync, moves `done`; one fsync covers all that is there
//     server:   jproc_done sees `done` and sends the answers that waited for it
//
// Places in the ring are places in the file (modulo RING), so a line keeps its place whoever writes it, and writing it twice
// does no harm. That is what makes the end of the process simple: the server writes ring[done .. put) itself and goes on alone.
//
// What the two share is in Shared, and all of it follows two steps, each with a model whose interleavings are all explored
// (tests/workers/steps.py):
//   hand-over  one side writes data, then a counter with release; the other reads the counter with acquire, then the data
//   bell       who has nothing to do says so (asleep), looks once more, and sleeps at its socket; who has news stores it, then
//              looks at asleep, and writes a byte. Both orders are sequentially consistent, so one of the two sees the other
//
// Room on the disk is reserved by the server before it takes a line. So a full disk fails the one route that found it full, as
// before, and not all that wait. Where nothing can be reserved the server writes the line itself, and only fsync is left to
// the process.
#include "jproc.h"
#include "files.h"

#define RING (1 << 20)
#define TURNS 64

typedef struct Shared {
    __attribute__((aligned(128))) i64 put; // the server: the lines before this place are taken
    i64 direct;                            // before this place the server has written itself
    i64 opened;                            // the number of the file, from 1
    i64 start;                             // where its first line comes
    __attribute__((aligned(128))) i64 done; // the process: everything before this place is on the disk
    i64 ready;                              // the number of the file that it has open
    i64 error, sync;                        // why it has stopped; it waits for another file then
    __attribute__((aligned(128))) i64 server_asleep;
    __attribute__((aligned(128))) i64 process_asleep;
    char path[8192];
    __attribute__((aligned(128))) u8 ring[RING];
} Shared;

static Shared *J;

static struct {
    i64 pid;       // 0: no process
    i64 bell;      // a socket to the process; in the process, one to the server
    i64 fd;        // the file, as the server has it open
    i64 at;        // where the next line comes; J->put is moved there by jproc_go
    i64 reserved;  // the disk has room up to here
    i64 chunk;     // so much is reserved next time; 0: this file system cannot
    i64 limit;     // ulimit -f
    i64 dead_error; // when the server had to do the rest itself
    bool dead_sync;
    i64 nturns, first; // batches on their way: the end of the last line of each, and its number
    struct {
        i64 end, no;
    } turn[TURNS];
    i64 last_no; // the last line that is on the disk
    i64 last_end;
} P;

i64 net_send(i64 fd, const u8 *p, i64 n); // dns.c: without SIGPIPE
void rt_err_str(Str *s);

static i64 get(i64 *p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
static void set(i64 *p, i64 v) { __atomic_store_n(p, v, __ATOMIC_RELEASE); }

// --- the bell ---

static void ring_bell(i64 *asleep) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    if (!__atomic_load_n(asleep, __ATOMIC_RELAXED)) return;
    set(asleep, 0); // only one side rings, and a byte follows each time, so no sleep is forgotten
    net_send(P.bell, (const u8 *)"", 1);
}

static void lie_down(i64 *asleep) { // what follows must look for news once more
    __atomic_store_n(asleep, 1, __ATOMIC_SEQ_CST);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
}

// --- the process ---

// ring[from .. to) into the file, at these places.
static i64 write_out(i64 fd, i64 from, i64 to) {
    while (from < to) {
        i64 at = from % RING, n = to - from < RING - at ? to - from : RING - at;
        i64 w = sys_call(68, 154, fd, (i64)(J->ring + at), n, from, 0, 0); // pwrite
        if (w == -E_INTR) continue;
        if (w <= 0) return w < 0 ? w : -5; // EIO
        from += w;
    }
    return 0;
}

static i64 later(i64 a, i64 b) { return a > b ? a : b; }

static _Noreturn void process(void) {
    i64 fd = -1, done = 0, error = 0, file = 0;
    for (;;) {
        // `put` first: jproc_open moves it after `opened`, so a place in the new file is never taken for one in the old
        i64 put = get(&J->put), opened = get(&J->opened);
        if (opened != file) {
            if (fd >= 0) sys_close(fd);
            fd = sys_open(J->path, oflags(L_RDWR | L_CLOEXEC, D_RDWR | D_CLOEXEC), 0);
            file = opened, done = J->start, error = fd < 0 ? fd : 0;
            J->sync = 0, set(&J->error, error), set(&J->done, done), set(&J->ready, file);
            if (error) ring_bell(&J->server_asleep);
            continue;
        }
        if (put > done && !error) {
            error = write_out(fd, later(done, J->direct), put);
            if (!error && (error = journal_sync_fd(fd))) J->sync = 1;
            if (error) set(&J->error, error);
            else set(&J->done, done = put);
            ring_bell(&J->server_asleep);
            continue;
        }
        lie_down(&J->process_asleep);
        if (get(&J->opened) == file && (error || get(&J->put) <= done)) {
            u8 b[64];
            i64 n = sys_read(P.bell, b, sizeof b);
            if (n <= 0 && n != -E_INTR) sys_exit(0); // the server has ended
        }
        set(&J->process_asleep, 0);
    }
}

// --- the server ---

static bool two_sockets(i32 *s) { // socketpair(AF_UNIX, SOCK_STREAM)
    if (sys_call(199, 135, 1, rt_os == 0 ? 1 | L_CLOEXEC : 1, 0, (i64)s, 0, 0) < 0) return false;
    for (i64 i = 0, one = 1; i < 2 && rt_os != 0; i++) {
        sys_darwin(92, s[i], 2, 1, 0, 0, 0);                         // FD_CLOEXEC
        sys_darwin(105, s[i], 0xffff, 0x1022, (i64)&one, 4, 0); // SO_NOSIGPIPE
    }
    return true;
}

static void ignore_signal(i64 sig) {
    u64 act[4] = {1, 0, 0, 0}; // SIG_IGN
    if (rt_os == 0) sys_linux(134, sig, (i64)act, 0, 8, 0, 0);
    else sys_darwin(46, sig, (i64)act, 0, 0, 0, 0);
}

Str *env_(Str *name);

bool jproc_start(void) {
    Str *v = env_(S("ZEPTO_WORKERS"));
    P.pid = 0;
    if (!v || v->len > 4) return false;
    i64 n = 0;
    for (i64 i = 0; i < v->len; i++) {
        if (v->p[i] < '0' || v->p[i] > '9') return false;
        n = n * 10 + v->p[i] - '0';
    }
    if (n == 0) return false;
    i64 m = rt_os == 0 ? sys_linux(222, 0, sizeof(Shared), 3, 0x21, -1, 0) : sys_darwin(197, 0, sizeof(Shared), 3, 0x1001, -1, 0);
    if (m < 0 && m > -4096) return false;
    J = (Shared *)m;
    i32 s[2]; // of the server, of the process
    if (!two_sockets(s)) return false;
    i64 pid, child = 0;
    if (rt_os == 0) child = (pid = sys_linux(220, 17, 0, 0, 0, 0, 0)) == 0; // clone(SIGCHLD): fork
    else pid = sys_darwin_pair(2, 0, 0, 0, &child);
    if (pid < 0) return sys_close(s[0]), sys_close(s[1]), false;
    if (child) {
        for (i64 fd = 0; fd < 3; fd++) sys_close(fd); // who reads the output of the server must see its end
        sys_close(s[0]);
        // It ends with the server and not before: what stops the server (also Ctrl-C in a terminal) is not for the process.
        ignore_signal(1), ignore_signal(2), ignore_signal(3), ignore_signal(15);
        P.bell = s[1];
        process();
    }
    sys_close(s[1]);
    P.pid = pid, P.bell = s[0];
    return true;
}

static i64 file_limit(void) {
    u64 r[2] = {0, 0};
    i64 e = rt_os == 0 ? sys_linux(261, 0, 1, 0, (i64)r, 0, 0) : sys_darwin(194, 1 | 0x1000, (i64)r, 0, 0, 0, 0);
    return e < 0 || r[0] >> 63 ? INT64_MAX : (i64)r[0];
}

void jproc_open(Str *path, i64 fd, i64 size) {
    if (!P.pid) return;
    const char *p = cpath(path);
    i64 n = 0;
    while (p[n]) n++;
    if (n >= (i64)sizeof J->path) return jproc_stop();
    memcpy(J->path, p, n + 1);
    P.fd = fd, P.at = P.reserved = P.last_end = size, P.chunk = 1 << 16, P.limit = file_limit();
    P.nturns = P.first = P.dead_error = 0;
    J->start = J->direct = size;
    set(&J->opened, J->opened + 1);
    set(&J->put, size);
    ring_bell(&J->process_asleep);
}

static bool answered(void) { return get(&J->ready) == J->opened; } // else done and error are about the file before
static bool failed(void) { return answered() && get(&J->error); }
static i64 on_disk(void) { return answered() ? get(&J->done) : J->start; }

i64 jproc_fd(void) { return P.pid ? P.bell : -1; }

// The process has died (kill -9, no memory). What it has not confirmed is still in the ring.
static void take_over(void) {
    i64 st;
    while (sys_call(260, 7, P.pid, (i64)&st, 0, 0, 0, 0) == -E_INTR) {} // wait4: from here on it writes nothing more
    bool lost = failed();
    P.pid = 0;
    sys_close(P.bell);
    rt_err_str(S("the journal process has ended: the service writes its data itself from here on\n"));
    if (!J->opened) return;
    if (lost) P.dead_error = J->error, P.dead_sync = J->sync;
    i64 done = on_disk(), put = P.at; // also what jproc_go has not passed on yet
    if (lost || put == done) return;
    i64 e = write_out(P.fd, later(done, J->direct), put);
    P.dead_error = e ? e : journal_sync_fd(P.fd), P.dead_sync = !e && P.dead_error;
    if (!P.dead_error) J->done = put, J->ready = J->opened;
}

void jproc_news(void) {
    u8 b[64];
    if (!P.pid) return;
    i64 n = sys_read(P.bell, b, sizeof b);
    if (n <= 0 && n != -E_INTR) take_over();
}

bool jproc_rest(void) {
    if (!P.pid || !P.nturns) return false;
    lie_down(&J->server_asleep);
    if (!failed() && on_disk() < P.turn[P.first].end) return true;
    set(&J->server_asleep, 0);
    return false;
}

// Waits until the disk holds everything before this place, or something has failed, or the process has died.
static void wait_for(i64 place) {
    while (P.pid && !failed() && on_disk() < place) {
        lie_down(&J->server_asleep);
        if (!failed() && on_disk() < place) jproc_news(); // sleeps until a byte comes
        set(&J->server_asleep, 0);
    }
}

// Room on the disk up to this place. The file keeps its length, only its blocks are there already.
static i64 reserve(i64 end) {
    if (end > P.limit) return -27; // EFBIG
    while (P.reserved < end) {
        i64 n = later(P.chunk, end - P.reserved), r;
        if (rt_os == 0) r = sys_linux(47, P.fd, 1, P.reserved, n, 0, 0); // fallocate(FALLOC_FL_KEEP_SIZE)
        else {
            struct {
                u32 flags;
                i32 mode;
                i64 offset, length, got;
            } s = {4, 3, 0, n, 0}; // F_ALLOCATEALL, F_PEOFPOSMODE: behind what is there
            r = sys_darwin(92, P.fd, 42, (i64)&s, 0, 0, 0); // F_PREALLOCATE
        }
        if (r == -E_INTR) continue;
        if (r < 0) return r;
        P.reserved += n;
        if (P.chunk < 1 << 20) P.chunk *= 2;
    }
    return 0;
}

i64 write_fully(i64 fd, const u8 *p, i64 n);

static void publish(void) {
    set(&J->put, P.at);
    ring_bell(&J->process_asleep);
}

// Whether lines can still go this way, now that the server has waited: 0, or what jproc_put answers.
static i64 state(void) { return P.dead_error || (P.pid && failed()) ? E_LOST : P.pid ? 0 : E_GONE; }

i64 jproc_put(const u8 *p, i64 n) {
    i64 r = P.pid && !J->opened ? E_GONE : state();
    if (r) return r;
    if (n <= RING && reserve(P.at + n) == 0) {
        if (P.at + n - on_disk() > RING) {
            publish(); // the disk is slower than the server: wait for room in the ring
            wait_for(P.at + n - RING);
            if ((r = state())) return r;
        }
        for (i64 at = P.at; n;) {
            i64 k = at % RING, m = n < RING - k ? n : RING - k;
            memcpy(J->ring + k, p, m);
            p += m, at += m, n -= m, P.at = at;
        }
        return 0;
    }
    // The server writes the line itself, as it does without the process, and learns at once what is wrong. Nothing before it
    // may be missing in the file then.
    publish();
    wait_for(P.at);
    if ((r = state())) return r;
    r = sys_call(62, 199, P.fd, P.at, 0, 0, 0, 0); // lseek
    if (r >= 0) r = write_fully(P.fd, p, n);
    if (r < 0) return r;
    P.at += n;
    J->direct = P.at;
    if (P.reserved < P.at) P.reserved = P.at;
    return 0;
}

void jproc_go(i64 no) {
    // If the list is full the lines wait for the next turn. So many turns are on their way only if the disk is slow, and
    // then the lines of several turns share an fsync anyway.
    if (P.nturns == TURNS || P.at == (P.nturns ? P.turn[(P.first + P.nturns - 1) % TURNS].end : P.last_end)) return;
    i64 i = (P.first + P.nturns++) % TURNS;
    P.turn[i].end = P.at, P.turn[i].no = no;
    if (P.pid) publish();
}

i64 jproc_done(i64 *size, i64 *err, bool *sync) {
    i64 done = P.dead_error ? P.last_end : on_disk();
    while (P.nturns && P.turn[P.first].end <= done) {
        P.last_no = P.turn[P.first].no, P.last_end = P.turn[P.first].end;
        P.first = (P.first + 1) % TURNS, P.nturns--;
    }
    *size = P.last_end;
    *err = P.dead_error ? P.dead_error : failed() ? get(&J->error) : 0;
    *sync = P.dead_error ? P.dead_sync : J->sync;
    return P.last_no;
}

void jproc_settle(void) {
    if (!P.pid || !J->opened) return;
    if (J->put != P.at) publish();
    wait_for(P.at);
}

void jproc_leave(void) {
    if (P.pid && J->opened) publish();
}

bool jproc_lost(void) { return state() == E_LOST; }
void jproc_forget(void) { P.nturns = 0, P.at = P.last_end, P.dead_error = 0; }

void jproc_stop(void) {
    if (!P.pid) return;
    i64 st, pid = P.pid;
    P.pid = 0;
    sys_close(P.bell); // it sees that, and ends
    while (sys_call(260, 7, pid, (i64)&st, 0, 0, 0, 0) == -E_INTR) {}
}
