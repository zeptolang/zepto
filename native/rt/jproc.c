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
//   hand-over  one side writes data, then a counter with release; the other reads the counter with acquire, then the data. A
//              counter is a place in the file together with the number of the file (it is written anew now and then), in one
//              word: apart, an old place could be taken for one in the new file
//   bell       who has nothing to do says so (asleep), looks once more, and sleeps at its socket; who has news stores it, then
//              looks at asleep, and writes a byte. Both orders are sequentially consistent, so one of the two sees the other
//
// Room on the disk is reserved by the server before it takes a line. So a full disk fails the one route that found it full, as
// before, and not all that wait. Where nothing can be reserved the server writes the line itself, and only fsync is left to
// the process: `direct` says how far. Before it writes one, the process must be done with all lines in the ring.
#include "jproc.h"
#include "record.h"
#include "files.h"
#include "strings.h"
#include "wait.h"
#include "workers.h"

#define RING (1 << 20)
#define TURNS 64
#define KEPT (256 << 10)

typedef struct Shared {
    __attribute__((aligned(128))) i64 put; // the server: the lines before this place are taken. word()
    i64 direct;                            // everything before this place is in the file: the server has written there itself
    i64 start;                             // where the first line of the file comes
    __attribute__((aligned(128))) i64 done; // the process: everything before this place is on the disk. word()
    i64 error;                              // why it has stopped, with the number of the file; it waits for another file then
    i64 sync;                               // it was the fsync
    __attribute__((aligned(128))) i64 server_asleep;
    __attribute__((aligned(128))) i64 process_asleep;
    i64 ends[WORKERS_MOST];                  // jproc_ends
    char path[8192];
    __attribute__((aligned(128))) u8 ring[RING];
} Shared;

static Shared *J;

static struct {
    i64 pid;       // 0: no process
    i64 bell;      // a socket to the process; in the process, one to the server
    i64 file;      // the number of the file, from 1
    i64 fd;        // the file, as the server has it open
    i64 start;     // J->start
    i64 at;        // where the next line comes; J->put is moved there by jproc_go
    i64 reserved;  // the disk has room up to here
    i64 chunk;     // so much is reserved next time; 0: this file system cannot
    i64 in_ring;   // the end of the last line that went into the ring
    i64 dead_error; // when the server had to do the rest itself
    bool dead_sync;
    i64 nturns, first; // batches on their way: the end of the last line of each, and its number
    struct {
        i64 end, no;
    } turn[TURNS];
    i64 last_no; // the last line that is on the disk
    i64 last_end;
    bool loop; // the loop of the server runs: it passes lines on at the end of each turn (jproc_go)
} P;

// Without the process: the lines of this turn. They are the end of the file already for everybody but the disk, and go there in one write.
static struct {
    u8 *p;
    i64 n;
    bool on;   // the loop is in a turn, at whose end it calls data_sync. Outside of it nobody would write them
    i64 lost;  // why they could not be written, a negative number: data_sync says so to all that wait
    i64 limit; // ulimit -f, as the first of them found it
} kept;

i64 net_send(i64 fd, const u8 *p, i64 n); // dns.c: without SIGPIPE
void rt_err_str(Str *s);

static i64 get(i64 *p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
static void set(i64 *p, i64 v) { __atomic_store_n(p, v, __ATOMIC_RELEASE); }

enum { PLACE = 47 }; // bits of a place in the file: 128 TB
static i64 word(i64 file, i64 place) { return file << PLACE | place; }
static i64 file_of(i64 w) { return w >> PLACE; }
static i64 place_of(i64 w) { return w & (((i64)1 << PLACE) - 1); }

// --- the bell ---

// The number comes from shared memory, where another process may just have taken it away: it is read once, and 0 would be the whole group, with
// whoever has started the program.
void kill_it(i64 pid) {
    if (pid > 1) sys_call(129, 37, pid, 9, 0, 0, 0, 0);
}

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

// Those whose answers wait for the fsync that has just ended ask again in a moment. If other lines wait already, the next fsync
// would start without them, and each would wait for two. An eighth of the time that an fsync takes is enough for clients nearby.
static void let_them_come(i64 took) {
    i64 ns = took / 8 < 1000000 ? took / 8 : 1000000;
    if (ns < 50000) return; // a fast disk: the system cannot sleep for so short a time
    if (rt_os == 0) {
        i64 t[2] = {0, ns};
        sys_linux(101, (i64)t, 0, 0, 0, 0, 0); // nanosleep
    } else {
        i64 t[2] = {0, ns / 1000};
        sys_darwin(93, 0, 0, 0, 0, (i64)t, 0); // select
    }
}

static _Noreturn void process(void) {
    i64 fd = -1, done = 0, error = 0, file = 0;
    for (;;) {
        i64 w = get(&J->put), put = place_of(w);
        if (file_of(w) != file) {
            if (fd >= 0) sys_close(fd);
            fd = sys_open(J->path, oflags(L_RDWR | L_CLOEXEC, D_RDWR | D_CLOEXEC), 0);
            if (fd < 0) sys_exit(1); // the server has the file open, and goes on alone
            file = file_of(w), done = J->start, error = 0;
            set(&J->done, word(file, done));
            ring_bell(&J->server_asleep);
            continue;
        }
        if (put > done && !error) {
            i64 began = rt_now();
            error = write_out(fd, later(done, get(&J->direct)), put);
            if (!error && (error = journal_sync_fd(fd))) J->sync = 1;
            if (error) set(&J->error, word(file, -error));
            else set(&J->done, word(file, done = put));
            ring_bell(&J->server_asleep);
            if (!error && get(&J->put) != word(file, put)) let_them_come(rt_now() - began);
            continue;
        }
        lie_down(&J->process_asleep);
        w = get(&J->put);
        if (file_of(w) == file && (error || place_of(w) <= done)) {
            u8 b[64];
            i64 n = sys_read(P.bell, b, sizeof b);
            if (n <= 0 && n != -E_INTR) { // the server has ended
                for (i64 i = 0; i < WORKERS_MOST; i++)
                    kill_it(get(&J->ends[i]));
                sys_exit(0);
            }
        }
        set(&J->process_asleep, 0);
    }
}

// --- the server ---

bool two_sockets(i32 *s) { // socketpair(AF_UNIX, SOCK_STREAM)
    if (sys_call(199, 135, 1, rt_os == 0 ? 1 | L_CLOEXEC : 1, 0, (i64)s, 0, 0) < 0) return false;
    for (i64 i = 0, one = 1; i < 2 && rt_os != 0; i++) {
        sys_darwin(92, s[i], 2, 1, 0, 0, 0);                         // FD_CLOEXEC
        sys_darwin(105, s[i], 0xffff, 0x1022, (i64)&one, 4, 0); // SO_NOSIGPIPE
    }
    return true;
}

void signal_does(i64 sig, i64 what) {
    u64 act[4] = {(u64)what, 0, 0, 0};
    if (rt_os == 0) sys_linux(134, sig, (i64)act, 0, 8, 0, 0);
    else sys_darwin(46, sig, (i64)act, 0, 0, 0, 0);
}

// ulimit -f. The server asks for each line: it may be changed from outside while the program runs.
static i64 file_limit(void) {
    u64 r[2] = {0, 0};
    i64 e = rt_os == 0 ? sys_linux(261, 0, 1, 0, (i64)r, 0, 0) : sys_darwin(194, 1 | 0x1000, (i64)r, 0, 0, 0, 0);
    return e < 0 || r[0] >> 63 ? INT64_MAX : (i64)r[0];
}

static void no_file_limit(void) { // the server has asked already, and says which line does not fit
    u64 r[2] = {0, 0};
    if (rt_os == 0 && sys_linux(261, 0, 1, 0, (i64)r, 0, 0) >= 0) r[0] = r[1], sys_linux(261, 0, 1, (i64)r, 0, 0, 0);
    if (rt_os != 0 && sys_darwin(194, 1 | 0x1000, (i64)r, 0, 0, 0, 0) >= 0) r[0] = r[1], sys_darwin(195, 1 | 0x1000, (i64)r, 0, 0, 0, 0);
}

Str *env_(Str *name);
void flushOut(void);

i64 workers_wanted(void) {
    static i64 wanted = -1; // the first answer holds: a recording can stop while the data is being read, and then nobody shares the tables
    if (wanted >= 0) return wanted;
    if (rec_on) return wanted = 0; // a recording holds what one process has asked the system for
    Str *v = env_(S("ZEPTO_WORKERS"));
    i64 n = 0;
    for (i64 i = 0; v && i < v->len; i++) {
        n = v->p[i] >= '0' && v->p[i] <= '9' ? n * 10 + v->p[i] - '0' : WORKERS_MOST + 1;
        if (n > WORKERS_MOST) {
            flushOut();
            rt_err_str(rt_sprintf("ZEPTO_WORKERS=%s is not a number up to %d: write for example ZEPTO_WORKERS=4, or 0 for a service without other processes\n", v, (i64)WORKERS_MOST));
            sys_exit(2);
        }
    }
    return wanted = n;
}

i64 rt_fork(void) {
    if (rt_os == 0) return sys_linux(220, 17, 0, 0, 0, 0, 0); // clone(SIGCHLD)
    i64 child = 0, pid = sys_darwin_pair(2, 0, 0, 0, &child);
    return child ? 0 : pid;
}

bool jproc_start(void) {
    P.pid = 0, P.file = 0; // it has no file until jproc_open: without that the server writes itself
    P.loop = false;
    if (!workers_wanted()) return false;
    i64 m = rt_os == 0 ? sys_linux(222, 0, sizeof(Shared), 3, 0x21, -1, 0) : sys_darwin(197, 0, sizeof(Shared), 3, 0x1001, -1, 0);
    if (m < 0 && m > -4096) return false;
    J = (Shared *)m;
    i32 s[2]; // of the server, of the process
    if (!two_sockets(s)) return false;
    i64 pid = rt_fork();
    if (pid < 0) return sys_close(s[0]), sys_close(s[1]), false;
    if (!pid) {
        for (i64 fd = 0; fd < 3; fd++) sys_close(fd); // who reads the output of the server must see its end
        sys_close(s[0]);
        // It ends with the server and not before: what stops the server (also Ctrl-C in a terminal) is not for the process.
        signal_does(1, 1), signal_does(2, 1), signal_does(3, 1), signal_does(15, 1);
        no_file_limit();
        P.bell = s[1];
        process();
    }
    sys_close(s[1]);
    P.pid = pid, P.bell = s[0];
    return true;
}

static void publish(void) {
    set(&J->put, word(P.file, P.at));
    ring_bell(&J->process_asleep);
}

// The process has read what is written here before it takes the file, and everything is on the disk before the next one is
// opened (jproc_settle), or it has stopped: so nobody reads while this writes.
void jproc_open(Str *path, i64 fd, i64 size, i64 no) {
    P.dead_error = 0; // the caller has a file that works again
    kept.n = kept.lost = 0; // it holds them, or they are lost
    P.fd = fd, P.reserved = size, P.chunk = 1 << 16;
    if (!P.pid) return;
    const char *p = cpath(path);
    i64 n = 0;
    while (p[n]) n++;
    if (n >= (i64)sizeof J->path) return jproc_stop();
    memcpy(J->path, p, n + 1);
    P.at = P.in_ring = P.last_end = size;
    P.last_no = no, P.nturns = P.first = 0;
    J->error = J->sync = 0;
    J->start = J->direct = P.start = size;
    P.file = P.file % 65535 + 1;
    publish();
}

// What the process says about the file before does not count.
static i64 failed(void) { // 0 or a negative errno
    i64 w = get(&J->error);
    return w && file_of(w) == P.file ? -place_of(w) : 0;
}
static bool answered(void) { return file_of(get(&J->done)) == P.file; }
static i64 on_disk(void) {
    i64 w = get(&J->done);
    return file_of(w) == P.file ? place_of(w) : P.start;
}

i64 jproc_fd(void) { return P.pid ? P.bell : -1; }

void jproc_ends(i64 i, i64 pid) {
    if (J) set(&J->ends[i], pid);
}

// The process has died (kill -9, no memory, or it could not open the file). What it has not confirmed is still in the ring.
static void take_over(void) {
    i64 st;
    while (sys_call(260, 7, P.pid, (i64)&st, 0, 0, 0, 0) == -E_INTR) {} // wait4: from here on it writes nothing more
    i64 lost = failed();
    P.pid = 0;
    sys_close(P.bell);
    rt_err_str(S("the journal process has ended: the service writes its data itself from here on\n"));
    if (!P.file) return;
    if (lost) P.dead_error = lost, P.dead_sync = J->sync;
    i64 done = on_disk(), put = P.at; // also what jproc_go has not passed on yet
    if (lost || put == done) return;
    i64 e = write_out(P.fd, later(done, J->direct), put);
    P.dead_error = e ? e : journal_sync_fd(P.fd), P.dead_sync = !e && P.dead_error;
    if (!P.dead_error) J->done = word(P.file, put);
}

static void hear(bool sleeps) {
    u8 b[64];
    if (!P.pid) return;
    i64 n = sys_call(207, 29, P.bell, (i64)b, sizeof b, sleeps ? 0 : rt_os == 0 ? 0x40 : 0x80, 0, 0); // recvfrom, MSG_DONTWAIT
    if (n <= 0 && n != -E_INTR && n != (rt_os == 0 ? -11 : -35)) take_over(); // EAGAIN
}

// The loop has been told that a byte is there. A route that ran since then may have taken it (wait_for), so this must not sleep.
void jproc_news(void) { hear(false); }

bool jproc_rest(void) {
    P.loop = true;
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
        if (!failed() && on_disk() < place) hear(true); // until a byte comes
        set(&J->server_asleep, 0);
    }
}

#define E_CANNOT (rt_os == 0 ? 95 : 45) // EOPNOTSUPP, ENOTSUP

// Room on the disk up to this place. The file keeps its length, only its blocks are there already.
static i64 reserve(i64 end) {
    if (!kept.n) kept.limit = file_limit();
    if (end > kept.limit) return -27; // EFBIG
#ifdef ZEPTO_RUNTIME_TESTS
    static i64 calls;
    Str *every = test_switch(S("ZEPTO_TEST_NO_ROOM")); // each so-manieth line finds none
    if (every && ++calls % strToInt(every) == 0) return -E_CANNOT;
#endif
    if (!P.chunk) return -E_CANNOT;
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
        if (r == -E_CANNOT || r == -38 || r == -22) P.chunk = 0; // ENOSYS, EINVAL
        if (r < 0) return r;
        P.reserved += n;
        if (P.chunk < 1 << 20) P.chunk *= 2;
    }
    return 0;
}

i64 write_fully(i64 fd, const u8 *p, i64 n);

// Whether lines can still go this way, now that the server has waited: 0, or what jproc_put answers.
static i64 state(void) { return P.dead_error || (P.pid && failed()) ? E_LOST : P.pid ? 0 : E_GONE; }

i64 jproc_put(const u8 *p, i64 n) {
    i64 r = P.pid && !P.file ? E_GONE : state();
    if (r) return r;
    if (P.loop && n <= RING && reserve(P.at + n) == 0) { // without a loop (call() after a serve() that failed) nobody would pass it on
        if (P.at + n - on_disk() > RING) {
            publish(); // the disk is slower than the server: wait for room in the ring
            wait_for(P.at + n - RING);
            if ((r = state())) return r;
        }
        for (i64 at = P.at; n;) {
            i64 k = at % RING, m = n < RING - k ? n : RING - k;
            memcpy(J->ring + k, p, m);
            p += m, at += m, n -= m, P.at = P.in_ring = at;
        }
        return 0;
    }
    // The server writes the line itself, as it does without the process, and learns at once what is wrong. Nothing before it
    // may be missing in the file then.
    if (on_disk() < P.in_ring) {
        publish();
        wait_for(P.in_ring);
        if ((r = state())) return r;
    }
    r = sys_call(62, 199, P.fd, P.at, 0, 0, 0, 0); // lseek
    if (r >= 0) r = write_fully(P.fd, p, n);
    if (r < 0) return r;
    P.at += n;
    set(&J->direct, P.at);
    if (P.reserved < P.at) P.reserved = P.at;
    return 0;
}

i64 jproc_write(void) {
    if (kept.lost || !kept.n) return kept.lost;
#ifdef ZEPTO_RUNTIME_TESTS
    Str *flag = test_switch(S("ZEPTO_TEST_WRITE")); // while the file of this name is there, half of it is written and then the disk fails
    i64 t = flag ? sys_open(cpath(flag), 0, 0) : -1;
    if (t >= 0) {
        sys_close(t), write_fully(P.fd, kept.p, kept.n / 2);
        return kept.lost = -5; // EIO
    }
#endif
    i64 r = write_fully(P.fd, kept.p, kept.n);
    if (r < 0) kept.lost = r;
    else kept.n = 0;
    return r;
}

i64 jproc_keep(const u8 *p, i64 n, i64 end) {
    if (kept.lost) return E_LOST;
    if (rec_on || !kept.on || P.fd < 0) return jproc_write() < 0 ? E_LOST : E_GONE; // a recording has the result of each write
    if (!kept.p) {
        i64 m = rt_os == 0 ? sys_linux(222, 0, KEPT, 3, 0x22, -1, 0) : sys_darwin(197, 0, KEPT, 3, 0x1002, -1, 0);
        if (m < 0 && m > -4096) return E_GONE;
        kept.p = (u8 *)m;
    }
    if (n > KEPT - kept.n && jproc_write() < 0) return E_LOST;
    if (n > KEPT || reserve(end + n) != 0) return jproc_write() < 0 ? E_LOST : E_GONE; // nothing before it may be missing in the file
    memcpy(kept.p + kept.n, p, n);
    kept.n += n;
    return 0;
}

void jproc_cut(i64 size) { P.reserved = size; }
void jproc_grown(i64 size) { P.reserved = later(P.reserved, size); }

void jproc_turn(bool on) {
    if (!on || !kept.on) jproc_write();
    kept.on = on;
}

void jproc_close(void) {
    jproc_write(), jproc_stop();
    P.fd = -1, kept.n = kept.lost = 0, kept.on = false;
}

static void turn_over(void) {
    P.turn[P.first].end = 0; // a position in a large file looks like an address, and would keep what lies there from the collector
    P.first = (P.first + 1) % TURNS, P.nturns--;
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
        turn_over();
    }
    *size = P.last_end;
    *err = P.dead_error ? P.dead_error : failed();
    *sync = P.dead_error ? P.dead_sync : J->sync;
    return P.last_no;
}

void jproc_settle(void) {
    if (!P.pid || !P.file) return;
    if (J->put != word(P.file, P.at)) publish();
    wait_for(P.at);
    while (P.pid && !answered()) { // it has not even opened the file yet
        lie_down(&J->server_asleep);
        if (!answered()) hear(true);
        set(&J->server_asleep, 0);
    }
}

void jproc_leave(void) {
    if (P.pid && P.file) publish();
    if (!P.pid) jproc_write();
}

void jproc_forget(void) {
    while (P.nturns) turn_over();
    P.at = P.last_end, P.dead_error = 0;
    kept.n = kept.lost = 0;
}

void jproc_not_mine(void) {
    if (P.pid) sys_close(P.bell);
    P.pid = 0; // the memory stays, for jproc_ends
    kept.n = 0;
}

void jproc_let_go(void) {
    if (J) sys_munmap(J, sizeof(Shared));
    J = 0;
}

void jproc_stop(void) {
    if (!P.pid) return;
    i64 st, pid = P.pid;
    P.pid = 0;
    sys_close(P.bell); // it sees that, and ends
    while (sys_call(260, 7, pid, (i64)&st, 0, 0, 0, 0) == -E_INTR) {}
}
