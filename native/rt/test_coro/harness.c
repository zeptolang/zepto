// C + ASan/UBSan test suite for route coroutines, rt_wait (wait.h), GC scanning of
// suspended stacks & held arenas, guard-page stack overflow isolation, SIGTERM cancellation,
// client disconnect cleanup, and per-connection data_sync response queue hooks (table.h).
#define _GNU_SOURCE
#include "password.h"
#include "rt.h"
#include "wait.h"

#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __linux__
#include <sys/prctl.h>
#endif

#ifdef __APPLE__
#include <mach-o/getsect.h>
#include <mach-o/ldsyms.h>
#endif

#if defined(__SANITIZE_ADDRESS__)
#define HARNESS_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define HARNESS_ASAN 1
#endif
#endif

// Runtime symbols we bind/call directly (matching web.c / gc.c / core.c).
extern i64 rt_os;
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top);
void rt_gc(void);
_Noreturn void rt_stack_overflow(void);

extern void (*rt_data_open)(Str *dir);
extern void (*rt_data_close)(void);
extern i64 (*rt_tx_commit)(void);
extern void (*rt_tx_undo)(void);
extern i64 (*rt_data_sync)(void);
extern bool (*rt_data_lost)(i64 no);
extern i64 (*rt_data_losses)(void);
extern i64 (*rt_tables_changing)(void);
extern bool (*rt_tx_changed)(void);
extern bool (*rt_data_in_doubt)(void);
void tables_start(void); // table.c

enum { ROUTE_READS = 1, ROUTE_EVENTS = 2 };

typedef struct Req Req;
typedef struct Answer {
    i64 status;
    Str *kind, *body;
    void *headers;
    i64 wait;
} Answer;
typedef Answer *(*Bind)(Req *);
typedef struct RouteDef {
    Str *method, *path;
    Bind bind;
    i64 reads;
} RouteDef;
typedef struct Routes {
    i64 n;
    RouteDef r[32];
} Routes;
typedef struct EveryDef {
    Str *at;
    f64 (*period)(void);
    void (*run)(void);
} EveryDef;
typedef struct Everys {
    i64 n;
    EveryDef e[4];
} Everys;

Answer *web_answer(i64 status, Str *kind, Str *body, void *headers);
i64 web_path_int(Req *q, Str *name);
Str *web_body(Req *q);
void web_inside(Req *q, i64 v);
i64 web_events_begin(Req *q);
void send_(Str *data, Str *event);
void sleep_(f64 seconds);
void web_serve(i64 port, Str *data, i64 maxBody, Str *host, Routes *rs, Everys *es);

static void die(const char *msg) {
    fprintf(stderr, "CORO FAIL: %s (errno=%d %s)\n", msg, errno, strerror(errno));
    _exit(1);
}

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "CORO FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg); _exit(1); } } while (0)

static void init_runtime_gc(void *stack_anchor) {
#ifdef __APPLE__
    rt_os = 1;
    unsigned long dsz = 0;
    uint8_t *dstart = getsegmentdata(&_mh_execute_header, "__DATA", &dsz);
    rt_gc_init(0, 0, dstart, dstart + dsz, stack_anchor);
#else
    rt_os = 0;
    extern char __data_start[], _end[];
    rt_gc_init(0, 0, (u8 *)__data_start, (u8 *)_end, stack_anchor);
#endif
    rt_stack_hi = (u8 *)stack_anchor;
    rt_stack_lo = rt_stack_hi - (8ULL << 20);
    rt_stack_limit = (u64)(rt_stack_lo + (1ULL << 16) + (1ULL << 20));
}

static int open_fd_count(void) {
#ifdef __APPLE__
    const char *dir = "/dev/fd";
#else
    const char *dir = "/proc/self/fd";
#endif
    DIR *d = opendir(dir);
    if (!d) return -1;
    int n = 0;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (de->d_name[0] == '.') continue;
        n++;
    }
    closedir(d);
    return n - 1; // exclude dirfd itself
}

static void raise_nofile(void) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) == 0) {
        rlim_t want = 8192;
        if (rl.rlim_cur < want) {
            rl.rlim_cur = (rl.rlim_max != RLIM_INFINITY && rl.rlim_max < want) ? rl.rlim_max : want;
            setrlimit(RLIMIT_NOFILE, &rl);
        }
    }
}

static int pick_port(void) {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    CHECK(s >= 0, "socket");
    int one = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = 0;
    CHECK(bind(s, (struct sockaddr *)&sa, sizeof sa) == 0, "bind ephemeral");
    socklen_t len = sizeof sa;
    CHECK(getsockname(s, (struct sockaddr *)&sa, &len) == 0, "getsockname");
    int port = ntohs(sa.sin_port);
    close(s);
    return port;
}

static int tcp_connect(int port) {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    if (s < 0) return -1;
    int one = 1;
    setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = htons((uint16_t)port);
    if (connect(s, (struct sockaddr *)&sa, sizeof sa) < 0) {
        close(s);
        return -1;
    }
    return s;
}

static void wait_listening(int port) {
    for (int i = 0; i < 600; i++) {
        int s = tcp_connect(port);
        if (s >= 0) {
            close(s);
            return;
        }
        usleep(5000);
    }
    die("server did not start listening");
}

static void write_full(int fd, const void *buf, size_t n) {
    const char *p = buf;
    while (n > 0) {
        ssize_t w = write(fd, p, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) die("write_full failed");
        p += w;
        n -= (size_t)w;
    }
}

static ssize_t read_all_timeout(int fd, char *buf, size_t cap, int timeout_ms) {
    size_t got = 0;
    struct timeval tv0, tv;
    gettimeofday(&tv0, NULL);
    while (got < cap - 1) {
        gettimeofday(&tv, NULL);
        long elapsed = (tv.tv_sec - tv0.tv_sec) * 1000L + (tv.tv_usec - tv0.tv_usec) / 1000L;
        int rem = timeout_ms - (int)elapsed;
        if (rem <= 0) break;
        struct pollfd pfd = {fd, POLLIN, 0};
        int r = poll(&pfd, 1, rem);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) break;
        ssize_t n = read(fd, buf + got, cap - 1 - got);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        got += (size_t)n;
    }
    buf[got] = 0;
    return (ssize_t)got;
}

static ssize_t http_get_close(int port, const char *path, char *buf, size_t cap) {
    int s = tcp_connect(port);
    CHECK(s >= 0, "tcp_connect");
    char req[512];
    int n = snprintf(req, sizeof req, "GET %s HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", path);
    write_full(s, req, (size_t)n);
    ssize_t got = read_all_timeout(s, buf, cap, 15000);
    close(s);
    return got;
}

static void set_nonblock(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

// =========================================================================
// Shared server-side state (each scenario runs in its own forked child)
// =========================================================================

enum { MAX_SLOTS = 1200 };
static int wait_wfd[MAX_SLOTS];
static i64 st_waiting, st_with_arena, st_without_arena, st_completed;
static int report_fd = -1;

static Answer *ok_text(Str *s) { return web_answer(200, S("text/plain; charset=utf-8"), s, 0); }

static Answer *route_wait(Req *q) {
    i64 id = web_path_int(q, S("id"));
    CHECK(id >= 0 && id < MAX_SLOTS, "id range");
    int p[2];
    CHECK(pipe(p) == 0, "pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    wait_wfd[id] = p[1];
    bool has_ar = rt_arena_cur >= 0;
    if (has_ar) st_with_arena++;
    else st_without_arena++;
    st_waiting++;
    // Allocate a unique string in this route's arena (or heap for >64) to verify isolation.
    Str *tag = rt_sprintf("item-%d-chk-%d", id, id * 17 + 31);
    FdWait fw = {p[0], WAIT_READ, 0};
    i64 r = rt_wait(&fw, 1, 30000);
    st_waiting--;
    u8 b = 0;
    ssize_t rn = read(p[0], &b, 1);
    close(p[0]);
    if (r < 0) fail(rt_wait_why ? rt_wait_why : S("cancelled"));
    CHECK(r == 1 && (fw.ready & WAIT_READ), "wait_read ready");
    CHECK(rn == 1 && b == (u8)(id & 0xff), "pipe byte match");
    Str *want = rt_sprintf("item-%d-chk-%d", id, id * 17 + 31);
    CHECK(tag->len == want->len && memcmp(tag->p, want->p, (size_t)tag->len) == 0, "arena/heap tag intact");
    st_completed++;
    return ok_text(rt_sprintf("ok-%d:%s", id, tag));
}

static Answer *route_wake_all(Req *q) {
    (void)q;
    i64 woken = 0;
    // Wake in shuffled order (coprime stride) to stress coroutine/arena switching order.
    for (i64 k = 0; k < MAX_SLOTS; k++) {
        i64 id = (k * 313 + 7) % MAX_SLOTS;
        if (wait_wfd[id] >= 0) {
            u8 b = (u8)(id & 0xff);
            ssize_t w = write(wait_wfd[id], &b, 1);
            (void)w;
            close(wait_wfd[id]);
            wait_wfd[id] = -1;
            woken++;
        }
    }
    return ok_text(rt_sprintf("woken=%d", woken));
}

static Answer *route_stats(Req *q) {
    (void)q;
    return ok_text(rt_sprintf("waiting=%d arena=%d heap=%d completed=%d", st_waiting, st_with_arena, st_without_arena, st_completed));
}

// Scenario 2: GC stress while 200 routes are suspended holding stack & arena-rooted heap strings.
typedef struct ArenaBox {
    Str *heap_ref;
    i64 magic;
} ArenaBox;

static Answer *route_gcwait(Req *q) {
    i64 id = web_path_int(q, S("id"));
    CHECK(id >= 0 && id < MAX_SLOTS, "gc id range");
    int p[2];
    CHECK(pipe(p) == 0, "gc pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    wait_wfd[id] = p[1];
    st_waiting++;

    // 1) Heap string held ONLY on this coroutine's stack (and callee-saved regs).
    bool was_ar = rt_arena_on;
    rt_arena_on = false;
    Str *stack_heap = rt_sprintf("STACK-HEAP-%d-%d", id, id * 7919 + 13);
    // 2) Second heap string referenced ONLY from an arena-allocated SCAN box (tests held-arena scanning!).
    Str *arena_only_heap = rt_sprintf("ARENA-ROOTED-%d-%d", id, id * 3571 + 97);
    rt_arena_on = was_ar;
    ArenaBox *box = rt_alloc(sizeof(ArenaBox), SCAN);
    box->heap_ref = arena_only_heap;
    box->magic = 0x55aa0000LL + id;
    // Clear local stack pointer to arena_only_heap so ONLY `box` (in the arena for routes 0..63) roots it!
    arena_only_heap = 0;

    FdWait fw = {p[0], WAIT_READ, 0};
    i64 r = rt_wait(&fw, 1, 30000);
    st_waiting--;
    u8 b = 0;
    ssize_t rn = read(p[0], &b, 1);
    close(p[0]);
    CHECK(r == 1 && rn == 1, "gcwait wake");

    // Also invoke rt_gc() FROM INSIDE every 10th coroutine stack to verify main+peer stack scanning!
    if (id % 10 == 0) rt_gc();

    Str *w1 = rt_sprintf("STACK-HEAP-%d-%d", id, id * 7919 + 13);
    Str *w2 = rt_sprintf("ARENA-ROOTED-%d-%d", id, id * 3571 + 97);
    CHECK(box->magic == 0x55aa0000LL + id, "arena box magic");
    CHECK(stack_heap->len == w1->len && memcmp(stack_heap->p, w1->p, (size_t)w1->len) == 0, "stack-rooted heap str corrupted");
    CHECK(box->heap_ref->len == w2->len && memcmp(box->heap_ref->p, w2->p, (size_t)w2->len) == 0, "arena-rooted heap str corrupted");
    st_completed++;
    return ok_text(rt_sprintf("gcok-%d", id));
}

static Answer *route_gc_churn(Req *q) {
    (void)q;
    bool was = rt_arena_on;
    rt_arena_on = false;
    for (int round = 0; round < 10; round++) {
        for (int i = 0; i < 400; i++) {
            u8 *p = 0;
            Str *junk = str_buf(256, &p);
            memset(p, 0xCC, 256);
            (void)junk;
        }
        rt_gc();
    }
    rt_arena_on = was;
    return ok_text(S("churned"));
}

// Scenario 3: Stack overflow (prologue limit AND real hardware guard page on non-ASan).
static Answer *route_overflow_limit(Req *q) {
    web_inside(q, 1);
    rt_stack_overflow();
}

#ifndef HARNESS_ASAN
static volatile int ovf_sink;
__attribute__((noinline)) static void blow_guard(int depth) {
    volatile u8 buf[4096];
    buf[0] = (u8)depth;
    buf[4095] = (u8)(depth >> 8);
    ovf_sink += buf[0] + buf[4095];
    if (depth < 10000000) blow_guard(depth + 1);
    ovf_sink += buf[0]; // prevent tail call
}

static Answer *route_overflow_guard(Req *q) {
    web_inside(q, 1);
    blow_guard(1);
    return ok_text(S("unreachable"));
}
#endif

// Scenario 4: SIGTERM cancellation + fast route completing inside 1s grace window.
static Answer *route_wait_cancel(Req *q) {
    i64 id = web_path_int(q, S("id"));
    web_inside(q, 1);
    int p[2];
    CHECK(pipe(p) == 0, "cancel pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    st_waiting++;
    FdWait fw = {p[0], WAIT_READ, 0};
    i64 r = rt_wait(&fw, 1, 60000);
    st_waiting--;
    close(p[0]);
    close(p[1]);
    if (report_fd >= 0) {
        char line[256];
        int n = snprintf(line, sizeof line, "id=%lld res=%lld why=%.*s\n",
            (long long)id, (long long)r,
            rt_wait_why ? (int)rt_wait_why->len : 0,
            rt_wait_why ? (const char *)rt_wait_why->p : "");
        write_full(report_fd, line, (size_t)n);
    }
    if (r < 0) fail(rt_wait_why ? rt_wait_why : S("cancelled"));
    return ok_text(S("unexpected"));
}

static Answer *route_fast_wait(Req *q) {
    (void)q;
    st_waiting++;
    i64 r = rt_wait(0, 0, 120);
    st_waiting--;
    if (r < 0) fail(rt_wait_why ? rt_wait_why : S("cancelled"));
    return ok_text(S("fast-done"));
}

// Scenario 8 helpers (regressions for F1a, F1b, F2, F3a, F3b).
static Answer *route_fast_sync(Req *q) {
    (void)q;
    return ok_text(S("FAST-SYNC"));
}

static Answer *route_big4m(Req *q) {
    (void)q;
    u8 *p = 0;
    Str *big = str_buf(4 * 1024 * 1024, &p);
    memset(p, 'B', 4 * 1024 * 1024);
    return ok_text(big);
}

static Answer *route_wait_ms(Req *q) {
    i64 ms = web_path_int(q, S("ms"));
    rt_wait(0, 0, ms);
    return ok_text(S("WAIT-MS-DONE"));
}

static Answer *route_cpu_ms(Req *q) {
    (void)q;
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    i64 ms = (i64)ru.ru_utime.tv_sec * 1000 + ru.ru_utime.tv_usec / 1000
           + (i64)ru.ru_stime.tv_sec * 1000 + ru.ru_stime.tv_usec / 1000;
    return ok_text(rt_sprintf("cpu_ms=%d", ms));
}

// Scenario 7: Mock data_sync hooks + FIFO response queue + data_sync == -1 + rt_wait edge cases.
static i64 mock_next_tx = 0;
static i64 mock_pending_tx = 0;
static i64 mock_synced = 0;
static i64 mock_open_calls = 0;
static i64 mock_close_calls = 0;
static i64 mock_sync_calls = 0;
static i64 mock_losses = 0;
static bool mock_fail_next_sync = false;
static i64 mock_lost_seq = -1;
static i64 mock_step_limit = 1; // advance synced by at most 1 per turn when > 0
static i64 mock_close_saw_sync = 0;
static char order_log[1024];
static size_t order_len = 0;

static void log_event(const char *s) {
    size_t n = strlen(s);
    if (order_len + n + 2 < sizeof order_log) {
        memcpy(order_log + order_len, s, n);
        order_len += n;
        order_log[order_len++] = ';';
        order_log[order_len] = 0;
    }
}

static void mock_data_open(Str *dir) {
    (void)dir;
    mock_open_calls++;
}

static void mock_data_close(void) {
    mock_close_calls++;
    mock_close_saw_sync = mock_sync_calls;
}

static i64 mock_tx_commit(void) {
    if (mock_pending_tx > 0) {
        i64 seq = mock_pending_tx;
        mock_pending_tx = 0;
        return seq;
    }
    return mock_next_tx;
}

static void mock_tx_undo(void) {
    mock_pending_tx = 0;
}

static i64 mock_data_sync(void) {
    mock_sync_calls++;
    if (mock_fail_next_sync) {
        mock_fail_next_sync = false;
        mock_losses++;
        return -1;
    }
    if (mock_synced < mock_next_tx) {
        if (mock_step_limit > 0) mock_synced++;
        else mock_synced = mock_next_tx;
    }
    return mock_synced;
}

static bool mock_data_lost(i64 no) {
    return mock_lost_seq > 0 && no == mock_lost_seq;
}

static i64 mock_data_losses(void) { return mock_losses; }
static i64 mock_tables_changing(void) { return 0; }

static Answer *route_tx(Req *q) {
    i64 id = web_path_int(q, S("id"));
    mock_next_tx++;
    mock_pending_tx = mock_next_tx;
    return ok_text(rt_sprintf("tx-%d", id));
}

static Answer *route_echo(Req *q) {
    return ok_text(web_body(q));
}

static Answer *route_tx_keep(Req *q) {
    (void)q;
    mock_step_limit = 0;
    mock_next_tx = 10;
    mock_pending_tx = 10;
    return ok_text(S("kept"));
}

static Answer *route_tx_lose(Req *q) {
    (void)q;
    mock_next_tx = 11;
    mock_pending_tx = 11;
    mock_lost_seq = 11;
    mock_fail_next_sync = true;
    return ok_text(S("should-be-500"));
}

static Answer *route_wait_reload(Req *q) {
    i64 id = web_path_int(q, S("id"));
    web_inside(q, 1);
    int p[2];
    CHECK(pipe(p) == 0, "reload pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    st_waiting++;
    FdWait fw = {p[0], WAIT_READ, 0};
    i64 r = rt_wait(&fw, 1, 30000);
    st_waiting--;
    close(p[0]);
    close(p[1]);
    const char *want = "the data was read again from the disk while the route waited";
    bool ok = r == -1 && rt_wait_why && rt_wait_why->len == (i64)strlen(want) &&
              memcmp(rt_wait_why->p, want, strlen(want)) == 0;
    char buf[64];
    snprintf(buf, sizeof buf, "w%lld=%s", (long long)id, ok ? "ok" : "bad");
    log_event(buf);
    if (r < 0) fail(rt_wait_why ? rt_wait_why : S("reloaded"));
    return ok_text(S("unexpected"));
}

static Answer *route_after_reload(Req *q) {
    (void)q;
    log_event("after");
    return ok_text(S("after-reload"));
}

static Answer *route_reload_report(Req *q) {
    (void)q;
    return ok_text(str_c(order_log));
}

// F2: data_lost(seq) == true before stream_begin -> must answer 500, never hang!
static Answer *route_ev_first_lost(Req *q) {
    web_inside(q, 1);
    if (web_events_begin(q)) return web_answer(200, S("text/event-stream"), S(""), 0);
    mock_step_limit = 0;
    mock_next_tx++;
    mock_pending_tx = mock_next_tx;
    mock_lost_seq = mock_next_tx;
    mock_fail_next_sync = true;
    send_(S("SHOULD-NOT-SEND"), S(""));
    return web_answer(200, S("text/event-stream"), S(""), 0);
}

// F3a: sleep(3.0) in wait_sync after data_sync() == -1 with sync_lost == false -> must abort immediately!
static Answer *route_ev_sleep_reload(Req *q) {
    web_inside(q, 1);
    if (web_events_begin(q)) return web_answer(200, S("text/event-stream"), S(""), 0);
    mock_step_limit = 0;
    mock_next_tx++;
    mock_pending_tx = mock_next_tx;
    mock_lost_seq = 999999; // NOT mock_next_tx
    mock_fail_next_sync = true;
    sleep_(3.0);
    return web_answer(200, S("text/event-stream"), S(""), 0);
}

// F3b: a long SSE send blocked in stream_flush (wait_write) when data_sync() == -1 -> must abort immediately!
// More than the kernel keeps for a client that does not read: Linux takes up to 4 MB (net.ipv4.tcp_wmem), so 4 MB were
// sometimes gone at once and nothing waited.
enum { FLOOD = 16 * 1024 * 1024 };

static Answer *route_ev_flood(Req *q) {
    web_inside(q, 1);
    if (web_events_begin(q)) return web_answer(200, S("text/event-stream"), S(""), 0);
    u8 *p = 0;
    Str *big = str_buf(FLOOD, &p);
    memset(p, 'A', FLOOD);
    send_(big, S(""));
    return web_answer(200, S("text/event-stream"), S(""), 0);
}

static Answer *route_trigger_sync_fail(Req *q) {
    (void)q;
    mock_fail_next_sync = true;
    mock_lost_seq = -1;
    return ok_text(S("RELOAD-TRIGGERED"));
}

static Answer *route_wait_edges(Req *q) {
    (void)q;
    // 1) Duplicate fd in w[0] (WAIT_READ) and w[1] (WAIT_WRITE) on a pipe.
    int p[2];
    CHECK(pipe(p) == 0, "edge pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    write_full(p[1], "X", 1);
    FdWait dupw[2] = {{p[0], WAIT_READ, 0}, {p[0], WAIT_READ, 0}};
    i64 r = rt_wait(dupw, 2, 1000);
    CHECK(r == 2 && dupw[0].ready == WAIT_READ && dupw[1].ready == WAIT_READ, "dup fd both ready");
    // 2) Also test WAIT_READ | WAIT_WRITE split across two entries for same socketpair fd.
    int sv[2];
    CHECK(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0, "edge socketpair");
    set_nonblock(sv[0]);
    set_nonblock(sv[1]);
    write_full(sv[1], "Y", 1);
    FdWait spw[2] = {{sv[0], WAIT_READ, 0}, {sv[0], WAIT_WRITE, 0}};
    r = rt_wait(spw, 2, 1000);
    CHECK(r == 2 && spw[0].ready == WAIT_READ && spw[1].ready == WAIT_WRITE, "dup socketpair read+write");
    close(sv[0]);
    close(sv[1]);
    // 3) n == 0, ms == 0 yield.
    r = rt_wait(0, 0, 0);
    CHECK(r == 0, "yield 0,0");
    // 4) Peer closes write end of pipe -> hangup sets all bits of want.
    u8 ch;
    ssize_t rd = read(p[0], &ch, 1);
    CHECK(rd == 1 && ch == 'X', "drain pipe");
    close(p[1]);
    FdWait hupw = {p[0], WAIT_READ | WAIT_WRITE, 0};
    r = rt_wait(&hupw, 1, 1000);
    CHECK(r == 1 && hupw.ready == (WAIT_READ | WAIT_WRITE), "pipe hup sets all want");
    close(p[0]);
    // 5) Bad fd returns immediately with ready == want.
    FdWait badw = {99999, WAIT_READ, 0};
    r = rt_wait(&badw, 1, 1000);
    CHECK(r == 1 && badw.ready == WAIT_READ, "bad fd ready");
    return ok_text(S("edges-ok"));
}

// Passwords (password.h): the run is left in the middle of a try of the program and begins again; what it finds then was on
// no stack meanwhile. With an even id the route has an arena.
typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
Str *random_token_(i64 n);
Str *rt_cat(Str *a, Str *b);
static i64 st_hash_runs;

static Answer *route_hash(Req *q) {
    i64 id = web_path_int(q, S("id"));
    st_hash_runs++;
    TryFrame f;
    Str *volatile said = 0;
    if (!rt_try_enter(&f)) {
        Str *word = rt_cat(rt_sprintf("word-%d-", id), random_token_(20)), *hash = hash_password_(word);
        said = check_password_(word, hash) ? hash : S("wrong");
        rt_try_leave(&f);
    } else {
        said = S("caught");
    }
    return ok_text(rt_sprintf("hash-%d:%s runs=%d", id, said, st_hash_runs));
}

static void add_route(Routes *rs, const char *m, const char *p, Bind b, i64 flags) {
    RouteDef *d = &rs->r[rs->n++];
    d->method = str_c(m);
    d->path = str_c(p);
    d->bind = b;
    d->reads = flags;
}

static pid_t start_server_child(int port, bool use_mocks, bool install_guard, int rep_wfd) {
    pid_t test = getpid(), pid = fork();
    CHECK(pid >= 0, "fork");
    if (pid > 0) return pid;
#ifdef __linux__
    prctl(PR_SET_PDEATHSIG, SIGKILL); // a check that fails ends the test at once: its server must not stay behind
#endif
    if (getppid() != test) _exit(1);

    volatile int stack_anchor = 0;
    init_runtime_gc((void *)&stack_anchor);
    if (install_guard) rt_catch_overflow();
    for (int i = 0; i < MAX_SLOTS; i++) wait_wfd[i] = -1;
    report_fd = rep_wfd;

    // web_serve would set these itself, to the real tables. With this call before, it leaves them alone.
    tables_start();
    rt_data_open = 0, rt_data_close = 0, rt_tx_commit = 0, rt_tx_undo = 0, rt_tx_changed = 0, rt_data_sync = 0;
    rt_data_lost = 0, rt_data_in_doubt = 0, rt_data_losses = 0, rt_tables_changing = 0;
    if (use_mocks) {
        rt_data_open = mock_data_open;
        rt_data_close = mock_data_close;
        rt_tx_commit = mock_tx_commit;
        rt_tx_undo = mock_tx_undo;
        rt_data_sync = mock_data_sync;
        rt_data_lost = mock_data_lost;
        rt_data_losses = mock_data_losses;
        rt_tables_changing = mock_tables_changing;
    }

    static Routes rs;
    memset(&rs, 0, sizeof rs);
    add_route(&rs, "GET", "/wait/{id}", route_wait, ROUTE_READS);
    add_route(&rs, "GET", "/wake_all", route_wake_all, ROUTE_READS);
    add_route(&rs, "GET", "/stats", route_stats, ROUTE_READS);
    add_route(&rs, "GET", "/gcwait/{id}", route_gcwait, ROUTE_READS);
    add_route(&rs, "GET", "/gc_churn", route_gc_churn, ROUTE_READS);
    add_route(&rs, "GET", "/overflow_limit", route_overflow_limit, ROUTE_READS);
#ifndef HARNESS_ASAN
    add_route(&rs, "GET", "/overflow_guard", route_overflow_guard, ROUTE_READS);
#endif
    add_route(&rs, "GET", "/wait_cancel/{id}", route_wait_cancel, ROUTE_READS);
    add_route(&rs, "GET", "/fast_wait", route_fast_wait, ROUTE_READS);
    add_route(&rs, "POST", "/tx/{id}", route_tx, 0);
    add_route(&rs, "POST", "/echo", route_echo, ROUTE_READS);
    add_route(&rs, "POST", "/tx_keep", route_tx_keep, 0);
    add_route(&rs, "POST", "/tx_lose", route_tx_lose, 0);
    add_route(&rs, "GET", "/wait_reload/{id}", route_wait_reload, ROUTE_READS);
    add_route(&rs, "GET", "/after_reload", route_after_reload, ROUTE_READS);
    add_route(&rs, "GET", "/reload_report", route_reload_report, ROUTE_READS);
    add_route(&rs, "GET", "/wait_edges", route_wait_edges, ROUTE_READS);
    add_route(&rs, "GET", "/fast_sync", route_fast_sync, ROUTE_READS);
    add_route(&rs, "GET", "/big4m", route_big4m, ROUTE_READS);
    add_route(&rs, "GET", "/wait_ms/{ms}", route_wait_ms, ROUTE_READS);
    add_route(&rs, "GET", "/cpu_ms", route_cpu_ms, ROUTE_READS);
    add_route(&rs, "GET", "/ev_first_lost", route_ev_first_lost, ROUTE_EVENTS);
    add_route(&rs, "GET", "/ev_sleep_reload", route_ev_sleep_reload, ROUTE_EVENTS);
    add_route(&rs, "GET", "/ev_flood", route_ev_flood, ROUTE_EVENTS);
    add_route(&rs, "GET", "/hash/{id}", route_hash, 0);
    add_route(&rs, "GET", "/hash_arena/{id}", route_hash, ROUTE_READS);
    add_route(&rs, "GET", "/trigger_sync_fail", route_trigger_sync_fail, 0);

    static Everys es;
    memset(&es, 0, sizeof es);

    int fds_before = open_fd_count();
    char dir[] = "/tmp/coro_data_XXXXXX";
    CHECK(mkdtemp(dir) != NULL, "mkdtemp");
    web_serve(port, str_c(dir), 1 << 20, S("127.0.0.1"), &rs, &es);
    rmdir(dir);

    int fds_after = open_fd_count();
    if (fds_before >= 0 && fds_after != fds_before) {
        fprintf(stderr, "CORO FAIL: fd leak: before=%d after=%d\n", fds_before, fds_after);
        _exit(2);
    }
    if (use_mocks) {
        if (mock_open_calls != 1 || mock_close_calls != 1 || mock_close_saw_sync < 1) {
            fprintf(stderr, "CORO FAIL: data hooks open=%lld close=%lld sync=%lld\n",
                (long long)mock_open_calls, (long long)mock_close_calls, (long long)mock_close_saw_sync);
            _exit(3);
        }
    }
    _exit(0);
}

static void stop_and_reap(pid_t pid) {
    kill(pid, SIGTERM);
    int st = 0;
    for (int i = 0; i < 600; i++) {
        pid_t r = waitpid(pid, &st, WNOHANG);
        if (r == pid) {
            CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "server child exited cleanly");
            return;
        }
        usleep(10000);
    }
    kill(pid, SIGKILL);
    waitpid(pid, &st, 0);
    die("server child timed out on SIGTERM");
}

static void wait_stats_contains(int port, const char *needle) {
    char buf[1024];
    for (int i = 0; i < 400; i++) {
        http_get_close(port, "/stats", buf, sizeof buf);
        if (strstr(buf, needle)) return;
        usleep(10000);
    }
    fprintf(stderr, "CORO FAIL: stats never matched '%s', last='%s'\n", needle, buf);
    _exit(1);
}

// =========================================================================
// Test scenarios
// =========================================================================

static void test_outside_wait(void) {
    int p[2];
    CHECK(pipe(p) == 0, "outside pipe");
    set_nonblock(p[0]);
    set_nonblock(p[1]);
    // Timeout when nothing ready.
    FdWait fw = {p[0], WAIT_READ, 0};
    i64 t0 = rt_now();
    i64 r = rt_wait(&fw, 1, 25);
    i64 dt_ms = (rt_now() - t0) / 1000000LL;
    CHECK(r == 0 && fw.ready == 0 && dt_ms >= 15, "outside timeout");
    // Ready when byte written.
    write_full(p[1], "Z", 1);
    r = rt_wait(&fw, 1, 1000);
    CHECK(r == 1 && fw.ready == WAIT_READ, "outside read ready");
    u8 ch;
    CHECK(read(p[0], &ch, 1) == 1 && ch == 'Z', "outside read byte");
    // Hangup sets all bits of want.
    close(p[1]);
    FdWait hup = {p[0], WAIT_READ | WAIT_WRITE, 0};
    r = rt_wait(&hup, 1, 1000);
    CHECK(r == 1 && hup.ready == (WAIT_READ | WAIT_WRITE), "outside hup");
    close(p[0]);
    printf("1. outside rt_wait_poll OK\n");
}

static void test_1000_concurrent(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, false, false, -1);
    wait_listening(port);

    enum { N = 1000 };
    int fds[N];
    for (int i = 0; i < N; i++) {
        fds[i] = tcp_connect(port);
        CHECK(fds[i] >= 0, "connect 1000");
        char req[128];
        int n = snprintf(req, sizeof req, "GET /wait/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i);
        write_full(fds[i], req, (size_t)n);
    }
    wait_stats_contains(port, "waiting=1000 arena=64 heap=936");

    char buf[1024];
    http_get_close(port, "/wake_all", buf, sizeof buf);
    CHECK(strstr(buf, "woken=1000") != NULL, "woken=1000");

    for (int i = 0; i < N; i++) {
        ssize_t got = read_all_timeout(fds[i], buf, sizeof buf, 15000);
        close(fds[i]);
        char expect[128];
        snprintf(expect, sizeof expect, "ok-%d:item-%d-chk-%d", i, i, i * 17 + 31);
        if (got <= 0 || !strstr(buf, "200 OK") || !strstr(buf, expect)) {
            fprintf(stderr, "CORO FAIL: client %d bad resp: %s\n", i, buf);
            _exit(1);
        }
    }
    stop_and_reap(pid);
    printf("2. 1000 concurrent waiting routes (64 arena + 936 heap fallback, 0 fd leaks) OK\n");
}

static void test_gc_under_suspend(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, false, false, -1);
    wait_listening(port);

    enum { N = 200 };
    int fds[N];
    for (int i = 0; i < N; i++) {
        fds[i] = tcp_connect(port);
        CHECK(fds[i] >= 0, "connect gc");
        char req[128];
        int n = snprintf(req, sizeof req, "GET /gcwait/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i);
        write_full(fds[i], req, (size_t)n);
    }
    wait_stats_contains(port, "waiting=200");

    char buf[1024];
    for (int c = 0; c < 20; c++) {
        http_get_close(port, "/gc_churn", buf, sizeof buf);
        CHECK(strstr(buf, "churned") != NULL, "gc_churn");
    }

    http_get_close(port, "/wake_all", buf, sizeof buf);
    CHECK(strstr(buf, "woken=200") != NULL, "woken=200");

    for (int i = 0; i < N; i++) {
        ssize_t got = read_all_timeout(fds[i], buf, sizeof buf, 15000);
        close(fds[i]);
        char expect[64];
        snprintf(expect, sizeof expect, "gcok-%d", i);
        if (got <= 0 || !strstr(buf, "200 OK") || !strstr(buf, expect)) {
            fprintf(stderr, "CORO FAIL: gc client %d bad resp: %s\n", i, buf);
            _exit(1);
        }
    }
    stop_and_reap(pid);
    printf("3. 200 suspended routes across 200+ forced GCs (stack + held-arena roots) OK\n");
}

static void test_overflow_isolation(void) {
    int port = pick_port();
#ifdef HARNESS_ASAN
    bool guard = false;
#else
    bool guard = true;
#endif
    pid_t pid = start_server_child(port, false, guard, -1);
    wait_listening(port);

    enum { N = 50 };
    int fds[N];
    for (int i = 0; i < N; i++) {
        fds[i] = tcp_connect(port);
        CHECK(fds[i] >= 0, "connect ovf");
        char req[128];
        int n = snprintf(req, sizeof req, "GET /wait/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i);
        write_full(fds[i], req, (size_t)n);
    }
    wait_stats_contains(port, "waiting=50");

    char buf[1024];
    http_get_close(port, "/overflow_limit", buf, sizeof buf);
    CHECK(strstr(buf, "500 Internal Server Error") != NULL, "overflow_limit 500");

#ifndef HARNESS_ASAN
    // Test real hardware guard-page SIGSEGV/SIGBUS unwinding TWICE in a row!
    for (int k = 0; k < 2; k++) {
        http_get_close(port, "/overflow_guard", buf, sizeof buf);
        CHECK(strstr(buf, "500 Internal Server Error") != NULL, "overflow_guard 500");
    }
#endif

    // Verify all 50 suspended routes are completely unharmed!
    wait_stats_contains(port, "waiting=50");
    http_get_close(port, "/wake_all", buf, sizeof buf);
    CHECK(strstr(buf, "woken=50") != NULL, "woken=50");
    for (int i = 0; i < N; i++) {
        ssize_t got = read_all_timeout(fds[i], buf, sizeof buf, 15000);
        close(fds[i]);
        char expect[128];
        snprintf(expect, sizeof expect, "ok-%d:item-%d-chk-%d", i, i, i * 17 + 31);
        CHECK(got > 0 && strstr(buf, "200 OK") && strstr(buf, expect), "peer survived overflow");
    }
    stop_and_reap(pid);
#ifdef HARNESS_ASAN
    printf("4. stack overflow isolation (prologue limit + 50 peers survive) OK\n");
#else
    printf("4. stack overflow isolation (prologue limit + 2x real guard-page SIGSEGV/SIGBUS + 50 peers survive) OK\n");
#endif
}

static void test_sigterm_cancel(void) {
    int rep[2];
    CHECK(pipe(rep) == 0, "rep pipe");
    int port = pick_port();
    pid_t pid = start_server_child(port, false, false, rep[1]);
    close(rep[1]);
    wait_listening(port);

    enum { N = 5 };
    int fds[N];
    for (int i = 0; i < N; i++) {
        fds[i] = tcp_connect(port);
        CHECK(fds[i] >= 0, "connect cancel");
        char req[128];
        int n = snprintf(req, sizeof req, "GET /wait_cancel/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i);
        write_full(fds[i], req, (size_t)n);
    }
    int fast_fd = tcp_connect(port);
    CHECK(fast_fd >= 0, "connect fast");
    const char *freq = "GET /fast_wait HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
    write_full(fast_fd, freq, strlen(freq));

    wait_stats_contains(port, "waiting=6");
    i64 t0 = rt_now();
    kill(pid, SIGTERM);

    char buf[1024];
    ssize_t fgot = read_all_timeout(fast_fd, buf, sizeof buf, 5000);
    close(fast_fd);
    CHECK(fgot > 0 && strstr(buf, "200 OK") && strstr(buf, "fast-done"), "fast_wait finished during grace");

    for (int i = 0; i < N; i++) {
        ssize_t got = read_all_timeout(fds[i], buf, sizeof buf, 5000);
        close(fds[i]);
        CHECK(got == 0, "cancelled route closed without response");
    }
    int st = 0;
    CHECK(waitpid(pid, &st, 0) == pid && WIFEXITED(st) && WEXITSTATUS(st) == 0, "sigterm child exit 0");
    i64 dt_ms = (rt_now() - t0) / 1000000LL;
    CHECK(dt_ms >= 800 && dt_ms < 4000, "sigterm ~1s grace window");

    char rbuf[2048];
    ssize_t rgot = read_all_timeout(rep[0], rbuf, sizeof rbuf, 1000);
    close(rep[0]);
    CHECK(rgot > 0, "cancel report non-empty");
    for (int i = 0; i < N; i++) {
        char expect[128];
        snprintf(expect, sizeof expect, "id=%d res=-1 why=the service stops\n", i);
        if (!strstr(rbuf, expect)) {
            fprintf(stderr, "CORO FAIL: missing '%s' in:\n%s\n", expect, rbuf);
            _exit(1);
        }
    }
    printf("5. SIGTERM 1s grace + cancel (-1 + 'the service stops') OK\n");
}

static void test_client_disconnect(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, false, false, -1);
    wait_listening(port);

    enum { N = 20 };
    int fds[N];
    for (int i = 0; i < N; i++) {
        fds[i] = tcp_connect(port);
        CHECK(fds[i] >= 0, "connect disc");
        char req[128];
        int n = snprintf(req, sizeof req, "GET /wait/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i);
        write_full(fds[i], req, (size_t)n);
    }
    wait_stats_contains(port, "waiting=20");

    for (int i = 0; i < N; i++) {
        if (i >= 10) {
            struct linger lg = {1, 0}; // TCP RST
            setsockopt(fds[i], SOL_SOCKET, SO_LINGER, &lg, sizeof lg);
        }
        close(fds[i]);
    }
    usleep(80000);
    char buf[1024];
    http_get_close(port, "/wake_all", buf, sizeof buf);
    CHECK(strstr(buf, "woken=20") != NULL, "woken=20 after disconnect");
    wait_stats_contains(port, "waiting=0");
    wait_stats_contains(port, "completed=20");
    stop_and_reap(pid);
    printf("6. client disconnect mid-wait (clean close + RST, routes finish & release stack/arena) OK\n");
}

static void test_data_sync_and_edge_waits(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, true, false, -1);
    wait_listening(port);

    char buf[8192];
    // 7a: rt_wait edge cases inside a route
    http_get_close(port, "/wait_edges", buf, sizeof buf);
    CHECK(strstr(buf, "200 OK") && strstr(buf, "edges-ok"), "wait_edges");

    // 7b: Pipelined response queue FIFO ordering (POST tx1 + 404 + POST tx2 + 400)
    int c1 = tcp_connect(port);
    CHECK(c1 >= 0, "c1");
    const char *pipe1 =
        "POST /tx/1 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\n\r\n"
        "GET /missing HTTP/1.1\r\nHost: localhost\r\n\r\n"
        "POST /tx/2 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\n\r\n"
        "BAD LINE\r\n\r\n";
    write_full(c1, pipe1, strlen(pipe1));
    ssize_t g1 = read_all_timeout(c1, buf, sizeof buf, 5000);
    close(c1);
    CHECK(g1 > 0, "c1 resp");
    char *p1 = strstr(buf, "tx-1");
    char *p2 = strstr(buf, "404 Not Found");
    char *p3 = strstr(buf, "tx-2");
    char *p4 = strstr(buf, "400 Bad Request");
    if (!p1 || !p2 || !p3 || !p4 || !(p1 < p2 && p2 < p3 && p3 < p4)) {
        fprintf(stderr, "CORO FAIL: FIFO order broken:\n%s\n", buf);
        _exit(1);
    }

    // 7c: 100 Continue must NOT overtake a queued answer
    int c2 = tcp_connect(port);
    CHECK(c2 >= 0, "c2");
    const char *pipe2 =
        "POST /tx/3 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\n\r\n"
        "POST /echo HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 5\r\nConnection: close\r\n\r\n";
    write_full(c2, pipe2, strlen(pipe2));
    // Read until we have both tx-3 and 100 Continue
    size_t got2 = 0;
    buf[0] = 0;
    for (int i = 0; i < 200; i++) {
        struct pollfd pfd = {c2, POLLIN, 0};
        if (poll(&pfd, 1, 20) > 0) {
            ssize_t r = read(c2, buf + got2, sizeof buf - 1 - got2);
            if (r <= 0) break;
            got2 += (size_t)r;
            buf[got2] = 0;
            if (strstr(buf, "100 Continue")) break;
        }
    }
    char *q1 = strstr(buf, "tx-3");
    char *q2 = strstr(buf, "100 Continue");
    if (!q1 || !q2 || !(q1 < q2)) {
        fprintf(stderr, "CORO FAIL: 100-continue overtook tx-3:\n%s\n", buf);
        _exit(1);
    }
    write_full(c2, "hello", 5);
    ssize_t g2b = read_all_timeout(c2, buf, sizeof buf, 5000);
    close(c2);
    CHECK(g2b > 0 && strstr(buf, "200 OK") && strstr(buf, "hello"), "echo after 100-continue");

    // 7d: data_sync() == -1 rewrites lost answer to 500, keeps non-lost answer on the SAME -1 pass,
    // and resumes ALL waiting coroutines with -1 + exact rt_wait_why BEFORE any pipelined new route runs!
    int w0 = tcp_connect(port), w1 = tcp_connect(port);
    CHECK(w0 >= 0 && w1 >= 0, "w0/w1");
    // Pipeline GET /after_reload right behind GET /wait_reload/0 (frozen while w0 waits!)
    const char *wr0 =
        "GET /wait_reload/0 HTTP/1.1\r\nHost: localhost\r\n\r\n"
        "GET /after_reload HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
    const char *wr1 = "GET /wait_reload/1 HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
    write_full(w0, wr0, strlen(wr0));
    write_full(w1, wr1, strlen(wr1));
    wait_stats_contains(port, "waiting=2");

    // Pipeline tx_keep (seq 10, NOT lost) + tx_lose (seq 11, LOST, triggers data_sync==-1) on one conn
    int cl = tcp_connect(port);
    CHECK(cl >= 0, "cl");
    const char *lose_pipe =
        "POST /tx_keep HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\n\r\n"
        "POST /tx_lose HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
    write_full(cl, lose_pipe, strlen(lose_pipe));

    char bl[4096], bw0[4096], bw1[2048];
    CHECK(read_all_timeout(cl, bl, sizeof bl, 5000) > 0, "cl resp");
    CHECK(read_all_timeout(w0, bw0, sizeof bw0, 5000) > 0, "w0 resp");
    CHECK(read_all_timeout(w1, bw1, sizeof bw1, 5000) > 0, "w1 resp");
    close(cl);
    close(w0);
    close(w1);

    char *lkept = strstr(bl, "kept");
    char *l500 = strstr(bl, "500 Internal Server Error");
    char *lerr = strstr(bl, "internal error");
    if (!lkept || !l500 || !lerr || !(lkept < l500)) {
        fprintf(stderr, "CORO FAIL: kept/lost tx bad:\n%s\n", bl);
        _exit(1);
    }
    char *w0_500 = strstr(bw0, "500 Internal Server Error");
    char *w0_aft = strstr(bw0, "after-reload");
    if (!w0_500 || !w0_aft || !(w0_500 < w0_aft)) {
        fprintf(stderr, "CORO FAIL: w0 500 + after-reload bad:\n%s\n", bw0);
        _exit(1);
    }
    CHECK(strstr(bw1, "500 Internal Server Error") != NULL, "w1 failed 500 after reload");

    http_get_close(port, "/reload_report", buf, sizeof buf);
    char *ew0 = strstr(buf, "w0=ok;");
    char *ew1 = strstr(buf, "w1=ok;");
    char *eaft = strstr(buf, "after;");
    if (!ew0 || !ew1 || !eaft || !(ew0 < eaft && ew1 < eaft)) {
        fprintf(stderr, "CORO FAIL: reload resume order wrong: %s\n", buf);
        _exit(1);
    }

    stop_and_reap(pid);
    printf("7. data_sync FIFO queue + 100-continue + data_sync==-1 reload + rt_wait edges OK\n");
}

static int tcp_connect_rcv(int port, int rcvbuf) {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    if (s < 0) return -1;
    int one = 1;
    setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    if (rcvbuf > 0) setsockopt(s, SOL_SOCKET, SO_RCVBUF, &rcvbuf, sizeof rcvbuf);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = htons((uint16_t)port);
    if (connect(s, (struct sockaddr *)&sa, sizeof sa) < 0) {
        close(s);
        return -1;
    }
    return s;
}

static void test_pipeline_and_stream_reload(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, true, false, -1);
    wait_listening(port);
    char buf[4096];

    // F1a: pipelined sync req1 + waiting req2 -> req1 MUST flush immediately (< 350ms), not wait for req2!
    {
        int s = tcp_connect(port);
        CHECK(s >= 0, "f1a connect");
        const char *req =
            "GET /fast_sync HTTP/1.1\r\nHost: localhost\r\n\r\n"
            "GET /wait_ms/800 HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
        write_full(s, req, strlen(req));
        struct pollfd pfd = {s, POLLIN, 0};
        int pr = poll(&pfd, 1, 350);
        CHECK(pr > 0, "F1a req1 trapped in c->out while req2 waits");
        ssize_t n = read(s, buf, sizeof buf - 1);
        CHECK(n > 0, "F1a read");
        buf[n] = 0;
        CHECK(strstr(buf, "FAST-SYNC") != NULL, "F1a req1 body");
        read_all_timeout(s, buf, sizeof buf, 3000);
        close(s);
    }

    // F1b: partial write (4 MB, poll_w=true) on req1 + waiting req2 -> req1 drains promptly AND no CPU busy-spin!
    {
        http_get_close(port, "/cpu_ms", buf, sizeof buf);
        long long c0 = atoll(strstr(buf, "cpu_ms=") + 7);
        int s = tcp_connect_rcv(port, 65536);
        CHECK(s >= 0, "f1b connect");
        const char *r1 = "GET /big4m HTTP/1.1\r\nHost: localhost\r\n\r\n";
        write_full(s, r1, strlen(r1));
        usleep(80000);
        const char *r2 = "GET /wait_ms/500 HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
        write_full(s, r2, strlen(r2));
        usleep(40000);
        size_t drained = 0;
        for (;;) {
            struct pollfd pfd = {s, POLLIN, 0};
            if (poll(&pfd, 1, 50) <= 0) break;
            char tmp[65536];
            ssize_t n = read(s, tmp, sizeof tmp);
            if (n <= 0) break;
            drained += (size_t)n;
        }
        usleep(300000);
        size_t after = 0;
        for (;;) {
            struct pollfd pfd = {s, POLLIN, 0};
            if (poll(&pfd, 1, 1500) <= 0) break;
            char tmp[65536];
            ssize_t n = read(s, tmp, sizeof tmp);
            if (n <= 0) break;
            after += (size_t)n;
        }
        close(s);
        http_get_close(port, "/cpu_ms", buf, sizeof buf);
        long long c1 = atoll(strstr(buf, "cpu_ms=") + 7);
        long long dcpu = c1 - c0;
        if (drained < 4 * 1024 * 1024 || dcpu > 200) {
            fprintf(stderr, "CORO FAIL F1b: drained=%zu after=%zu dcpu=%lldms\n", drained, after, dcpu);
            _exit(1);
        }
    }

    // F2: data_lost(seq) == true before stream_begin -> must answer 500 on keep-alive (never hang)!
    {
        int s = tcp_connect(port);
        CHECK(s >= 0, "f2 connect");
        const char *req = "GET /ev_first_lost HTTP/1.1\r\nHost: localhost\r\n\r\n";
        write_full(s, req, strlen(req));
        ssize_t g = read_all_timeout(s, buf, sizeof buf, 1000);
        close(s);
        CHECK(g > 0 && strstr(buf, "500 Internal Server Error") != NULL && strstr(buf, "internal error") != NULL,
            "F2 data_lost before stream_begin must return 500");
    }

    // F3a: sleep(3.0) in wait_sync when data_sync() == -1 (non-lost) -> must abort immediately (< 500ms)!
    {
        int s = tcp_connect(port);
        CHECK(s >= 0, "f3a connect");
        const char *req = "GET /ev_sleep_reload HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
        i64 t0 = rt_now();
        write_full(s, req, strlen(req));
        read_all_timeout(s, buf, sizeof buf, 4000);
        i64 dt = (rt_now() - t0) / 1000000LL;
        close(s);
        if (dt >= 500) {
            fprintf(stderr, "CORO FAIL F3a: sleep after reload took %lldms\n", (long long)dt);
            _exit(1);
        }
    }

    // F3b: a long SSE send blocked in stream_flush (wait_write) aborted immediately on data_sync() == -1!
    {
        int s = tcp_connect_rcv(port, 65536);
        CHECK(s >= 0, "f3b connect");
        const char *req = "GET /ev_flood HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
        write_full(s, req, strlen(req));
        usleep(120000);
        http_get_close(port, "/trigger_sync_fail", buf, sizeof buf);
        usleep(100000);
        size_t total = 0;
        for (;;) {
            struct pollfd pfd = {s, POLLIN, 0};
            if (poll(&pfd, 1, 300) <= 0) break;
            char tmp[65536];
            ssize_t n = read(s, tmp, sizeof tmp);
            if (n <= 0) break;
            total += (size_t)n;
        }
        close(s);
        if (total >= FLOOD) {
            fprintf(stderr, "CORO FAIL F3b: stream_flush pumped all %zu bytes after data_sync==-1\n", total);
            _exit(1);
        }
    }

    stop_and_reap(pid);
    printf("8. pipelined flush + zero-spin poll_w + stream reload (F1/F2/F3 regressions) OK\n");
}

static void test_hashes(void) {
    int port = pick_port();
    pid_t pid = start_server_child(port, true, false, -1);
    wait_listening(port);
    enum { N = 12 };
    int fds[N];
    char buf[1024], req[128];
    for (int again = 0; again < 2; again++) { // the second time the service stops while they wait
        for (int i = 0; i < N; i++) {
            fds[i] = tcp_connect(port);
            CHECK(fds[i] >= 0, "connect hash");
            int n = snprintf(req, sizeof req, "GET /hash%s/%d HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n", i % 2 ? "" : "_arena", i);
            write_full(fds[i], req, (size_t)n);
        }
        for (int c = 0; c < 10; c++) {
            http_get_close(port, "/gc_churn", buf, sizeof buf);
            CHECK(strstr(buf, "churned") != NULL, "gc_churn");
        }
        http_get_close(port, "/trigger_sync_fail", buf, sizeof buf); // they have read nothing that is gone: they begin again
        CHECK(strstr(buf, "RELOAD-TRIGGERED") != NULL, "sync fail");
        close(fds[1]); // the client of a waiting hash goes away
        if (again) kill(pid, SIGTERM);
        for (int i = 0; i < N; i++) {
            if (i == 1) continue;
            ssize_t got = read_all_timeout(fds[i], buf, sizeof buf, 60000);
            close(fds[i]);
            snprintf(req, sizeof req, "hash-%d:pbkdf2-sha256$600000$", i);
            CHECK(again ? got == 0 || strstr(buf, req) : got > 0 && strstr(buf, "200 OK") && strstr(buf, req), "hash answer");
        }
    }
    stop_and_reap(pid);
    printf("9. runs that are left for a hash and begin again, with GCs, a lost change, a client that goes and a stop OK\n");
}

int main(void) {
    signal(SIGPIPE, SIG_IGN);
    raise_nofile();
    volatile int anchor = 0;
    init_runtime_gc((void *)&anchor);

    test_outside_wait();
    test_1000_concurrent();
    test_gc_under_suspend();
    test_overflow_isolation();
    test_sigterm_cancel();
    test_client_disconnect();
    test_data_sync_and_edge_waits();
    test_pipeline_and_stream_reload();
    test_hashes();

    printf("CORO OK\n");
    return 0;
}
