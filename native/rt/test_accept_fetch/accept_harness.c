// Independent acceptance test harness for fetch.c, dns.c, and wait.c.
// Supports:
//   req                                    execute hex-encoded requests from stdin, report fd & pool counts
//   dns RESOLV HOSTS TIMEOUT NAME...       execute dns_lookup, report results & fd counts
//   netstop MODE URL TIMEOUT [DELAY_MS]    cancel via rt_wait returning -1, verify no second wait & no fd leak
//   changed URL [fake]                     verify rt_fetch_changed refuses fetch (live and fake modes)
//   wire                                   run converse() on in-memory Wire payloads, report peak bytes & result
//   concurrent PORTS TOTAL TIMEOUT_N STOP_N  1,000+ concurrent routes with 64-arena limit + heap fallback,
//                                          mid-wait timeouts, mid-wait NET_STOP cancellations, fd & stack checks
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/event.h>
#else
#include <sys/epoll.h>
#endif

#include "../fetch.c"

#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif

#ifdef ASAN
const char *__asan_default_options(void) { return "detect_leaks=0"; }
#endif

// --- arena & allocation accounting ---

typedef struct Arena {
    u8 *base;
    u64 used, cap;
    void **blocks;
    size_t n, bcap;
    bool in_use;
    struct Arena *next;
} Arena;

#define ARENA_SIZE ((u64)64 << 20) // 64 MB per standalone arena
#define FIXED_ARENAS 64
static Arena *cur, *freed;
static u64 req_alloc_bytes, heap_alloc_bytes;
bool rt_arena_on;

static Arena *arena_take_sized(u64 cap) {
    Arena *a = freed;
    if (a && a->cap == cap) {
        freed = a->next;
        a->next = 0;
        return a;
    }
    a = calloc(1, sizeof *a);
    a->cap = cap;
#ifndef ASAN
    a->base = mmap(0, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (a->base == MAP_FAILED) perror("mmap"), exit(2);
#endif
    return a;
}

static void arena_give(Arena *a) {
    if (!a) return;
#ifdef ASAN
    for (size_t i = 0; i < a->n; i++) free(a->blocks[i]);
    a->n = 0;
#else
    if (a->used) memset(a->base, 0xDD, a->used);
#endif
    a->used = 0;
    a->in_use = false;
    a->next = freed;
    freed = a;
}

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (!rt_arena_on || !cur) {
        heap_alloc_bytes += size;
        return calloc(1, size ? size : 1);
    }
    req_alloc_bytes += size;
#ifdef ASAN
    if (cur->n == cur->bcap) {
        cur->bcap = cur->bcap ? 2 * cur->bcap : 256;
        cur->blocks = realloc(cur->blocks, cur->bcap * sizeof(void *));
    }
    cur->used += size;
    return cur->blocks[cur->n++] = calloc(1, size ? size : 1);
#else
    u64 aligned = (size + 15) & ~(u64)15;
    if (cur->used + aligned > cur->cap) {
        rt_arena_on = false;
        failc("arena full");
    }
    void *p = cur->base + cur->used;
    cur->used += aligned;
    return memset(p, 0, aligned);
#endif
}

// --- runtime stubs ---

static jmp_buf *try_top;
static Str *caught;

_Noreturn void fail(Str *m) {
    if (!try_top) {
        fprintf(stderr, "runtime error: %.*s\n", (int)m->len, m->p);
        exit(1);
    }
    caught = m;
    longjmp(*try_top, 1);
}
_Noreturn void failc(const char *m) { fail(str_c(m)); }

static Str *vformat(const char *f, va_list ap) {
    Buf b = {0};
    char t[32];
    for (; *f; f++) {
        if (*f != '%') {
            buf_add(&b, (const u8 *)f, 1);
            continue;
        }
        if (*++f == 'd') snprintf(t, sizeof t, "%lld", (long long)va_arg(ap, i64)), buf_c(&b, t);
        else if (*f == 's') buf_str(&b, va_arg(ap, Str *));
        else if (*f == 'c') buf_c(&b, va_arg(ap, const char *));
        else buf_add(&b, (const u8 *)f, 1);
    }
    return buf_done(&b);
}
Str *rt_sprintf(const char *f, ...) {
    va_list ap;
    va_start(ap, f);
    Str *s = vformat(f, ap);
    va_end(ap);
    return s;
}
_Noreturn void failf(const char *f, ...) {
    va_list ap;
    va_start(ap, f);
    Str *s = vformat(f, ap);
    va_end(ap);
    fail(s);
}
Str *showInt(i64 v) { return rt_sprintf("%d", v); }
Str *showBool(i64 v) { return v ? S("true") : S("false"); }
_Noreturn void badIndex(i64 i, i64 n) { failf("index %d of %d", i, n); }
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { return a / b; }
i64 imod(i64 a, i64 b) { return a % b; }

// --- fd & pool accounting ---

static int count_open_fds(int limit) {
    int n = 0;
    for (int fd = 0; fd < limit; fd++) {
        if (fcntl(fd, F_GETFD) != -1) n++;
    }
    return n;
}

static void drain_pool(void) {
    while (pooled > 0) pool_remove(pooled - 1, true);
}

// --- hex I/O ---

static Str *unhex(const char *s) {
    if (!s || s[0] == '-') return S("");
    size_t n = strlen(s) / 2;
    u8 *b;
    Str *r = str_buf((i64)n, &b);
    for (i64 i = 0; i < r->len; i++) {
        i64 hi = hexval((u8)s[2 * i]), lo = hexval((u8)s[2 * i + 1]);
        b[i] = (u8)((hi < 0 ? 0 : hi) << 4 | (lo < 0 ? 0 : lo));
    }
    return r;
}

static void hex_out(Str *s) {
    if (!s || !s->len) {
        putchar('-');
        return;
    }
    for (i64 i = 0; i < s->len; i++) {
        putchar("0123456789abcdef"[s->p[i] >> 4]);
        putchar("0123456789abcdef"[s->p[i] & 15]);
    }
}

static int by_text(const void *a, const void *b) { return (int)strCmp(*(Str **)a, *(Str **)b); }

static char *line;
static size_t line_cap;

static char *next_input(void) {
    ssize_t n = getline(&line, &line_cap, stdin);
    if (n <= 0) return 0;
    if (line[n - 1] == '\n') line[n - 1] = 0;
    return line;
}

static char *field_of(char **p) {
    char *s = strsep(p, " ");
    return s ? s : "-";
}

// --- mode: req ---

static void mode_req(void) {
    int base_fds = count_open_fds(4096);
    while (next_input()) {
        if (!strcmp(line, "DRAIN")) {
            drain_pool();
            int cur_fds = count_open_fds(4096);
            printf("DRAINED fds=%d delta=%d pooled=%lld\n", cur_fds, cur_fds - base_fds, (long long)pooled);
            fflush(stdout);
            continue;
        }
        if (!strcmp(line, "FDS")) {
            int cur_fds = count_open_fds(4096);
            printf("FDS fds=%d delta=%d pooled=%lld\n", cur_fds, cur_fds - base_fds, (long long)pooled);
            fflush(stdout);
            continue;
        }
        Arena *volatile a = cur = arena_take_sized(ARENA_SIZE);
        rt_arena_on = true;
        req_alloc_bytes = 0;
        jmp_buf jb;
        try_top = &jb;
        if (setjmp(jb)) {
            int cur_fds = count_open_fds(4096);
            printf("ERR fds_delta=%d pooled=%lld ", cur_fds - base_fds, (long long)pooled);
            hex_out(caught);
            putchar('\n');
        } else {
            char *p = line;
            Str *url = unhex(field_of(&p));
            Str *method = unhex(field_of(&p));
            Str *body = unhex(field_of(&p));
            f64 timeout = strtod(field_of(&p), 0);
            void *h = new_headers();
            while (p && *p) {
                Str *k = unhex(field_of(&p));
                Str *v = unhex(field_of(&p));
                map_set(h, (u64)k, (u64)v);
            }
            Response *r = fetch_(url, method, body, h, timeout);
            int cur_fds = count_open_fds(4096);
            printf("OK %lld fds_delta=%d pooled=%lld ", (long long)r->status, cur_fds - base_fds, (long long)pooled);
            hex_out(r->type);
            putchar(' ');
            hex_out(r->body);
            i64 n = *(i64 *)r->headers, k = 0;
            Str **keys = malloc((size_t)(n + 1) * sizeof *keys);
            for (i64 i = map_next(r->headers, 0, n); i >= 0; i = map_next(r->headers, i + 1, n)) keys[k++] = (Str *)map_key(r->headers, i);
            qsort(keys, (size_t)n, sizeof *keys, by_text);
            for (i64 i = 0; i < n; i++) {
                putchar(' ');
                hex_out(keys[i]);
                putchar(' ');
                hex_out((Str *)*map_find(r->headers, (u64)keys[i]));
            }
            putchar('\n');
            free(keys);
        }
        try_top = 0;
        fflush(stdout);
        arena_give(a);
    }
    drain_pool();
}

// --- mode: dns ---

static void mode_dns(int argc, char **argv) {
    dns_resolv_conf = argv[0];
    dns_hosts = argv[1];
    f64 secs = strtod(argv[2], 0);
    // Warm up /etc/hosts and /etc/resolv.conf cache before measuring fd baseline? No, read_cached closes its fd.
    int base_fds = count_open_fds(4096);
    for (int i = 3; i < argc; i++) {
        cur = arena_take_sized(ARENA_SIZE);
        rt_arena_on = true;
        NetAddr out[DNS_MAX];
        Str *why = S("?");
        i64 t0 = rt_now();
        i64 r = dns_lookup(str_c(argv[i]), t0 + (i64)(secs * 1e9), out, &why);
        i64 dt_ms = (rt_now() - t0) / 1000000;
        int delta = count_open_fds(4096) - base_fds;
        printf("%s ms=%lld fd_delta=%d", argv[i], (long long)dt_ms, delta);
        if (r == NET_TIMEOUT) printf(" TIMEOUT");
        else if (r == NET_STOP) printf(" STOP");
        else if (r <= 0) printf(" ERR %.*s", (int)why->len, why->p);
        else {
            printf(" OK");
            for (i64 k = 0; k < r; k++) {
                Str *s = net_show(&out[k], 0);
                printf(" %.*s", (int)s->len - 2, s->p);
            }
        }
        putchar('\n');
        arena_give(cur);
    }
}

// --- mode: netstop (checks rt_wait returning -1 at various points) ---

static int stop_trigger_call;
static int stop_call_count;
static int stop_calls_after_stop;
static bool stop_fired;
static i64 stop_delay_ms;
static i64 stop_t0;

static i64 stop_wait_fn(FdWait *w, i64 n, i64 ms) {
    if (stop_fired) {
        stop_calls_after_stop++;
        rt_wait_why = S("the service stops");
        return -1;
    }
    stop_call_count++;
    if (stop_trigger_call > 0 && stop_call_count >= stop_trigger_call) {
        stop_fired = true;
        rt_wait_why = S("the service stops");
        return -1;
    }
    if (stop_delay_ms >= 0) {
        i64 elapsed = (rt_now() - stop_t0) / 1000000;
        if (elapsed >= stop_delay_ms) {
            stop_fired = true;
            rt_wait_why = S("the service stops");
            return -1;
        }
        i64 rem = stop_delay_ms - elapsed;
        if (ms > rem) ms = rem;
        i64 r = rt_wait_poll(w, n, ms);
        if ((rt_now() - stop_t0) / 1000000 >= stop_delay_ms && r == 0) {
            stop_fired = true;
            rt_wait_why = S("the service stops");
            return -1;
        }
        return r;
    }
    return rt_wait_poll(w, n, ms);
}

static void mode_netstop(int argc, char **argv) {
    // argv: TRIGGER_CALL DELAY_MS URL TIMEOUT
    // TRIGGER_CALL > 0: return -1 on Nth rt_wait call. DELAY_MS >= 0: return -1 after DELAY_MS.
    stop_trigger_call = atoi(argv[0]);
    stop_delay_ms = atoll(argv[1]);
    Str *url = str_c(argv[2]);
    f64 timeout = strtod(argv[3], 0);
    int base_fds = count_open_fds(4096);
    cur = arena_take_sized(ARENA_SIZE);
    rt_arena_on = true;
    stop_t0 = rt_now();
    stop_call_count = 0;
    stop_calls_after_stop = 0;
    stop_fired = false;
    rt_wait_loop = stop_wait_fn;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) {
        drain_pool();
        int delta = count_open_fds(4096) - base_fds;
        printf("ERR fd_delta=%d waits=%d calls_after_stop=%d msg=%.*s\n",
               delta, stop_call_count, stop_calls_after_stop, (int)caught->len, caught->p);
    } else {
        Response *r = fetch_(url, S("GET"), S(""), new_headers(), timeout);
        drain_pool();
        int delta = count_open_fds(4096) - base_fds;
        printf("OK %lld fd_delta=%d waits=%d calls_after_stop=%d\n",
               (long long)r->status, delta, stop_call_count, stop_calls_after_stop);
    }
    try_top = 0;
    arena_give(cur);
}

// --- mode: changed ---

static i64 always_changed(void) { return 1; }
static i64 never_changed(void) { return 0; }

static void mode_changed(int argc, char **argv) {
    Str *url = str_c(argv[0]);
    bool use_fake = argc > 1 && !strcmp(argv[1], "fake");
    int base_fds = count_open_fds(4096);
    cur = arena_take_sized(ARENA_SIZE);
    rt_arena_on = true;
    if (use_fake) {
        rt_fetch_test();
        fake_fetch_(S("http://"), S("ok"), 200, S("text/plain"), new_headers());
    }
    rt_fetch_changed = always_changed;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) {
        int delta = count_open_fds(4096) - base_fds;
        printf("REFUSED fd_delta=%d msg=%.*s\n", delta, (int)caught->len, caught->p);
    } else {
        Response *r = fetch_(url, S("GET"), S(""), new_headers(), 2.0);
        printf("ALLOWED status=%lld\n", (long long)r->status);
    }
    // Now reset changed to 0 and verify it works again
    rt_fetch_changed = never_changed;
    if (setjmp(jb)) {
        printf("AFTER_CLEAR ERR msg=%.*s\n", (int)caught->len, caught->p);
    } else {
        Response *r = fetch_(url, S("GET"), S(""), new_headers(), 2.0);
        printf("AFTER_CLEAR OK status=%lld\n", (long long)r->status);
    }
    try_top = 0;
    drain_pool();
    arena_give(cur);
}

// --- mode: wire (in-memory converse with memory/arena accounting) ---

typedef struct MemWire {
    const u8 *p;
    i64 n, at;
    i64 chunk_sz; // max bytes per read (0 = all)
    int end_mode; // 0 = EOF, 1 = WIRE_CUT, 2 = ECONNRESET once then EOF
    bool reset_sent;
} MemWire;

static i64 mw_start(Wire *w) { (void)w; return 0; }
static i64 mw_read(Wire *w, u8 *p, i64 n) {
    MemWire *m = w->state;
    if (m->at == m->n) {
        if (m->end_mode == 1) return WIRE_CUT;
        if (m->end_mode == 2 && !m->reset_sent) {
            m->reset_sent = true;
            return -(rt_os ? 54 : 104);
        }
        return 0;
    }
    i64 k = m->n - m->at;
    if (m->chunk_sz > 0 && k > m->chunk_sz) k = m->chunk_sz;
    if (k > n) k = n;
    memcpy(p, m->p + m->at, (size_t)k);
    m->at += k;
    return k;
}
static i64 mw_write(Wire *w, const u8 *p, i64 n) { (void)w; (void)p; return n; }
static void mw_close(Wire *w) { (void)w; }

static void mode_wire(void) {
    // Each line: METHOD END_MODE CHUNK_SZ ARENA_MB HEX_PAYLOAD
    while (next_input()) {
        char *p = line;
        char *volatile method = field_of(&p);
        int volatile end_mode = atoi(field_of(&p));
        i64 volatile chunk_sz = atoll(field_of(&p));
        i64 arena_mb = atoll(field_of(&p));
        Str *volatile bytes = unhex(field_of(&p));
        Arena *volatile a = cur = arena_take_sized((u64)arena_mb << 20);
        rt_arena_on = true;
        req_alloc_bytes = 0;
        jmp_buf jb;
        try_top = &jb;
        if (setjmp(jb)) {
            printf("CRASH alloc=%llu msg=%.*s\n", (unsigned long long)req_alloc_bytes, (int)caught->len, caught->p);
        } else {
            MemWire mw = {bytes->p, bytes->len, 0, chunk_sz, end_mode, false};
            Http *h = rt_alloc(sizeof(Http), SCAN);
            h->until = rt_now() + 20 * SECOND;
            h->local = S("L"), h->remote = S("R");
            h->w = (Wire){.fd = -1, .state = &mw, .start = mw_start, .read = mw_read, .write = mw_write, .close = mw_close};
            Response *res = 0;
            Str *why = 0;
            const char *mname = method;
            i64 r = converse(h, S("GET / HTTP/1.1\r\n\r\n"), S(""), !strcmp(mname, "HEAD"), false, strcmp(mname, "HEAD") != 0, &res, &why);
            if (r == 1) {
                printf("OK %lld keep=%d body_len=%lld alloc=%llu\n", (long long)res->status, (int)h->keep, (long long)res->body->len, (unsigned long long)req_alloc_bytes);
            } else {
                printf("ERR alloc=%llu ", (unsigned long long)req_alloc_bytes);
                hex_out(why ? why : S("(null)"));
                putchar('\n');
            }
        }
        try_top = 0;
        fflush(stdout);
        arena_give(a);
    }
}

// --- mode: concurrent (1,000+ routes with 64-arena limit + heap fallback, timeouts, NET_STOP) ---

typedef struct Route {
    void *sp;
    u8 *stack;
    Arena *arena;
    bool on, alive, waiting;
    int kind; // 0 = normal, 1 = expect_timeout, 2 = expect_stop
    bool cancel_pending;
    bool ok;
    int calls_after_stop;
    jmp_buf *try_top;
    FdWait *w;
    i64 n, until;
    int id;
    char err_buf[160];
} Route;

#define CSTACK (256 << 10)
static Route *croutes, *cnow;
static void *cloop_sp;
static int cnroutes, calive, cpoller;
static i64 cports[64], cnports;
static i64 cmax_stack, cwaits;
static int cfixed_used, cfixed_peak, cheap_routes;
static Arena *cfixed_pool[FIXED_ARENAS];

void accept_switch_to(void **save, void *to);
#ifdef __APPLE__
#define ASYM "_accept_switch_to"
#else
#define ASYM "accept_switch_to"
#endif
__asm__(".text\n.globl " ASYM "\n.p2align 2\n" ASYM ":\n"
        "  sub sp, sp, #160\n  stp x19, x20, [sp]\n  stp x21, x22, [sp, #16]\n  stp x23, x24, [sp, #32]\n  stp x25, x26, [sp, #48]\n"
        "  stp x27, x28, [sp, #64]\n  stp x29, x30, [sp, #80]\n  stp d8, d9, [sp, #96]\n  stp d10, d11, [sp, #112]\n  stp d12, d13, [sp, #128]\n  stp d14, d15, [sp, #144]\n"
        "  mov x9, sp\n  str x9, [x0]\n  mov sp, x1\n"
        "  ldp x19, x20, [sp]\n  ldp x21, x22, [sp, #16]\n  ldp x23, x24, [sp, #32]\n  ldp x25, x26, [sp, #48]\n"
        "  ldp x27, x28, [sp, #64]\n  ldp x29, x30, [sp, #80]\n  ldp d8, d9, [sp, #96]\n  ldp d10, d11, [sp, #112]\n  ldp d12, d13, [sp, #128]\n  ldp d14, d15, [sp, #144]\n"
        "  add sp, sp, #160\n  ret\n");

static Arena *fixed_arena_acquire(void) {
    for (int i = 0; i < FIXED_ARENAS; i++) {
        if (!cfixed_pool[i]) {
            cfixed_pool[i] = arena_take_sized(4 << 20); // 4 MB per fixed route arena
        }
        if (!cfixed_pool[i]->in_use) {
            cfixed_pool[i]->in_use = true;
            cfixed_used++;
            if (cfixed_used > cfixed_peak) cfixed_peak = cfixed_used;
            return cfixed_pool[i];
        }
    }
    cheap_routes++;
    return 0; // wait.h DECISION #2: 65th+ route allocates from shared heap!
}

static void fixed_arena_release(Arena *a) {
    if (!a) return;
#ifdef ASAN
    for (size_t i = 0; i < a->n; i++) free(a->blocks[i]);
    a->n = 0;
#else
    if (a->used) memset(a->base, 0xDD, a->used);
#endif
    a->used = 0;
    a->in_use = false;
    cfixed_used--;
}

static void center(Route *r) {
    cnow = r;
    cur = r->arena;
    rt_arena_on = r->on;
    try_top = r->try_top;
    accept_switch_to(&cloop_sp, r->sp);
    cnow = 0;
}

static void cleave(Route *r) {
    r->arena = cur;
    r->on = rt_arena_on;
    r->try_top = try_top;
    accept_switch_to(&r->sp, cloop_sp);
}

static void cwatch(FdWait *w, int id, bool on) {
#ifdef __APPLE__
    struct kevent e[2];
    int n = 0;
    if (w->want & WAIT_READ) EV_SET(&e[n++], w->fd, EVFILT_READ, on ? EV_ADD : EV_DELETE, 0, 0, (void *)(intptr_t)id);
    if (w->want & WAIT_WRITE) EV_SET(&e[n++], w->fd, EVFILT_WRITE, on ? EV_ADD : EV_DELETE, 0, 0, (void *)(intptr_t)id);
    if (kevent(cpoller, e, n, 0, 0, 0) < 0) perror("kevent"), exit(2);
#else
    struct epoll_event e = {.events = (w->want & WAIT_READ ? EPOLLIN : 0) | (w->want & WAIT_WRITE ? EPOLLOUT : 0), .data.u64 = (u64)id << 32 | (u32)w->fd};
    if (epoll_ctl(cpoller, on ? EPOLL_CTL_ADD : EPOLL_CTL_DEL, (int)w->fd, &e) < 0) perror("epoll_ctl"), exit(2);
#endif
}

static i64 cloop_wait(FdWait *w, i64 n, i64 ms) {
    Route *r = cnow;
    if (n > WAIT_MAX) fprintf(stderr, "WAIT_MAX exceeded: %lld\n", (long long)n), exit(2);
    if (r->cancel_pending) {
        r->calls_after_stop++;
        rt_wait_why = S("the service stops");
        return -1;
    }
    for (i64 i = 0; i < n; i++) w[i].ready = 0, cwatch(&w[i], r->id, true);
    r->w = w, r->n = n, r->until = rt_now() + ms * 1000000, r->waiting = true, cwaits++;
    cleave(r);
    i64 k = 0;
    for (i64 i = 0; i < n; i++) cwatch(&w[i], r->id, false), k += w[i].ready != 0;
    if (r->cancel_pending) {
        rt_wait_why = S("the service stops");
        return -1;
    }
    return k;
}

static void cready(int id, i64 fd, i64 what) {
    Route *r = &croutes[id];
    for (i64 i = 0; i < r->n; i++)
        if (r->w[i].fd == fd) r->w[i].ready |= what & r->w[i].want;
}

static Str *mk_token(int id, int salt, i64 n) {
    u8 *b;
    Str *s = str_buf(n, &b);
    u32 x = (u32)id * 2654435761u + (u32)salt;
    for (i64 i = 0; i < n; i++) x = x * 1103515245u + 12345u, b[i] = (u8)('a' + (x >> 16) % 26);
    return s;
}

static void croute_body(Route *r) {
    Str *pre = mk_token(r->id, 99, 256);
    i64 port = cports[r->id % cnports];
    if (r->kind == 0) {
        // Normal route: 2 rounds, verify pre-wait string + body + echo header survive across 1,000 paused routes
        bool ok = true;
        for (int round = 0; round < 2; round++) {
            i64 size = 32 + (r->id * 73 + round * 19) % 4096;
            Str *url = rt_sprintf("http://127.0.0.1:%d/ok/%d/%d/%d", port, (i64)r->id, (i64)round, size);
            void *h = new_headers();
            map_set(h, (u64)S("X-Token"), (u64)pre);
            Response *a = fetch_(url, S("POST"), pre, h, 20.0);
            Str *echo = get(a->headers, "X-Echo");
            ok = ok && a->status == 200 && strEq(a->body, mk_token(r->id, round, size)) && strEq(echo, pre) && strEq(pre, mk_token(r->id, 99, 256));
        }
        r->ok = ok;
    } else if (r->kind == 1) {
        // Timeout route: server hangs; timeout must fire accurately
        Str *url = rt_sprintf("http://127.0.0.1:%d/hang/%d", port, (i64)r->id);
        jmp_buf inner;
        jmp_buf *prev = try_top;
        try_top = &inner;
        if (setjmp(inner)) {
            try_top = prev;
            r->ok = strEq(pre, mk_token(r->id, 99, 256)) && memcmp(caught->p, "fetch ", 6) == 0 && strstr((const char *)caught->p, "no answer within 0.35 seconds") != 0;
            if (!r->ok) snprintf(r->err_buf, sizeof r->err_buf, "unexpected timeout err: %.*s", (int)caught->len, caught->p);
        } else {
            fetch_(url, S("GET"), S(""), new_headers(), 0.35);
            try_top = prev;
            snprintf(r->err_buf, sizeof r->err_buf, "expected timeout, got OK");
            r->ok = false;
        }
    } else {
        // Stop/cancel route: server hangs; loop cancels with NET_STOP mid-wait
        Str *url = rt_sprintf("http://127.0.0.1:%d/hang/%d", port, (i64)r->id);
        jmp_buf inner;
        jmp_buf *prev = try_top;
        try_top = &inner;
        if (setjmp(inner)) {
            try_top = prev;
            r->ok = strEq(pre, mk_token(r->id, 99, 256)) && r->calls_after_stop == 0 && strstr((const char *)caught->p, "the service stops") != 0;
            if (!r->ok) snprintf(r->err_buf, sizeof r->err_buf, "bad stop: calls_after=%d err=%.*s", r->calls_after_stop, (int)caught->len, caught->p);
        } else {
            fetch_(url, S("GET"), S(""), new_headers(), 20.0);
            try_top = prev;
            snprintf(r->err_buf, sizeof r->err_buf, "expected NET_STOP, got OK");
            r->ok = false;
        }
    }
}

static _Noreturn void croute_main(void) {
    Route *r = cnow;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) {
        snprintf(r->err_buf, sizeof r->err_buf, "uncaught: %.*s", (int)caught->len, caught->p);
        r->ok = false;
    } else {
        croute_body(r);
    }
    i64 k = 0;
    while (k < CSTACK && r->stack[k] == 0xAA) k++;
    if (CSTACK - k > cmax_stack) cmax_stack = CSTACK - k;
    r->alive = false;
    calive--;
    fixed_arena_release(r->arena);
    r->arena = 0;
    cleave(r);
    abort();
}

static void start_croute(Route *r, int id, int kind) {
    r->id = id;
    r->kind = kind;
    r->stack = mmap(0, CSTACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (r->stack == MAP_FAILED) perror("mmap stack"), exit(2);
    memset(r->stack, 0xAA, CSTACK);
    u64 *frame = (u64 *)(r->stack + CSTACK - 160);
    memset(frame, 0, 160);
    frame[11] = (u64)croute_main;
    r->sp = frame;
    r->arena = fixed_arena_acquire();
    r->on = r->arena != 0;
    r->alive = true;
    calive++;
}

static void mode_concurrent(int argc, char **argv) {
    // argv: PORTS TOTAL TIMEOUT_N STOP_N
    for (char *p = argv[0], *s; (s = strsep(&p, ",")) && cnports < 64;) cports[cnports++] = atoi(s);
    int total = atoi(argv[1]), n_to = atoi(argv[2]), n_stop = atoi(argv[3]);
    int base_fds = count_open_fds(8192);
#ifdef __APPLE__
    cpoller = kqueue();
#else
    cpoller = epoll_create1(0);
#endif
    rt_wait_loop = cloop_wait;
    cnroutes = total;
    croutes = calloc((size_t)total, sizeof *croutes);
    i64 t0 = rt_now();
    for (int i = 0; i < total; i++) {
        int kind = i < n_to ? 1 : (i < n_to + n_stop ? 2 : 0);
        start_croute(&croutes[i], i, kind);
    }
    int peak_alive = 0, peak_waiting = 0;
    bool stops_sent = false;
    i64 stop_at = t0 + 250 * 1000000LL; // fire NET_STOP at 250 ms while routes are paused
    while (calive > 0) {
        if (calive > peak_alive) peak_alive = calive;
        int wcnt = 0;
        for (int i = 0; i < total; i++)
            if (croutes[i].alive && croutes[i].waiting) wcnt++;
        if (wcnt > peak_waiting) peak_waiting = wcnt;
        i64 now = rt_now(), first = now + 200 * 1000000LL;
        if (!stops_sent && n_stop > 0 && stop_at < first) first = stop_at;
        for (int i = 0; i < total; i++)
            if (croutes[i].alive && croutes[i].waiting && croutes[i].until < first) first = croutes[i].until;
        i64 ms = first <= now ? 0 : (first - now) / 1000000 + 1;
        // Start unstarted routes first before blocking in epoll/kqueue
        bool any_unstarted = false;
        for (int i = 0; i < total; i++)
            if (croutes[i].alive && !croutes[i].waiting) { any_unstarted = true; break; }
        if (any_unstarted) ms = 0;
#ifdef __APPLE__
        struct kevent e[512];
        struct timespec ts = {ms / 1000, ms % 1000 * 1000000};
        int n = kevent(cpoller, 0, 0, e, 512, &ts);
        for (int i = 0; i < n; i++) cready((int)(intptr_t)e[i].udata, (i64)e[i].ident, e[i].filter == EVFILT_READ ? WAIT_READ : WAIT_WRITE);
#else
        struct epoll_event e[512];
        int n = epoll_wait(cpoller, e, 512, (int)ms);
        for (int i = 0; i < n; i++)
            cready((int)(e[i].data.u64 >> 32), (u32)e[i].data.u64,
                   e[i].events & ~(EPOLLIN | EPOLLOUT) ? 3 : (e[i].events & EPOLLIN ? WAIT_READ : 0) | (e[i].events & EPOLLOUT ? WAIT_WRITE : 0));
#endif
        now = rt_now();
        if (!stops_sent && n_stop > 0 && now >= stop_at) {
            stops_sent = true;
            for (int i = 0; i < total; i++)
                if (croutes[i].alive && croutes[i].kind == 2) croutes[i].cancel_pending = true;
        }
        for (int i = 0; i < total; i++) {
            Route *r = &croutes[i];
            if (!r->alive) continue;
            bool go = !r->waiting || r->cancel_pending || now >= r->until;
            for (i64 k = 0; !go && k < r->n; k++) go = r->w[k].ready != 0;
            if (go) {
                r->waiting = false;
                center(r);
            }
        }
    }
    int fds_with_pool = count_open_fds(8192);
    i64 pooled_before_drain = pooled;
    drain_pool();
    close(cpoller);
    int fds_after = count_open_fds(8192);
    int good = 0, bad_shown = 0;
    for (int i = 0; i < total; i++) {
        if (croutes[i].ok) good++;
        else if (bad_shown++ < 10) printf("FAIL route=%d kind=%d %s\n", i, croutes[i].kind, croutes[i].err_buf);
        munmap(croutes[i].stack, CSTACK);
    }
    printf("CONCURRENT good=%d/%d peak_alive=%d peak_waiting=%d fixed_peak=%d heap_routes=%d pooled=%lld fd_delta_pooled=%d fd_delta_after=%d waits=%lld max_stack=%lld secs=%.2f\n",
           good, total, peak_alive, peak_waiting, cfixed_peak, cheap_routes, (long long)pooled_before_drain,
           fds_with_pool - base_fds - 1, fds_after - base_fds, (long long)cwaits, (long long)cmax_stack, (f64)(rt_now() - t0) / 1e9);
    exit(good == total && fds_after == base_fds && pooled_before_drain <= POOL ? 0 : 1);
}

static void mode_fakeerr(int argc, char **argv) {
    Str *url = str_c(argv[0]);
    cur = arena_take_sized(ARENA_SIZE);
    rt_arena_on = true;
    rt_fetch_test();
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) {
        printf("ERR msg=%.*s\n", (int)caught->len, caught->p);
    } else {
        fetch_(url, S("GET"), S(""), new_headers(), 1.0);
        printf("OK\n");
    }
    try_top = 0;
    arena_give(cur);
}

static void mode_safeurl(void) {
    while (next_input()) {
        cur = arena_take_sized(ARENA_SIZE);
        rt_arena_on = true;
        Str *in = unhex(line);
        Str *out = safe_url(in);
        hex_out(out);
        putchar('\n');
        fflush(stdout);
        arena_give(cur);
    }
}

static void mode_waitpoll(void) {
    int pfds[WAIT_MAX][2];
    u8 byte = 'x';
    for (int i = 0; i < WAIT_MAX; i++) {
        if (pipe(pfds[i]) < 0) perror("pipe"), exit(2);
        if (write(pfds[i][1], &byte, 1) != 1) perror("write"), exit(2);
    }

    // 1. Negative n and negative ms with NULL w must return 0 immediately (never block forever!)
    i64 t0 = rt_now();
    i64 r1 = rt_wait_poll(0, -1, -1);
    i64 r2 = rt_wait_poll(0, -1000000, -999999);
    i64 r3 = rt_wait_poll(0, INT64_MIN, INT64_MIN);
    // 2. Huge n (> WAIT_MAX) clamped to WAIT_MAX without stack overflow; 8 distinct ready pipes detected
    FdWait w[WAIT_MAX];
    for (int i = 0; i < WAIT_MAX; i++) w[i] = (FdWait){pfds[i][0], WAIT_READ, 0};
    i64 r4 = rt_wait_poll(w, WAIT_MAX + 100, -5);
    i64 r5 = rt_wait_poll(w, INT64_MAX, INT64_MAX);
    bool all_ready = true;
    for (int i = 0; i < WAIT_MAX; i++) all_ready = all_ready && (w[i].ready == WAIT_READ);
    i64 ms = (rt_now() - t0) / 1000000;
    for (int i = 0; i < WAIT_MAX; i++) {
        close(pfds[i][0]);
        close(pfds[i][1]);
    }
    printf("WAITPOLL r1=%lld r2=%lld r3=%lld r4=%lld r5=%lld ready=%d ms=%lld\n",
           (long long)r1, (long long)r2, (long long)r3, (long long)r4, (long long)r5, (int)all_ready, (long long)ms);
}

int main(int argc, char **argv) {
    struct rlimit rl;
    getrlimit(RLIMIT_NOFILE, &rl);
    rl.rlim_cur = rl.rlim_max < 10240 ? rl.rlim_max : 10240;
    setrlimit(RLIMIT_NOFILE, &rl);
    dns_resolv_conf = getenv("FETCH_RESOLV");
    const char *mode = argc > 1 ? argv[1] : "";
    if (!strcmp(mode, "req")) mode_req();
    else if (!strcmp(mode, "dns") && argc >= 6) mode_dns(argc - 2, argv + 2);
    else if (!strcmp(mode, "netstop") && argc == 6) mode_netstop(argc - 2, argv + 2);
    else if (!strcmp(mode, "changed") && argc >= 3) mode_changed(argc - 2, argv + 2);
    else if (!strcmp(mode, "fakeerr") && argc == 3) mode_fakeerr(argc - 2, argv + 2);
    else if (!strcmp(mode, "safeurl")) mode_safeurl();
    else if (!strcmp(mode, "waitpoll")) mode_waitpoll();
    else if (!strcmp(mode, "wire")) mode_wire();
    else if (!strcmp(mode, "concurrent") && argc == 6) mode_concurrent(argc - 2, argv + 2);
    else {
        fprintf(stderr, "usage: accept_harness req|dns|netstop|changed|fakeerr|safeurl|waitpoll|wire|concurrent ...\n");
        return 2;
    }
    return 0;
}
