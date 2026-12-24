// The test program for fetch.c, dns.c and wait.c: an ordinary program with libc that stands in for
// core.c, gc.c and web.c. It holds fetch.c itself (#include), so that its inner functions can be called.
//
//   harness cases                    requests from stdin (see prog.zepto), one answer per line
//   harness answers < FILE           HTTP answers as bytes, through a connection in memory (answers.in.gz)
//   harness urls < FILE              what is made of addresses (urls.in.gz)
//   harness dns RESOLV HOSTS NAME..  the addresses of names; -t SECONDS before the names
//   harness many PORT,.. SLOW QUICK    routes as a service runs them: a stack and an arena each, one loop
//   harness fakes                    fake_fetch: the lines of fakes.zepto
//   harness public HOSTS WORD..      `+URL` fetches with public=true, `-URL` without; an address: whether fetch refuses it
//   harness loop URL COUNT           the time of COUNT fetches one after the other
//
// Memory: every case or route has an arena. Built with -DASAN each block is a malloc of its own that is
// freed at the end of the arena; without, the arena is one range that is overwritten with 0xDD at its end
// and used again by the next route.
#define _GNU_SOURCE
#include <fcntl.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/event.h>
#else
#include <sys/epoll.h>
#endif

// 9.9.9.9 stands for a public address: a connection to it goes to this computer. To any other that is not of this computer
// there is none, also when what should refuse it in fetch.c is broken: nothing leaves this computer.
#include "fetch.h"
static i64 test_connect(i64 fd, NetAddr *a, i64 port);
#define net_connect test_connect
#include "../fetch.c"
#include "../test_replay/off.h"
#undef net_connect
static i64 test_connect(i64 fd, NetAddr *a, i64 port) {
    NetAddr here = {.ip = {127, 0, 0, 1}};
    static const u8 one[16] = {[15] = 1}, any[16];
    if (!a->v6 && memcmp(a->ip, "\x09\x09\x09\x09", 4) == 0) a = &here;
    if (a->v6 ? memcmp(a->ip, one, 16) && memcmp(a->ip, any, 16) : a->ip[0] != 127 && memcmp(a->ip, any, 4)) return rt_os ? -51 : -101; // ENETUNREACH
    return net_connect(fd, a, port);
}

#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif
char **rt_envp; // none: wait.c reads the clock with a system call

#ifdef ASAN
const char *__asan_default_options(void) { return "detect_leaks=0"; } // what outlives a request is the collector's
#endif

// --- memory ---

typedef struct Arena {
    u8 *base;
    u64 used, peak;
    void **blocks;
    size_t n, cap;
    struct Arena *next;
} Arena;

#define RANGE ((u64)256 << 20)
static Arena *cur, *freed;
static u64 allocated;
bool rt_arena_on;
bool rt_seen; // core.c
i64 (*rt_tables_wait)(void); // web.c: here are no tables
void (*rt_tables_go_on)(i64 held);
void (*rt_not_here)(bool room); // gc.c: nor other processes that serve

static Arena *arena_take(void) {
    Arena *a = freed;
    if (a) freed = a->next;
    else {
        a = calloc(1, sizeof *a);
#ifndef ASAN
        a->base = mmap(0, RANGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (a->base == MAP_FAILED) perror("mmap"), exit(2);
#endif
    }
    return a;
}

static void arena_give(Arena *a) {
#ifdef ASAN
    for (size_t i = 0; i < a->n; i++) free(a->blocks[i]);
    a->n = 0;
#else
    memset(a->base, 0xDD, a->used);
#endif
    a->used = 0, a->next = freed, freed = a;
}

void rt_free_block(void *p, u64 size) { memset(p, 0xDB, size); } // nobody may still read it
#include "../test_map/no_gc.h"
bool rt_plenty(u64 bytes) { (void)bytes; return true; } // for the sort of list.c
u64 rt_gives(u64 size) { return size; }
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    allocated += size;
    if (!rt_arena_on) return calloc(1, size ? size : 1);
#ifdef ASAN
    if (cur->n == cur->cap) cur->cap = cur->cap ? 2 * cur->cap : 256, cur->blocks = realloc(cur->blocks, cur->cap * sizeof(void *));
    cur->used += size;
    return cur->blocks[cur->n++] = calloc(1, size ? size : 1);
#else
    size = (size + 15) & ~(u64)15;
    if (cur->used + size > RANGE) fprintf(stderr, "arena full\n"), exit(2);
    void *p = cur->base + cur->used;
    cur->used += size;
    return memset(p, 0, size);
#endif
}

// --- errors, and what else core.c has ---

static jmp_buf *try_top;
static Str *caught;

_Noreturn void fail(Str *m) {
    if (!try_top) fprintf(stderr, "runtime error: %.*s\n", (int)m->len, m->p), exit(1);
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

// only for the other runtime files, never called here
_Noreturn void badIndex(i64 i, i64 n) { failf("index %d of %d", i, n); }
_Noreturn void overflow(void) { failc("integer overflow"); }
_Noreturn void failStatus(i64 status, Str *m) { (void)status; fail(m); }
bool rt_in_route;
#ifndef main
void tls_wire(Wire *w) { (void)w; failc("native: https is not supported in test_fetch"); }
#endif
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { return a / b; }
i64 imod(i64 a, i64 b) { return a % b; }

// --- text in and out: bytes as hex, "-" for none ---

static Str *unhex(const char *s) {
    size_t n = strlen(s) / 2;
    u8 *b;
    Str *r = str_buf((i64)(s[0] == '-' ? 0 : n), &b);
    for (i64 i = 0; i < r->len; i++) b[i] = (u8)(hexval((u8)s[2 * i]) << 4 | hexval((u8)s[2 * i + 1]));
    return r;
}

static void hex_out(Str *s) {
    if (!s->len) putchar('-');
    for (i64 i = 0; i < s->len; i++) putchar("0123456789abcdef"[s->p[i] >> 4]), putchar("0123456789abcdef"[s->p[i] & 15]);
}

static int by_text(const void *a, const void *b) { return (int)strCmp(*(Str **)a, *(Str **)b); }

static void answer_out(Response *r) {
    printf("OK %lld ", (long long)r->status);
    hex_out(r->type), putchar(' '), hex_out(r->body);
    i64 n = map_len(r->headers), k = 0;
    Str **keys = malloc((size_t)(n + 1) * sizeof *keys);
    for (i64 i = map_next(r->headers, 0, n); i >= 0; i = map_next(r->headers, i + 1, n)) keys[k++] = (Str *)map_key(r->headers, i);
    qsort(keys, (size_t)n, sizeof *keys, by_text);
    for (i64 i = 0; i < n; i++) putchar(' '), hex_out(keys[i]), putchar(' '), hex_out((Str *)*map_find(r->headers, (u64)keys[i]));
    putchar('\n');
    free(keys);
}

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

// --- cases ---

static void cases(void) {
    while (next_input()) {
        Arena *volatile a = cur = arena_take();
        rt_arena_on = true;
        jmp_buf jb;
        try_top = &jb;
        if (setjmp(jb)) {
            printf("ERR "), hex_out(caught), putchar('\n');
        } else {
            char *p = line;
            Str *url = unhex(field_of(&p)), *method = unhex(field_of(&p)), *body = unhex(field_of(&p));
            f64 timeout = strtod(field_of(&p), 0);
            void *h = new_headers();
            while (p && *p) {
                Str *k = unhex(field_of(&p));
                map_set(h, (u64)k, (u64)unhex(field_of(&p)));
            }
            answer_out(fetch_(url, method, body, h, timeout, 0));
        }
        try_top = 0;
        fflush(stdout);
        arena_give(a);
    }
}

// --- answers through memory: the bytes come in pieces of random sizes, with "wants read" between them ---

typedef struct Memory {
    const u8 *p;
    i64 n, at;
    unsigned seed;
    int end; // 0: an orderly end, 1: WIRE_CUT, 2: a reset
} Memory;

static i64 mem_start(Wire *w) { return rand_r(&((Memory *)w->state)->seed) % 2 ? WIRE_WANT_WRITE : 0; }
static i64 mem_read(Wire *w, u8 *p, i64 n) {
    Memory *m = w->state;
    int x = rand_r(&m->seed) % 8;
    if (x < 2) return x ? WIRE_WANT_READ : WIRE_WANT_WRITE;
    if (m->at == m->n) return m->end == 1 ? WIRE_CUT : m->end == 2 ? -(rt_os ? 54 : 104) : 0;
    i64 k = x < 4 ? 1 : x < 6 ? 1 + rand_r(&m->seed) % 100 : m->n;
    if (k > n) k = n;
    if (k > m->n - m->at) k = m->n - m->at;
    memcpy(p, m->p + m->at, (size_t)k);
    m->at += k;
    return k;
}
static i64 mem_write(Wire *w, const u8 *p, i64 n) {
    Memory *m = w->state;
    (void)p;
    int x = rand_r(&m->seed) % 4;
    return x == 0 ? WIRE_WANT_WRITE : x == 1 ? WIRE_WANT_READ : 1 + rand_r(&m->seed) % n;
}
static void mem_close(Wire *w) { (void)w; }
static i64 no_wait(FdWait *w, i64 n, i64 ms) {
    (void)ms;
    for (i64 i = 0; i < n; i++) w[i].ready = w[i].want;
    return n;
}

static void answers(void) { // each line: METHOD end hex
    rt_wait_loop = no_wait;
    unsigned seed = 1;
    while (next_input()) {
        cur = arena_take();
        rt_arena_on = true;
        char *p = line, *method = field_of(&p);
        int end = atoi(field_of(&p));
        Str *bytes = unhex(field_of(&p)), *why = 0;
        Memory m = {bytes->p, bytes->len, 0, seed++, end};
        Http *h = rt_alloc(sizeof(Http), SCAN);
        h->until = rt_now() + 20 * SECOND, h->local = S("L"), h->remote = S("R");
        h->w = (Wire){.fd = -1, .state = &m, .start = mem_start, .read = mem_read, .write = mem_write, .close = mem_close};
        Response *a = 0;
        i64 r = converse(h, S("GET / HTTP/1.1\r\n\r\n"), S("body"), !strcmp(method, "HEAD"), seed % 5 == 0, strcmp(method, "HEAD") != 0, &a, &why);
        if (r == 1) answer_out(a);
        else printf("ERR "), hex_out(r == NET_TIMEOUT ? S("timeout") : why), putchar('\n');
        arena_give(cur);
    }
}

static void urls(void) {
    while (next_input()) {
        cur = arena_take();
        rt_arena_on = true;
        Address *a = address_parse(unhex(line));
        if (!a) printf("NO\n");
        else {
            void *m = new_headers();
            bool gz;
            Str *head = build_request(a, S("GET"), S(""), m, 0, 0, &gz);
            hex_out(a->scheme), putchar(' '), hex_out(head), putchar(' '), hex_out(a->name), putchar(' '), hex_out(a->port), putchar(' ');
            if (a->user) hex_out(a->user);
            else putchar('0');
            putchar('\n');
        }
        arena_give(cur);
    }
}

static void names(int n, char **v) {
    dns_resolv_conf = v[0], dns_hosts = v[1];
    f64 secs = 10;
    for (int i = 2; i < n; i++) {
        if (!strcmp(v[i], "-t")) {
            secs = strtod(v[++i], 0);
            continue;
        }
        cur = arena_take(), rt_arena_on = true;
        NetAddr out[DNS_MAX];
        Str *why = S("?");
        i64 t = rt_now(), r = dns_lookup(str_c(v[i]), t + (i64)(secs * 1e9), out, &why);
        printf("%s %.2f", v[i], (f64)(rt_now() - t) / 1e9);
        if (r == NET_TIMEOUT) printf(" TIMEOUT");
        else if (r <= 0) printf(" ERR %.*s", (int)why->len, why->p);
        for (i64 k = 0; k < r; k++) {
            Str *s = net_show(&out[k], 0);
            printf(" %.*s", (int)s->len - 2, s->p);
        }
        putchar('\n');
        arena_give(cur);
    }
}

// --- routes on stacks of their own ---

typedef struct Route {
    void *sp;
    u8 *stack;
    Arena *arena;
    bool on, alive, waiting, quick, ok;
    jmp_buf *try_top;
    FdWait *w;
    i64 n, until;
    int id;
} Route;

#define STACK (256 << 10)
static Route *routes, *now_running;
static void *loop_sp;
static int nroutes, alive, poller;
static i64 ports[64], nports;
static i64 max_stack, waits;

void switch_to(void **save, void *to);
#ifdef __APPLE__
#define SYM "_switch_to"
#else
#define SYM "switch_to"
#endif
__asm__(".text\n.globl " SYM "\n.p2align 2\n" SYM ":\n"
        "  sub sp, sp, #160\n  stp x19, x20, [sp]\n  stp x21, x22, [sp, #16]\n  stp x23, x24, [sp, #32]\n  stp x25, x26, [sp, #48]\n"
        "  stp x27, x28, [sp, #64]\n  stp x29, x30, [sp, #80]\n  stp d8, d9, [sp, #96]\n  stp d10, d11, [sp, #112]\n  stp d12, d13, [sp, #128]\n  stp d14, d15, [sp, #144]\n"
        "  mov x9, sp\n  str x9, [x0]\n  mov sp, x1\n"
        "  ldp x19, x20, [sp]\n  ldp x21, x22, [sp, #16]\n  ldp x23, x24, [sp, #32]\n  ldp x25, x26, [sp, #48]\n"
        "  ldp x27, x28, [sp, #64]\n  ldp x29, x30, [sp, #80]\n  ldp d8, d9, [sp, #96]\n  ldp d10, d11, [sp, #112]\n  ldp d12, d13, [sp, #128]\n  ldp d14, d15, [sp, #144]\n"
        "  add sp, sp, #160\n  ret\n");

static void enter(Route *r) { // control goes to r: its arena and its globals with it
    now_running = r;
    cur = r->arena, rt_arena_on = r->on, try_top = r->try_top;
    switch_to(&loop_sp, r->sp);
    now_running = 0;
}

static void leave(Route *r) {
    r->arena = cur, r->on = rt_arena_on, r->try_top = try_top;
    switch_to(&r->sp, loop_sp);
}

static void watch(FdWait *w, int id, bool on) {
#ifdef __APPLE__
    struct kevent e[2];
    int n = 0;
    if (w->want & WAIT_READ) EV_SET(&e[n++], w->fd, EVFILT_READ, on ? EV_ADD : EV_DELETE, 0, 0, (void *)(intptr_t)id);
    if (w->want & WAIT_WRITE) EV_SET(&e[n++], w->fd, EVFILT_WRITE, on ? EV_ADD : EV_DELETE, 0, 0, (void *)(intptr_t)id);
    if (kevent(poller, e, n, 0, 0, 0) < 0) perror("kevent"), exit(2);
#else
    struct epoll_event e = {.events = (w->want & WAIT_READ ? EPOLLIN : 0) | (w->want & WAIT_WRITE ? EPOLLOUT : 0), .data.u64 = (u64)id << 32 | (u32)w->fd};
    if (epoll_ctl(poller, on ? EPOLL_CTL_ADD : EPOLL_CTL_DEL, (int)w->fd, &e) < 0) perror("epoll_ctl"), exit(2);
#endif
}

static i64 loop_wait(FdWait *w, i64 n, i64 ms) {
    Route *r = now_running;
    if (n > WAIT_MAX) fprintf(stderr, "too many descriptors\n"), exit(2);
    for (i64 i = 0; i < n; i++) w[i].ready = 0, watch(&w[i], r->id, true);
    r->w = w, r->n = n, r->until = rt_now() + ms * 1000000, r->waiting = true, waits++;
    leave(r);
    i64 k = 0;
    for (i64 i = 0; i < n; i++) watch(&w[i], r->id, false), k += w[i].ready != 0;
    return k;
}

static void ready(int id, i64 fd, i64 what) {
    Route *r = &routes[id];
    for (i64 i = 0; i < r->n; i++)
        if (r->w[i].fd == fd) r->w[i].ready |= what & r->w[i].want;
}

static void loop_turn(void) {
    i64 now = rt_now(), first = now + SECOND;
    for (int i = 0; i < nroutes; i++)
        if (routes[i].alive && routes[i].until < first) first = routes[i].until;
    i64 ms = first <= now ? 0 : (first - now) / 1000000 + 1;
#ifdef __APPLE__
    struct kevent e[256];
    struct timespec ts = {ms / 1000, ms % 1000 * 1000000};
    int n = kevent(poller, 0, 0, e, 256, &ts);
    for (int i = 0; i < n; i++) ready((int)(intptr_t)e[i].udata, (i64)e[i].ident, e[i].filter == EVFILT_READ ? WAIT_READ : WAIT_WRITE);
#else
    struct epoll_event e[256];
    int n = epoll_wait(poller, e, 256, (int)ms);
    for (int i = 0; i < n; i++)
        ready((int)(e[i].data.u64 >> 32), (u32)e[i].data.u64, e[i].events & ~(EPOLLIN | EPOLLOUT) ? 3 : (e[i].events & EPOLLIN ? WAIT_READ : 0) | (e[i].events & EPOLLOUT ? WAIT_WRITE : 0));
#endif
    now = rt_now();
    for (int i = 0; i < nroutes; i++) {
        Route *r = &routes[i];
        bool go = r->alive && (!r->waiting || now >= r->until);
        for (i64 k = 0; r->alive && !go && k < r->n; k++) go = r->w[k].ready;
        if (go) r->waiting = false, enter(r);
    }
}

static Str *text_for(int id, int part, i64 n) { // what the server of many.py gives for the same numbers
    u8 *b;
    Str *s = str_buf(n, &b);
    u32 x = (u32)id * 2654435761u + (u32)part;
    for (i64 i = 0; i < n; i++) x = x * 1103515245 + 12345, b[i] = (u8)('a' + (x >> 16) % 26);
    return s;
}

static void body_of_route(Route *r) { // like a route of a program: values before the fetch are used after it
    Str *before = text_for(r->id, 7, 300), *url;
    i64 size = 10 + r->id * 37 % 9000;
    bool ok = true;
    for (int round = 0; round < (r->quick ? 1 : 2); round++) {
        url = rt_sprintf("http://%s:%d/%d/%d/%d/%d", S("127.0.0.1"), ports[r->id % nports], (i64)r->id, (i64)round, size, r->quick ? (i64)(r->id % 20) : (i64)1200);
        void *h = new_headers();
        map_set(h, (u64)S("X-Check"), (u64)before);
        Response *a = fetch_(url, S("POST"), before, h, 30, 0);
        Str *x = get(a->headers, "X-Echo");
        ok = ok && a->status == 200 && strEq(a->body, text_for(r->id, round, size)) && strEq(x, before) && strEq(before, text_for(r->id, 7, 300)) && a->type->len == 10;
    }
    r->ok = ok;
}

static _Noreturn void route_main(void) {
    Route *r = now_running;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) printf("route %d: %.*s\n", r->id, (int)caught->len, caught->p);
    else body_of_route(r);
    i64 k = 0;
    while (k < STACK && r->stack[k] == 0xAA) k++;
    if (STACK - k > max_stack) max_stack = STACK - k;
    r->alive = false, alive--;
    arena_give(cur); // "the answer is out"
    leave(r);
    abort();
}

static void start_route(Route *r, bool quick) {
    r->stack = mmap(0, STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    memset(r->stack, 0xAA, STACK);
    u64 *frame = (u64 *)(r->stack + STACK - 160);
    memset(frame, 0, 160);
    frame[11] = (u64)route_main; // x30
    r->sp = frame, r->arena = arena_take(), r->on = true, r->alive = true, r->quick = quick;
    alive++;
}

static void many(int slow, int quick) {
#ifdef __APPLE__
    poller = kqueue();
#else
    poller = epoll_create1(0);
#endif
    rt_wait_loop = loop_wait;
    nroutes = slow + quick;
    routes = calloc((size_t)nroutes, sizeof *routes);
    i64 t = rt_now();
    for (int i = 0; i < slow; i++) routes[i].id = i, start_route(&routes[i], false);
    int next = slow, peak = 0, done_before_slow = 0;
    while (alive) {
        for (; next < nroutes && alive < slow + 100; next++) routes[next].id = next, start_route(&routes[next], true);
        if (alive > peak) peak = alive;
        loop_turn();
        bool any_slow_done = false;
        for (int i = 0; i < slow; i++) any_slow_done = any_slow_done || !routes[i].alive;
        if (!any_slow_done) {
            done_before_slow = 0;
            for (int i = slow; i < next; i++) done_before_slow += !routes[i].alive;
        }
    }
    int good = 0;
    for (int i = 0; i < nroutes; i++) good += routes[i].ok;
    printf("%d of %d routes correct, %d at once, %d quick ones done before the first slow one, %lld waits, %.2f s, %lld bytes of stack at most\n", good, nroutes, peak, done_before_slow, (long long)waits,
           (f64)(rt_now() - t) / 1e9, (long long)max_stack);
    printf(good == nroutes ? "MANY OK\n" : "MANY FAILED\n");
    exit(good != nroutes);
}

static i64 changed_now(void) { return 1; }

// --- fakes: the lines of fakes.zepto ---

static void show(const char *url) {
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) printf("%.*s\n", (int)caught->len, caught->p);
    else {
        Response *r = fetch_(str_c(url), S("GET"), S(""), new_headers(), 1, 0);
        static const struct { i64 kind, n; const Desc *a[2]; } d = {K_MAP, 2, {&str_desc, &str_desc}};
        Str *h = rt_show((Desc *)&d, (u64)r->headers);
        printf("%lld %.*s %.*s %.*s\n", (long long)r->status, (int)r->type->len, r->type->p, (int)r->body->len, r->body->p, (int)h->len, h->p);
    }
    try_top = 0;
}

static void fake(const char *prefix, const char *body, i64 status, const char *type, void *h) { fake_fetch_(str_c(prefix), str_c(body), status, str_c(type), h ? h : new_headers()); }

static void test_fakes(void) {
    const char *text = "text/plain; charset=utf-8";
    cur = arena_take(), rt_arena_on = true;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) printf("%.*s\n", (int)caught->len, caught->p);
    else fake("x", "x", 200, text, 0);
    rt_fetch_test();
    fake("https://a.test/", "a", 200, text, 0);
    void *h = new_headers();
    map_set(h, (u64)S("x-a"), (u64)S("1")), map_set(h, (u64)S("content-TYPE"), (u64)S("z")), map_set(h, (u64)S("X A"), (u64)S("2")), map_set(h, (u64)S("X-A"), (u64)S("3"));
    fake("https://a.test/long", "long", 503, "x/y", h);
    fake("http", "any", 200, text, 0);
    arena_give(cur), cur = arena_take(); // the fakes outlive the request that gave them
    show("https://a.test/"), show("https://a.test/lon"), show("https://a.test/long"), show("https://a.test/longer?q=1"), show("https://b.test/");
    show("ftp://u:p@B.test:81/x?y#z"), show("nonsense"), show(""), show("x://a b/"), show("x://h:/\"");
    fake("https://a.test/", "again", 200, text, 0);
    show("https://a.test/");
    fake("", "", 204, text, 0);
    show("nonsense");
    Response *r = fetch_(S("https://a.test/long"), S("GET"), S(""), new_headers(), 1, 0);
    map_set(r->headers, (u64)S("X-A"), (u64)S("changed")), r->body = S("changed");
    show("https://a.test/long");
    try_top = &jb;
    if (setjmp(jb)) printf("%.*s\n", (int)caught->len, caught->p);
    else fetch_(S("https://a.test/"), S("GET"), S(""), new_headers(), 0, 0);
    rt_fetch_test();
    show("https://a.test/");
    rt_fetch_changed = changed_now;
    show("https://a.test/");
    arena_give(cur);
}

static int open_fds(void) {
    int n = 0;
    for (int fd = 0; fd < 4096; fd++)
        if (fcntl(fd, F_GETFD) != -1) n++;
    return n;
}

static void drain_pool(void) {
    while (pooled > 0) pool_remove(pooled - 1, true);
}

static int stop_after_calls;
static bool stop_fired;
static i64 stop_delay_ms, stop_t0;

static i64 stop_wait(FdWait *w, i64 n, i64 ms) {
    if (stop_fired) {
        stop_after_calls++;
        rt_wait_why = S("the service stops");
        return -1;
    }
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

static void test_netstop(i64 delay_ms, const char *url, f64 timeout, i64 body_len) {
    int base = open_fds();
    cur = arena_take(), rt_arena_on = true;
    stop_delay_ms = delay_ms, stop_t0 = rt_now(), stop_fired = false, stop_after_calls = 0;
    rt_wait_loop = stop_wait;
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) {
        drain_pool();
        printf("ERR fd_delta=%d calls_after_stop=%d msg=%.*s\n", open_fds() - base, stop_after_calls, (int)caught->len, caught->p);
    } else {
        Str *body = S("");
        if (body_len > 0) {
            u8 *p;
            body = str_buf(body_len, &p);
            memset(p, 'A', (size_t)body_len);
        }
        Response *r = fetch_(str_c(url), body_len > 0 ? S("POST") : S("GET"), body, new_headers(), timeout, 0);
        drain_pool();
        printf("OK %lld fd_delta=%d calls_after_stop=%d\n", (long long)r->status, open_fds() - base, stop_after_calls);
    }
    try_top = 0;
    arena_give(cur);
}

static void test_fakeerr(const char *url) {
    cur = arena_take(), rt_arena_on = true;
    rt_fetch_test();
    jmp_buf jb;
    try_top = &jb;
    if (setjmp(jb)) printf("%.*s\n", (int)caught->len, caught->p);
    else fetch_(str_c(url), S("GET"), S(""), new_headers(), 1, 0), printf("OK\n");
    try_top = 0;
    arena_give(cur);
}

static i64 fast_start(Wire *w) { (void)w; return 0; }
static i64 fast_write(Wire *w, const u8 *p, i64 n) { (void)w; (void)p; return n; }
static i64 fast_read(Wire *w, u8 *p, i64 n) {
    Memory *m = w->state;
    i64 k = m->n - m->at;
    if (k > n) k = n;
    if (k > 0) memcpy(p, m->p + m->at, (size_t)k), m->at += k;
    return k;
}

static void test_wire(void) {
    while (next_input()) {
        char *p = line, *method = field_of(&p);
        Str *bytes = unhex(field_of(&p));
        cur = arena_take(), rt_arena_on = true;
        Memory m = {bytes->p, bytes->len, 0, 1, 0};
        Http *h = rt_alloc(sizeof(Http), SCAN);
        h->until = rt_now() + 20 * SECOND, h->local = S("L"), h->remote = S("R");
        h->w = (Wire){.fd = -1, .state = &m, .start = fast_start, .read = fast_read, .write = fast_write, .close = mem_close};
        Response *a = 0;
        Str *why = 0;
        i64 r = converse(h, S("GET / HTTP/1.1\r\n\r\n"), S(""), !strcmp(method, "HEAD"), false, strcmp(method, "HEAD") != 0, &a, &why);
        if (r == 1) printf("OK %lld body=%lld alloc=%llu\n", (long long)a->status, (long long)a->body->len, (unsigned long long)cur->used);
        else printf("ERR alloc=%llu %.*s\n", (unsigned long long)cur->used, (int)why->len, why->p);
        fflush(stdout);
        arena_give(cur);
    }
}

static void test_safeurl(void) {
    while (next_input()) {
        cur = arena_take(), rt_arena_on = true;
        Str *s = safe_url(unhex(line));
        hex_out(s), putchar('\n');
        fflush(stdout);
        arena_give(cur);
    }
}

static void test_public(int n, char **v) {
    dns_hosts = v[0];
    for (volatile int i = 1; i < n; i++) {
        cur = arena_take(), rt_arena_on = true;
        if (v[i][0] == '+' || v[i][0] == '-') {
            jmp_buf j;
            try_top = &j;
            if (setjmp(j) == 0) printf("%s %lld\n", v[i], (long long)fetch_(str_c(v[i] + 1), S("GET"), S(""), new_headers(), 5, v[i][0] == '+')->status);
            else printf("%s ERR %.*s\n", v[i], (int)caught->len, caught->p);
            try_top = 0;
        } else {
            NetAddr a;
            if (net_parse_ip((u8 *)v[i], (i64)strlen(v[i]), &a) != 1) printf("%s ?\n", v[i]);
            else printf("%s %s\n", v[i], net_refused(&a, false) ? "never" : net_refused(&a, true) ? "inner" : "public");
        }
        arena_give(cur);
    }
}

static void test_waitbounds(void) {
    i64 t0 = rt_now();
    FdWait w[WAIT_MAX + 4];
    memset(w, 0, sizeof w);
    for (int i = 0; i < WAIT_MAX + 4; i++) w[i].fd = -1, w[i].want = WAIT_READ;
    i64 r1 = rt_wait_poll(0, -1, -5);
    i64 r2 = rt_wait_poll(0, 0, -100);
    i64 r3 = rt_wait_poll(w, WAIT_MAX + 4, -1);
    i64 ms = (rt_now() - t0) / 1000000;
    printf("WAITBOUNDS r1=%lld r2=%lld r3=%lld ms=%lld\n", (long long)r1, (long long)r2, (long long)r3, (long long)ms);
}

int main(int argc, char **argv) {
    struct rlimit rl;
    getrlimit(RLIMIT_NOFILE, &rl);
    rl.rlim_cur = rl.rlim_max < 10240 ? rl.rlim_max : 10240;
    setrlimit(RLIMIT_NOFILE, &rl);
    dns_resolv_conf = getenv("FETCH_RESOLV");
    const char *what = argc > 1 ? argv[1] : "";
    if (!strcmp(what, "cases")) cases();
    else if (!strcmp(what, "answers")) answers();
    else if (!strcmp(what, "urls")) urls();
    else if (!strcmp(what, "fakes")) test_fakes();
    else if (!strcmp(what, "netstop") && (argc == 5 || argc == 6)) test_netstop(atoll(argv[2]), argv[3], strtod(argv[4], 0), argc == 6 ? atoll(argv[5]) : 0);
    else if (!strcmp(what, "fakeerr") && argc == 3) test_fakeerr(argv[2]);
    else if (!strcmp(what, "wire")) test_wire();
    else if (!strcmp(what, "safeurl")) test_safeurl();
    else if (!strcmp(what, "waitbounds")) test_waitbounds();
    else if (!strcmp(what, "public") && argc > 3) test_public(argc - 2, argv + 2);
    else if (!strcmp(what, "dns") && argc > 4) names(argc - 2, argv + 2);
    else if (!strcmp(what, "many") && argc == 5) {
        for (char *p = argv[2], *s; (s = strsep(&p, ",")) && nports < 64;) ports[nports++] = atoi(s);
        many(atoi(argv[3]), atoi(argv[4]));
    }
    else if (!strcmp(what, "loop") && argc == 4) {
        i64 t = rt_now();
        int n = atoi(argv[3]);
        for (int i = 0; i < n; i++) {
            cur = arena_take(), rt_arena_on = true;
            if (fetch_(str_c(argv[2]), S("GET"), S(""), new_headers(), 10, 0)->status != 200) return 1;
            arena_give(cur);
        }
        printf("%d fetches in %.3f s: %.1f microseconds each\n", n, (f64)(rt_now() - t) / 1e9, (f64)(rt_now() - t) / 1e3 / n);
    } else return fprintf(stderr, "what?\n"), 2;
    return 0;
}
