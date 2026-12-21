// The test program for tls.c and roots.c: the harness of fetch (../test_fetch/harness.c, with fetch.c in
// it) and the TLS blob, which it loads from a file as the linker would put it into a program.
//
//   harness BLOB cases               as there: requests from stdin, one answer per line
//   harness BLOB many PORT SLOW QUICK   as there, over https
//   harness BLOB loop URL COUNT 1|0  COUNT fetches: time, memory of the library and of the process; 1: each on a
//                                    connection of its own, 0: on one that is kept
//   harness BLOB raw HOST NAME PORT  what the server sends until it closes, without HTTP
//   harness BLOB echo IP NAME PORT MB   sends that much to a server that sends it back, both at once
//   harness BLOB push IP NAME PORT N    a body of N bytes through a small socket, then the answer
//   harness BLOB hold IP NAME PORT N    the memory of N connections at once
//   harness BLOB pem FROM TO N       N damaged copies of a file with certificates are read
//   harness BLOB roots               how many roots the system has, and how long reading them takes
//
// Variables, only here and not in the runtime: ZTLS_NOW: the time (seconds since 1970) for the library,
// ZTLS_HOSTS: a file instead of /etc/hosts, ZTLS_NO_DLOPEN: a program linked without dlopen.
#define main fetch_main
#include "harness_https.c" // made by build.sh: ../test_fetch/harness.c with https:// in `many`
#undef main
#include "../tls.h"
#include <dlfcn.h>
#include <sys/socket.h>

extern char **environ;
char **rt_envp;
void flushOut(void) { fflush(stdout); }

i64 now_(void) {
    const char *t = getenv("ZTLS_NOW");
    return t ? atoll(t) : time(0);
}

// --- the blob, as a linker would place it: two parts of a file, at the distance they have there ---

static TlsLink tls_link;

static void load_blob(const char *path) {
    int fd = open(path, O_RDONLY);
    off_t size = fd < 0 ? -1 : lseek(fd, 0, SEEK_END);
    if (size < 64) perror(path), exit(2);
    u8 *f = mmap(0, (size_t)size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    u64 phoff = *(u64 *)(f + 32), text = 0, end = 0;
    int n = *(u16 *)(f + 56);
    for (int i = 0; i < n; i++) {
        u8 *p = f + phoff + 56 * i;
        if (*(u32 *)p == 1 && *(u64 *)(p + 16) + *(u64 *)(p + 40) > end) end = *(u64 *)(p + 16) + *(u64 *)(p + 40);
    }
    u64 page = (u64)sysconf(_SC_PAGESIZE);
    u8 *m = mmap(0, end + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (m == MAP_FAILED) perror("mmap"), exit(2);
    for (int i = 0; i < n; i++) {
        u8 *p = f + phoff + 56 * i;
        if (*(u32 *)p != 1) continue;
        memcpy(m + *(u64 *)(p + 16), f + *(u64 *)(p + 8), *(u64 *)(p + 32));
        if (!(*(u32 *)(p + 4) & 2)) text = *(u64 *)(p + 16) + *(u64 *)(p + 40);
    }
    munmap(f, (size_t)size);
    __builtin___clear_cache((char *)m, (char *)m + text);
    if (mprotect(m, (text + page - 1) & ~(page - 1), PROT_READ | PROT_EXEC)) perror("mprotect"), exit(2);
    tls_link.image = m;
#ifdef __APPLE__
    if (!getenv("ZTLS_NO_DLOPEN")) tls_link.dlopen = dlopen, tls_link.dlsym = dlsym;
#endif
    rt_tls_link(&tls_link);
}

static i64 resident(void) { // KB
#ifdef __APPLE__
    char c[64];
    snprintf(c, sizeof c, "ps -o rss= -p %d", getpid());
    FILE *p = popen(c, "r");
    long kb = 0;
    if (p) (void)!fscanf(p, "%ld", &kb), pclose(p);
    return kb;
#else
    long a = 0, b = 0;
    FILE *p = fopen("/proc/self/statm", "r");
    if (p) (void)!fscanf(p, "%ld %ld", &a, &b), fclose(p);
    return b * (sysconf(_SC_PAGESIZE) / 1024);
#endif
}

static f64 cpu(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static void loop(const char *url, int n, bool close_it) {
    static i64 after_first, heaps, t0; // static: they outlive a longjmp
    static f64 c0;
    for (volatile int i = 0; i < n + 1; i++) {
        if (i == 1) c0 = cpu(), t0 = rt_now(); // the first one reads the roots
        Arena *volatile a = cur = arena_take();
        rt_arena_on = true;
        jmp_buf jb;
        try_top = &jb;
        if (setjmp(jb)) {
            if (i == 0) printf("the first answer: %.*s\n", (int)caught->len, caught->p);
        } else {
            void *m = new_headers();
            if (close_it) map_set(m, (u64)S("Connection"), (u64)S("close"));
            fetch_(str_c(url), S("GET"), S(""), m, 10, 0);
        }
        try_top = 0;
        arena_give(a);
        if (i == 0 || i == n / 10 || i == n) {
            printf("after %6d: library %lld KB in %lld heaps, process %lld KB\n", i + 1, (long long)tls_live_bytes / 1024, (long long)tls_live_heaps, (long long)resident());
            if (i == 0) after_first = tls_live_bytes, heaps = tls_live_heaps;
        }
    }
    printf("%d fetches: %.3f ms of processor and %.3f ms each\n", n, (cpu() - c0) / n, (f64)(rt_now() - t0) / 1e6 / n);
    printf(after_first == tls_live_bytes && heaps == tls_live_heaps ? "LOOP OK\n" : "LOOP FAILED\n");
}

static void raw(const char *ip, const char *name, int port) {
    cur = arena_take(), rt_arena_on = true;
    NetAddr a;
    net_parse_ip((const u8 *)ip, (i64)strlen(ip), &a);
    Http *h = rt_alloc(sizeof(Http), SCAN);
    Str *why = 0;
    h->until = rt_now() + 5 * SECOND, h->w.fd = net_dial(&a, 1, port, h->until, &why), h->w.host = str_c(name);
    if (h->w.fd < 0) printf("no connection\n"), exit(1);
    wire_choose(&h->w, true);
    u8 b[5000];
    i64 total = 0, r, state = 0;
    for (;;) {
        r = state == 0 ? h->w.start(&h->w) : state == 1 ? h->w.write(&h->w, (const u8 *)"hello\n\n", 7) : h->w.read(&h->w, b, sizeof b);
        if (r == WIRE_WANT_READ || r == WIRE_WANT_WRITE) {
            FdWait w = {h->w.fd, r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE, 0};
            if (net_wait(&w, 1, h->until) == 0 && rt_now() >= h->until) {
                r = NET_TIMEOUT;
                break;
            }
            continue;
        }
        if (r < 0 || (state == 2 && r == 0)) break;
        if (state == 2) total += r;
        else state++;
    }
    if (r == WIRE_FAILED) printf("%lld bytes, then: %.*s\n", (long long)total, (int)h->w.why->len, h->w.why->p);
    else printf("%lld bytes, then %s\n", (long long)total, r == 0 ? "an orderly end" : r == WIRE_CUT ? "a cut" : r == NET_TIMEOUT ? "silence" : "an error of the socket");
    h->w.close(&h->w);
    printf("library: %lld heaps\n", (long long)tls_live_heaps);
}

// Memory of a connection: N of them open at once, idle after the handshake.
static void hold(const char *ip, const char *name, int port, int n) {
    cur = arena_take(), rt_arena_on = true;
    NetAddr a;
    net_parse_ip((const u8 *)ip, (i64)strlen(ip), &a);
    Wire *w = rt_alloc(sizeof(Wire) * (u64)(n + 1), SCAN);
    i64 before = 0, top = 0;
    for (int i = 0; i <= n; i++) {
        if (i == 1) before = resident(); // the first one has read the roots
        Str *why = 0;
        i64 until = rt_now() + 10 * SECOND, r;
        w[i].fd = net_dial(&a, 1, port, until, &why), w[i].host = str_c(name);
        wire_choose(&w[i], true);
        while ((r = w[i].start(&w[i])) != 0) {
            if (r != WIRE_WANT_READ && r != WIRE_WANT_WRITE) printf("no handshake\n"), exit(1);
            FdWait f = {w[i].fd, r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE, 0};
            net_wait(&f, 1, until);
        }
    }
    i64 now = resident();
    top = tls_live_bytes;
    for (int i = 0; i <= n; i++) w[i].close(&w[i]);
    printf("%d connections: %.0f KB each in memory, %lld KB reserved; after closing %lld KB\nHOLD OK\n", n, (f64)(now - before) / n, (long long)top / 1024, (long long)tls_live_bytes / 1024);
}

// Calls one function of w until it has done something, and waits only for what it asks.
static i64 until_done(Wire *w, int what, u8 *p, i64 n, i64 until) {
    for (;;) {
        i64 r = what == 0 ? w->start(w) : what == 1 ? w->write(w, p, n) : w->read(w, p, n);
        if (r != WIRE_WANT_READ && r != WIRE_WANT_WRITE) return r;
        FdWait f = {w->fd, r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE, 0};
        if (net_wait(&f, 1, until) == 0 && rt_now() >= until) printf("silence\n"), exit(1);
    }
}

// A request with a body through a socket that takes little at a time: what write() has taken must be on its way
// when nobody calls it again.
static void push(const char *ip, const char *name, int port, int n) {
    cur = arena_take(), rt_arena_on = true;
    NetAddr a;
    net_parse_ip((const u8 *)ip, (i64)strlen(ip), &a);
    Str *why = 0;
    i64 until = rt_now() + 5 * SECOND;
    Wire w = {.fd = net_dial(&a, 1, port, until, &why), .host = str_c(name)};
    int small = 4096;
    setsockopt((int)w.fd, SOL_SOCKET, SO_SNDBUF, &small, sizeof small);
    wire_choose(&w, true);
    if (until_done(&w, 0, 0, 0, until)) printf("no handshake\n"), exit(1);
    Str *head = rt_sprintf("POST /sum HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: %d\r\n\r\n", (i64)n);
    u8 *all = malloc((size_t)(head->len + n)), b[2000];
    memcpy(all, head->p, (size_t)head->len), memset(all + head->len, 'x', (size_t)n);
    for (i64 at = 0, r; at < head->len + n; at += r)
        if ((r = until_done(&w, 1, all + at, head->len + n - at, until)) <= 0) printf("write failed\n"), exit(1);
    i64 r = until_done(&w, 2, b, sizeof b, until);
    printf("%.*s\n", r < 15 ? 0 : 15, b);
    w.close(&w);
}

static u8 pattern(i64 i) { return (u8)((u64)i * 0x9E3779B97F4A7C15 >> 56); }

static void echo(const char *ip, const char *name, int port, int mb) {
    cur = arena_take(), rt_arena_on = true;
    NetAddr a;
    net_parse_ip((const u8 *)ip, (i64)strlen(ip), &a);
    Http *h = rt_alloc(sizeof(Http), SCAN);
    Str *why = 0;
    h->until = rt_now() + 50 * SECOND, h->w.fd = net_dial(&a, 1, port, h->until, &why), h->w.host = str_c(name);
    wire_choose(&h->w, true);
    i64 all = (i64)mb << 20, out = 0, in = 0, r, t = rt_now(), top = 0;
    f64 c = cpu();
    static u8 ob[100000], ib[100000];
    while ((r = h->w.start(&h->w)) != 0) {
        if (r != WIRE_WANT_READ && r != WIRE_WANT_WRITE) printf("no handshake\n"), exit(1);
        FdWait w = {h->w.fd, r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE, 0};
        net_wait(&w, 1, h->until);
    }
    while (in < all) {
        i64 want = 0, n = all - out < (i64)sizeof ob ? all - out : (i64)sizeof ob;
        if (n > 0) {
            for (i64 i = 0; i < n; i++) ob[i] = pattern(out + i);
            r = h->w.write(&h->w, ob, n);
            if (r > 0) out += r;
            else if (r == WIRE_WANT_WRITE) want |= WAIT_WRITE;
            else if (r == WIRE_WANT_READ) want |= WAIT_READ;
            else printf("write failed %lld\n", (long long)r), exit(1);
        }
        r = h->w.read(&h->w, ib, sizeof ib);
        if (r > 0) {
            for (i64 i = 0; i < r; i++)
                if (ib[i] != pattern(in + i)) printf("wrong byte at %lld\n", (long long)(in + i)), exit(1);
            in += r, want = 0;
        } else if (r == WIRE_WANT_READ) want |= WAIT_READ;
        else printf("read failed %lld\n", (long long)r), exit(1);
        if (tls_live_bytes > top) top = tls_live_bytes;
        if (want && !(r > 0)) {
            FdWait w = {h->w.fd, want, 0};
            if (net_wait(&w, 1, h->until) == 0 && rt_now() >= h->until) printf("silence at %lld %lld\n", (long long)out, (long long)in), exit(1);
        }
    }
    h->w.close(&h->w);
    printf("%d MB there and back in %.2f s, %.0f ms of processor, library %lld KB at most\nECHO OK\n", mb, (f64)(rt_now() - t) / 1e9, cpu() - c, (long long)top / 1024);
}

static i64 seen_bytes;
static bool count_root(const u8 *der, i64 n) { return seen_bytes += n, der[0] == 0x30; }

// Files with certificates, damaged at random: N times.
static void damaged_files(const char *from, const char *to, int n) {
    static char text[1 << 20], b[1 << 20];
    FILE *f = fopen(from, "r");
    size_t size = fread(text, 1, sizeof text - 100, f);
    fclose(f);
    setenv("SSL_CERT_FILE", to, 1);
    rt_envp = environ;
    srand(1);
    i64 most = 0, none = 0;
    for (int i = 0; i < n; i++) {
        memcpy(b, text, size);
        size_t k = size;
        for (int j = rand() % 20; j >= 0; j--) {
            size_t at = (size_t)rand() % k;
            switch (rand() % 4) {
            case 0: b[at] = (char)rand(); break;
            case 1: b[at] = "-=\n\r A/+"[rand() % 8]; break;
            case 2: k = at + 1; break; // cut
            case 3: memmove(b + at, b + at / 2, k - at); break;
            }
        }
        f = fopen(to, "w");
        fwrite(b, 1, k, f);
        fclose(f);
        cur = arena_take(), rt_arena_on = true;
        Str *why;
        i64 r = roots_read(count_root, &why);
        if (r > most) most = r;
        none += r < 0;
        arena_give(cur);
    }
    printf("%d files, at most %lld certificates, none in %lld\nPEM OK\n", n, (long long)most, (long long)none);
}

int main(int argc, char **argv) {
    rt_envp = environ;
    if (argc < 3) return fprintf(stderr, "harness BLOB what ..\n"), 2;
    load_blob(argv[1]);
    if (getenv("ZTLS_HOSTS")) dns_hosts = getenv("ZTLS_HOSTS");
    argv++, argc--;
    if (!strcmp(argv[1], "loop") && argc == 5) return loop(argv[2], atoi(argv[3]), atoi(argv[4])), 0;
    if (!strcmp(argv[1], "raw") && argc == 5) return raw(argv[2], argv[3], atoi(argv[4])), 0;
    if (!strcmp(argv[1], "pem") && argc == 5) return damaged_files(argv[2], argv[3], atoi(argv[4])), 0;
    if (!strcmp(argv[1], "push") && argc == 6) return push(argv[2], argv[3], atoi(argv[4]), atoi(argv[5])), 0;
    if (!strcmp(argv[1], "hold") && argc == 6) return hold(argv[2], argv[3], atoi(argv[4]), atoi(argv[5])), 0;
    if (!strcmp(argv[1], "echo") && argc == 6) return echo(argv[2], argv[3], atoi(argv[4]), atoi(argv[5])), 0;
    if (!strcmp(argv[1], "roots")) {
        Str *why = S("");
        i64 t = rt_now(), n = roots_read(count_root, &why), t1 = rt_now();
        u64 stamp = roots_stamp();
        i64 t2 = rt_now();
        printf("%lld roots, %lld bytes, %.2f ms; stamp %016llx, %.1f us; system %d %.*s\n", (long long)n, (long long)seen_bytes, (f64)(t1 - t) / 1e6,
               (unsigned long long)stamp, (f64)(t2 - t1) / 1e3, roots_system(), (int)why->len, why->p);
        return 0;
    }
    return fetch_main(argc, argv);
}
