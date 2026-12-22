// The load of tests/memory/bench.py: keep-alive connections that read and write one large table.
//   load PORT ROWS THREADS CONNS WARMUP_S SECONDS RATES MIX SEED
// RATES: one phase for each, with commas, one line of JSON each. RATE 0: closed loop (every connection asks again at once). Otherwise requests per second with random gaps, and the time
// of an answer counts from the moment at which the request was due, so a pause of the server is seen by all who wait.
// MIX: weights of get,sku,owner,patch,post,delete, as 60,15,5,12,4,4.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

enum { GET, SKU, OWNER, PATCH, POST, DEL, NOPS, BUCKETS = 64 * 40 };
typedef struct { uint64_t n, b[BUCKETS], max; double sum; } Hist;
typedef struct { int64_t id, seq; } Item; // seq < 0: a row of the start, its sku follows from its id
typedef struct {
    int fd, op, state; // state 0: free, 1: writing, 2: reading
    uint64_t due;
    char out[1200]; int on, oat;
    char in[1 << 16]; int n;
    Item it;
} Conn;
typedef struct {
    int no; uint64_t rng, seq; Item *live; int64_t nlive, cap;
    Hist h[NOPS]; uint64_t status[6], errors, late;
} Thread;

static int port, threads, conns; static int64_t rows; static double warmup, seconds, rate; static int mix[NOPS], mixsum; static uint64_t seed, t0;

static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec; }
static uint64_t rnd(Thread *t) { uint64_t z = (t->rng += 0x9e3779b97f4a7c15u); z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u; z = (z ^ z >> 27) * 0x94d049bb133111ebu; return z ^ z >> 31; }
static void die(const char *m) { perror(m); exit(1); }

static int bucket(uint64_t us10) { // tenths of a microsecond, 64 steps for each power of two
    if (us10 < 64) return (int)us10;
    int e = 63 - __builtin_clzll(us10);
    int i = (e - 5) * 64 + (int)(us10 >> (e - 6) & 63);
    return i < BUCKETS ? i : BUCKETS - 1;
}
static double value(int i) { if (i < 64) return i / 10.0; int e = i / 64 + 5; return (double)((64ull + (uint64_t)(i % 64)) << (e - 6)) / 10.0; }
static void add(Hist *h, uint64_t ns) { h->b[bucket(ns / 100)]++; h->n++; h->sum += (double)ns; if (ns > h->max) h->max = ns; }
static double quantile(Hist *h, double q) { uint64_t want = (uint64_t)ceil(q * (double)h->n), s = 0; for (int i = 0; i < BUCKETS; i++) if ((s += h->b[i]) >= want && s) return value(i); return 0; }

static int dial(void) {
    int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
    struct sockaddr_in a = {0}; a.sin_family = AF_INET, a.sin_port = htons((uint16_t)port), a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (fd < 0 || connect(fd, (struct sockaddr *)&a, sizeof a)) die("connect");
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
    return fd;
}

static void sku_of(char *b, Item it, int no) { if (it.seq < 0) sprintf(b, "sku-%09lld", (long long)it.id); else sprintf(b, "new-%d-%lld", no, (long long)it.seq); }

static void begin(Thread *t, Conn *c, uint64_t due) {
    int r = (int)(rnd(t) % (uint64_t)mixsum), op = 0;
    while (r >= mix[op]) r -= mix[op++];
    if (t->nlive < 10 && op != POST) op = POST;
    char sku[64], body[900]; int n = 0;
    int64_t at = t->nlive ? (int64_t)(rnd(t) % (uint64_t)t->nlive) : 0;
    c->op = op, c->due = due, c->state = 1, c->oat = 0, c->n = 0;
    if (op != POST) c->it = t->live[at];
    long long id = (long long)c->it.id;
    switch (op) {
    case GET: c->on = sprintf(c->out, "GET /items/%lld HTTP/1.1\r\nHost: x\r\n\r\n", id); break;
    case SKU: sku_of(sku, c->it, t->no); c->on = sprintf(c->out, "GET /sku/%s HTTP/1.1\r\nHost: x\r\n\r\n", sku); break;
    case OWNER: c->on = sprintf(c->out, "GET /owners/%lld HTTP/1.1\r\nHost: x\r\n\r\n", (long long)(rnd(t) % (uint64_t)(rows / 20 + 1))); break;
    case PATCH:
        n = sprintf(body, "{\"name\": \"name %0*llx\", \"status\": \"%s\", \"qty\": %d}", 4 + (int)(rnd(t) % 40), (unsigned long long)rnd(t), rnd(t) % 2 ? "open" : "closed", (int)(rnd(t) % 1000));
        c->on = sprintf(c->out, "PATCH /items/%lld HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s", id, n, body); break;
    case POST:
        c->it = (Item){0, (int64_t)t->seq++}; sku_of(sku, c->it, t->no);
        n = sprintf(body, "{\"sku\": \"%s\", \"owner_id\": %lld, \"name\": \"name %llx\", \"note\": \"%0*d\", \"status\": \"open\", \"price\": %d.25, \"qty\": 5}", sku, (long long)(rnd(t) % (uint64_t)(rows / 20 + 1)), (unsigned long long)rnd(t), 20 + (int)(rnd(t) % 100), 7, (int)(rnd(t) % 1000));
        c->on = sprintf(c->out, "POST /items HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s", n, body); break;
    default: // the row leaves the list at once, so nobody asks for it again
        t->live[at] = t->live[--t->nlive];
        c->on = sprintf(c->out, "DELETE /items/%lld HTTP/1.1\r\nHost: x\r\n\r\n", id);
    }
}

static int whole(Conn *c, int *status) { // the length of the answer, 0 if it is not complete, -1 if it cannot be read
    c->in[c->n] = 0;
    char *e = strstr(c->in, "\r\n\r\n");
    if (!e) return 0;
    if (strncmp(c->in, "HTTP/1.1 ", 9)) return -1;
    *status = atoi(c->in + 9);
    char *k = strcasestr(c->in, "transfer-encoding: chunked");
    if (k && k < e) return c->n >= 5 && !memcmp(c->in + c->n - 5, "0\r\n\r\n", 5) ? c->n : 0; // Go sends a long answer so
    char *l = strcasestr(c->in, "content-length:");
    int len = l && l < e ? atoi(l + 15) : 0, all = (int)(e + 4 - c->in) + len;
    if (all >= (int)sizeof c->in) return -1;
    return c->n >= all ? all : 0;
}

static void *run(void *p) {
    Thread *t = p;
    Conn *cs = calloc((size_t)conns, sizeof *cs);
    struct pollfd *pf = calloc((size_t)conns, sizeof *pf);
    for (int i = 0; i < conns; i++) cs[i].fd = dial(), pf[i].fd = cs[i].fd;
    uint64_t from = t0 + (uint64_t)(warmup * 1e9), end = from + (uint64_t)(seconds * 1e9), next = now();
    double gap = rate > 0 ? 1e9 * threads / rate : 0;
    for (;;) {
        uint64_t at = now();
        if (at >= end) break;
        for (int i = 0; i < conns; i++) {
            Conn *c = &cs[i];
            if (c->state == 0) {
                if (rate > 0) {
                    if (next > at) goto poll_it;
                    begin(t, c, next);
                    next += (uint64_t)(-log(1 - (double)(rnd(t) >> 11) / 9007199254740992.0) * gap);
                } else begin(t, c, at);
            }
            if (c->state == 1) {
                ssize_t w = write(c->fd, c->out + c->oat, (size_t)(c->on - c->oat));
                if (w > 0) c->oat += (int)w;
                else if (w < 0 && errno != EAGAIN) die("write");
                if (c->oat == c->on) c->state = 2;
            }
        poll_it:
            pf[i].events = c->state == 1 ? POLLOUT : c->state == 2 ? POLLIN : 0, pf[i].revents = 0;
        }
        int wait = 1;
        if (rate > 0) { // sleep until an answer or the next request; short gaps are waited for with poll(0)
            at = now();
            wait = next > at + 1000000 ? (int)((next - at) / 1000000) : 0;
            for (int i = 0; i < conns; i++) if (cs[i].state == 0) goto have_free;
            wait = 100;
        have_free:;
        } else wait = 1000;
        if (poll(pf, (nfds_t)conns, wait) < 0) die("poll");
        for (int i = 0; i < conns; i++) {
            Conn *c = &cs[i];
            if (c->state != 2 || !(pf[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
            ssize_t r = read(c->fd, c->in + c->n, sizeof c->in - 1 - (size_t)c->n);
            if (r < 0 && errno == EAGAIN) continue;
            if (r <= 0) { t->errors++; close(c->fd); pf[i].fd = c->fd = dial(); c->state = 0; continue; }
            c->n += (int)r;
            int status = 0, len = whole(c, &status);
            if (len == 0) continue;
            if (len < 0) { t->errors++; close(c->fd); pf[i].fd = c->fd = dial(); c->state = 0; continue; }
            uint64_t done = now();
            if (c->op == POST && status == 201) {
                char *q = strstr(c->in, "\"id\":");
                if (t->nlive == t->cap) t->live = realloc(t->live, (size_t)(t->cap = t->cap * 2 + 16) * sizeof(Item));
                if (q) t->live[t->nlive++] = (Item){atoll(q + 5), c->it.seq};
            }
            if (c->due >= from) add(&t->h[c->op], done - c->due), t->status[status / 100 < 6 ? status / 100 : 0]++;
            c->state = 0;
        }
    }
    for (int i = 0; i < conns; i++) {
        if (cs[i].state && now() - cs[i].due > 1000000000u) t->late++;
        close(cs[i].fd);
    }
    free(cs), free(pf);
    return 0;
}

static void show(const char *name, Hist *h) {
    printf("\"%s\": {\"n\": %llu, \"mean\": %.1f, \"p50\": %.1f, \"p99\": %.1f, \"p999\": %.1f, \"max\": %.1f}", name, (unsigned long long)h->n, h->n ? h->sum / (double)h->n / 1e3 : 0, quantile(h, .5), quantile(h, .99), quantile(h, .999), (double)h->max / 1e3);
}
static void merge(Hist *a, Hist *b) { for (int i = 0; i < BUCKETS; i++) a->b[i] += b->b[i]; a->n += b->n, a->sum += b->sum; if (b->max > a->max) a->max = b->max; }

int main(int argc, char **v) {
    if (argc != 10 || sscanf(v[8], "%d,%d,%d,%d,%d,%d", mix, mix + 1, mix + 2, mix + 3, mix + 4, mix + 5) != 6) { fprintf(stderr, "load PORT ROWS THREADS CONNS WARMUP_S SECONDS RATE MIX SEED\n"); return 2; }
    char *phases = v[7];
    port = atoi(v[1]), rows = atoll(v[2]), threads = atoi(v[3]), conns = atoi(v[4]), warmup = atof(v[5]), seconds = atof(v[6]), seed = strtoull(v[9], 0, 10);
    for (int i = 0; i < NOPS; i++) mixsum += mix[i];
    Thread *t = calloc((size_t)threads, sizeof *t); pthread_t *id = calloc((size_t)threads, sizeof *id);
    for (int i = 0; i < threads; i++) {
        t[i].no = (int)(seed * 100) + i, t[i].rng = seed * 1000003 + (uint64_t)i, t[i].cap = rows / threads + 16, t[i].live = malloc((size_t)t[i].cap * sizeof(Item));
        for (int64_t k = 1 + i; k <= rows; k += threads) t[i].live[t[i].nlive++] = (Item){k, -1};
    }
    for (char *r = strtok(phases, ","); r; r = strtok(0, ",")) {
        rate = atof(r);
        t0 = now();
        for (int i = 0; i < threads; i++) pthread_create(&id[i], 0, run, &t[i]);
        for (int i = 0; i < threads; i++) pthread_join(id[i], 0);
        static Hist all, reads, writes; memset(&all, 0, sizeof all), memset(&reads, 0, sizeof all), memset(&writes, 0, sizeof all); uint64_t st[6] = {0}, errors = 0, late = 0;
        for (int i = 0; i < threads; i++) {
            for (int k = 0; k < NOPS; k++) merge(&all, &t[i].h[k]), merge(k <= OWNER ? &reads : &writes, &t[i].h[k]);
            for (int k = 0; k < 6; k++) st[k] += t[i].status[k];
            errors += t[i].errors, late += t[i].late;
            memset(t[i].h, 0, sizeof t[i].h), memset(t[i].status, 0, sizeof t[i].status), t[i].errors = t[i].late = 0;
        }
        printf("{\"rps\": %.0f, ", (double)all.n / seconds);
        show("all", &all), printf(", "), show("reads", &reads), printf(", "), show("writes", &writes);
        printf(", \"s2\": %llu, \"s4\": %llu, \"s5\": %llu, \"errors\": %llu, \"late\": %llu}\n", (unsigned long long)st[2], (unsigned long long)st[4], (unsigned long long)st[5], (unsigned long long)errors, (unsigned long long)late);
        fflush(stdout);
    }
    return 0;
}
