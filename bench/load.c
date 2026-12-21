/*
 * bench/load.c - Plain-C HTTP/1.1 keep-alive load generator for Zepto benchmarks.
 * Zero external dependencies; builds with clang on macOS and gcc on Linux:
 *   cc -O2 -Wall -Wextra -pthread -o load bench/load.c -lm
 *
 * Supports:
 * - N concurrent HTTP/1.1 keep-alive connections across T non-blocking poll() threads
 * - Warm-up duration followed by fixed measurement duration
 * - Weighted multi-request scenarios loaded from a length-prefixed request file
 * - Fixed-width {{SEQ000000}} (13 bytes) in-place unique sequence substitution
 * - Closed-loop mode (--rate 0) and coordinated-omission-free open-loop mode (--rate RPS)
 * - Log-linear HDR-style microsecond latency histogram (p50, p90, p95, p99, p99.9, max, mean)
 * - Separate 2xx/3xx/4xx/5xx/non-2xx and transport/timeout/parse error counters
 * - Machine-readable JSON output on stdout
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <math.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

/* ---------------- Time & PRNG ---------------- */

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct {
    uint64_t s[4];
} rng_t;

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed ? seed : 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_uniform(rng_t *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

/* ---------------- HDR-style log-linear histogram (microseconds) ---------------- */
/*
 * Sub-bucket width = 2^8 = 256 buckets per power-of-2 range -> <0.4% relative error.
 * Group 0: [0, 256) us, step 1 us
 * Group g (g >= 1): [2^(7+g), 2^(8+g)) us, step 2^(g-1) us
 * Groups 0..24 cover up to 2^32 us (~4294 seconds). Total buckets = 25 * 256 = 6400 (~51 KB).
 */
#define HIST_SUB_BITS 8
#define HIST_SUB_COUNT (1U << HIST_SUB_BITS)
#define HIST_GROUPS 25
#define HIST_BUCKETS (HIST_GROUPS * HIST_SUB_COUNT)

typedef struct {
    uint64_t buckets[HIST_BUCKETS];
    uint64_t count;
    uint64_t sum_us;
    uint64_t min_us;
    uint64_t max_us;
} hist_t;

static void hist_init(hist_t *h) {
    memset(h, 0, sizeof(*h));
    h->min_us = UINT64_MAX;
}

static inline unsigned hist_index(uint64_t v) {
    if (v < HIST_SUB_COUNT) return (unsigned)v;
    /* Find highest set bit position (floor(log2(v))) */
    unsigned bit = 63U - (unsigned)__builtin_clzll(v);
    unsigned group = bit - (HIST_SUB_BITS - 1U);
    if (group >= HIST_GROUPS) return HIST_BUCKETS - 1U;
    unsigned shift = group - 1U;
    unsigned sub = (unsigned)((v >> shift) & (HIST_SUB_COUNT - 1U));
    return group * HIST_SUB_COUNT + sub;
}

static inline uint64_t hist_value_at(unsigned idx) {
    unsigned group = idx >> HIST_SUB_BITS;
    unsigned sub = idx & (HIST_SUB_COUNT - 1U);
    if (group == 0) return (uint64_t)sub;
    unsigned shift = group - 1U;
    uint64_t base = (1ULL << (HIST_SUB_BITS - 1U + group));
    /* Return midpoint of bucket */
    return base + ((uint64_t)sub << shift) + (1ULL << shift) / 2ULL;
}

static inline void hist_record(hist_t *h, uint64_t us) {
    h->buckets[hist_index(us)]++;
    h->count++;
    h->sum_us += us;
    if (us < h->min_us) h->min_us = us;
    if (us > h->max_us) h->max_us = us;
}

static void hist_merge(hist_t *dst, const hist_t *src) {
    for (unsigned i = 0; i < HIST_BUCKETS; i++) dst->buckets[i] += src->buckets[i];
    dst->count += src->count;
    dst->sum_us += src->sum_us;
    if (src->min_us < dst->min_us) dst->min_us = src->min_us;
    if (src->max_us > dst->max_us) dst->max_us = src->max_us;
}

static uint64_t hist_quantile(const hist_t *h, double q) {
    if (h->count == 0) return 0;
    uint64_t target = (uint64_t)ceil(q * (double)h->count);
    if (target == 0) target = 1;
    if (target > h->count) target = h->count;
    uint64_t acc = 0;
    for (unsigned i = 0; i < HIST_BUCKETS; i++) {
        acc += h->buckets[i];
        if (acc >= target) {
            uint64_t v = hist_value_at(i);
            if (v > h->max_us) v = h->max_us;
            if (v < h->min_us) v = h->min_us;
            return v;
        }
    }
    return h->max_us;
}

/* ---------------- Scenario Requests ---------------- */

#define SEQ_TOKEN "{{SEQ000000}}"
#define SEQ_TOKEN_LEN 13

typedef struct {
    char *raw;
    size_t len;
    uint32_t weight;
    uint32_t cum_weight;
    int is_head;
    size_t *seq_offsets;
    size_t n_seq_offsets;
} req_tmpl_t;

typedef struct {
    req_tmpl_t *items;
    size_t count;
    uint32_t total_weight;
} scenario_t;

static int load_scenario(const char *path, scenario_t *sc) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "load: cannot open requests file %s: %s\n", path, strerror(errno));
        return -1;
    }
    memset(sc, 0, sizeof(*sc));
    size_t cap = 0;
    char line[256];
    while (fgets(line, sizeof(line), f)) {
        if (line[0] == '\n' || line[0] == '\r' || line[0] == '#') continue;
        unsigned long weight = 0;
        int is_head = 0;
        unsigned long raw_len = 0;
        if (sscanf(line, "REQ %lu %d %lu", &weight, &is_head, &raw_len) != 3) {
            fprintf(stderr, "load: malformed request header line: %s", line);
            fclose(f);
            return -1;
        }
        if (weight == 0) weight = 1;
        char *buf = (char *)malloc(raw_len + 1);
        if (!buf) { fclose(f); return -1; }
        if (raw_len > 0 && fread(buf, 1, raw_len, f) != raw_len) {
            fprintf(stderr, "load: truncated request payload (expected %lu bytes)\n", raw_len);
            free(buf);
            fclose(f);
            return -1;
        }
        buf[raw_len] = '\0';
        /* Consume optional trailing newline after payload */
        int ch = fgetc(f);
        if (ch != '\n' && ch != EOF) ungetc(ch, f);

        if (sc->count == cap) {
            cap = cap ? cap * 2 : 16;
            sc->items = (req_tmpl_t *)realloc(sc->items, cap * sizeof(req_tmpl_t));
        }
        req_tmpl_t *it = &sc->items[sc->count++];
        memset(it, 0, sizeof(*it));
        it->raw = buf;
        it->len = raw_len;
        it->weight = (uint32_t)weight;
        sc->total_weight += it->weight;
        it->cum_weight = sc->total_weight;
        it->is_head = is_head;

        /* Find all occurrences of {{SEQ000000}} */
        size_t off_cap = 0;
        for (size_t i = 0; i + SEQ_TOKEN_LEN <= raw_len; i++) {
            if (memcmp(buf + i, SEQ_TOKEN, SEQ_TOKEN_LEN) == 0) {
                if (it->n_seq_offsets == off_cap) {
                    off_cap = off_cap ? off_cap * 2 : 4;
                    it->seq_offsets = (size_t *)realloc(it->seq_offsets, off_cap * sizeof(size_t));
                }
                it->seq_offsets[it->n_seq_offsets++] = i;
                i += SEQ_TOKEN_LEN - 1;
            }
        }
    }
    fclose(f);
    if (sc->count == 0) {
        fprintf(stderr, "load: scenario file %s has no requests\n", path);
        return -1;
    }
    return 0;
}

static const req_tmpl_t *pick_req(const scenario_t *sc, rng_t *rng) {
    if (sc->count == 1) return &sc->items[0];
    uint32_t r = (uint32_t)(rng_next(rng) % sc->total_weight);
    size_t lo = 0, hi = sc->count - 1;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (sc->items[mid].cum_weight > r) hi = mid;
        else lo = mid + 1;
    }
    return &sc->items[lo];
}

/* ---------------- HTTP/1.1 Connection State Machine ---------------- */

typedef enum {
    CS_CLOSED = 0,
    CS_CONNECTING,
    CS_IDLE,
    CS_WRITING,
    CS_READ_HDR,
    CS_READ_BODY_LEN,
    CS_READ_CHUNK_SIZE,
    CS_READ_CHUNK_DATA,
    CS_READ_CHUNK_CRLF,
    CS_READ_CHUNK_TRAILER,
    CS_READ_EOF
} conn_state_t;

#define HDR_BUF_INIT 8192
#define HDR_BUF_MAX  (256 * 1024)
#define READ_SCRATCH 65536

typedef struct {
    int fd;
    conn_state_t state;

    /* Outgoing request */
    const req_tmpl_t *cur_req;
    char *send_buf;       /* dynamically allocated if request has SEQ placeholders */
    size_t send_cap;
    const char *send_ptr;
    size_t send_len;
    size_t send_off;

    /* Timing */
    uint64_t req_sched_ns;
    uint64_t req_active_ns; /* last I/O timestamp for timeout */
    int req_in_measure;

    /* Incoming response parsing */
    char *rbuf;
    size_t rcap;
    size_t rlen;
    size_t rpos;
    int status_code;
    int close_after;
    int chunked;
    uint64_t body_rem;
} conn_t;

typedef struct {
    uint64_t total_requests;
    uint64_t requests;
    uint64_t status_2xx;
    uint64_t status_3xx;
    uint64_t status_4xx;
    uint64_t status_5xx;
    uint64_t status_other;
    uint64_t connect_errors;
    uint64_t write_errors;
    uint64_t read_errors;
    uint64_t timeout_errors;
    uint64_t parse_errors;
    uint64_t queue_drops;
    uint64_t bytes_read;
    uint64_t bytes_written;
    hist_t hist;
} stats_t;

/* Pending open-loop arrival queue (ring buffer of scheduled timestamps) */
#define PENDING_CAP 65536

typedef struct {
    uint64_t buf[PENDING_CAP];
    size_t head;
    size_t tail;
    size_t count;
} sched_q_t;

typedef struct {
    const char *host;
    int port;
    int conns;
    int threads;
    double warmup_s;
    double duration_s;
    double rate;
    double timeout_s;
    uint64_t seed;
    int pace_uniform;
    scenario_t sc;
    struct sockaddr_in addr;
    uint64_t start_ns;
    uint64_t measure_start_ns;
    uint64_t measure_end_ns;
    uint64_t seq_counter;
} config_t;

typedef struct {
    int tid;
    const config_t *cfg;
    config_t *mut_cfg;
    int n_conns;
    double thread_rate;
    rng_t rng;
    stats_t stats;
    sched_q_t q;
} worker_t;

static void conn_close(conn_t *c) {
    if (c->fd >= 0) {
        close(c->fd);
        c->fd = -1;
    }
    c->state = CS_CLOSED;
    c->rlen = 0;
    c->rpos = 0;
    c->send_off = 0;
    c->cur_req = NULL;
}

static int conn_start_connect(conn_t *c, const struct sockaddr_in *addr, uint64_t now) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0) fcntl(fd, F_SETFL, flags | O_NONBLOCK);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

    int rc = connect(fd, (const struct sockaddr *)addr, sizeof(*addr));
    if (rc == 0) {
        c->fd = fd;
        c->state = CS_IDLE;
        c->req_active_ns = now;
        return 0;
    }
    if (errno == EINPROGRESS) {
        c->fd = fd;
        c->state = CS_CONNECTING;
        c->req_active_ns = now;
        return 0;
    }
    close(fd);
    return -1;
}

static void conn_begin_request(conn_t *c, worker_t *w, uint64_t sched_ns, uint64_t now) {
    const req_tmpl_t *tmpl = pick_req(&w->cfg->sc, &w->rng);
    c->cur_req = tmpl;
    if (tmpl->n_seq_offsets > 0) {
        if (c->send_cap < tmpl->len) {
            c->send_cap = tmpl->len + 64;
            c->send_buf = (char *)realloc(c->send_buf, c->send_cap);
        }
        memcpy(c->send_buf, tmpl->raw, tmpl->len);
        uint64_t seq = __sync_fetch_and_add(&w->mut_cfg->seq_counter, 1ULL);
        char num[24];
        snprintf(num, sizeof(num), "%013" PRIu64, seq);
        for (size_t i = 0; i < tmpl->n_seq_offsets; i++) {
            memcpy(c->send_buf + tmpl->seq_offsets[i], num, SEQ_TOKEN_LEN);
        }
        c->send_ptr = c->send_buf;
    } else {
        c->send_ptr = tmpl->raw;
    }
    c->send_len = tmpl->len;
    c->send_off = 0;
    c->req_sched_ns = sched_ns;
    c->req_active_ns = now;
    c->req_in_measure = (sched_ns >= w->cfg->measure_start_ns && sched_ns < w->cfg->measure_end_ns);
    c->state = CS_WRITING;
    c->status_code = 0;
    c->close_after = 0;
    c->chunked = 0;
    c->body_rem = 0;
}

static void finish_response(conn_t *c, worker_t *w, uint64_t now) {
    w->stats.total_requests++;
    if (c->req_in_measure) {
        w->stats.requests++;
        if (c->status_code >= 200 && c->status_code < 300) w->stats.status_2xx++;
        else if (c->status_code >= 300 && c->status_code < 400) w->stats.status_3xx++;
        else if (c->status_code >= 400 && c->status_code < 500) w->stats.status_4xx++;
        else if (c->status_code >= 500 && c->status_code < 600) w->stats.status_5xx++;
        else w->stats.status_other++;

        uint64_t lat_ns = (now > c->req_sched_ns) ? (now - c->req_sched_ns) : 0;
        hist_record(&w->stats.hist, lat_ns / 1000ULL);
    }
    c->cur_req = NULL;
    if (c->close_after) {
        conn_close(c);
    } else {
        /* Compact unread pipelined bytes if any */
        if (c->rpos > 0) {
            size_t rem = c->rlen - c->rpos;
            if (rem > 0) memmove(c->rbuf, c->rbuf + c->rpos, rem);
            c->rlen = rem;
            c->rpos = 0;
        }
        c->state = CS_IDLE;
    }
}

/* Case-insensitive ASCII prefix match */
static int starts_with_ci(const char *s, size_t n, const char *lit) {
    size_t ln = strlen(lit);
    if (n < ln) return 0;
    for (size_t i = 0; i < ln; i++) {
        if (tolower((unsigned char)s[i]) != tolower((unsigned char)lit[i])) return 0;
    }
    return 1;
}

static int contains_ci(const char *s, size_t n, const char *lit) {
    size_t ln = strlen(lit);
    if (ln == 0 || n < ln) return 0;
    for (size_t i = 0; i + ln <= n; i++) {
        if (starts_with_ci(s + i, n - i, lit)) return 1;
    }
    return 0;
}

/* Parse response headers in c->rbuf[c->rpos .. end_of_hdr]. Returns 0 on success, -1 on parse error. */
static int parse_headers(conn_t *c, size_t hdr_end) {
    const char *p = c->rbuf + c->rpos;
    size_t len = hdr_end - c->rpos;

    /* Find end of status line (may be headerless: HTTP/1.1 204 No Content\r\n\r\n) */
    const char *end = p + len;
    const char *nl = memchr(p, '\n', len);
    size_t slen = nl ? (size_t)(nl - p) : len;
    if (slen > 0 && p[slen - 1] == '\r') slen--;
    if (slen < 12 || memcmp(p, "HTTP/1.", 7) != 0) return -1;
    int http_minor = p[7] - '0';
    const char *sp = memchr(p, ' ', slen);
    if (!sp) return -1;
    while (sp < p + slen && *sp == ' ') sp++;
    if ((size_t)((p + slen) - sp) < 3) return -1;
    if (!isdigit((unsigned char)sp[0]) || !isdigit((unsigned char)sp[1]) || !isdigit((unsigned char)sp[2]))
        return -1;
    c->status_code = (sp[0] - '0') * 100 + (sp[1] - '0') * 10 + (sp[2] - '0');
    c->close_after = (http_minor == 0);
    c->chunked = 0;
    int has_cl = 0;
    uint64_t cl_val = 0;

    const char *cur = nl ? (nl + 1) : end;
    while (cur < end) {
        const char *lnl = memchr(cur, '\n', (size_t)(end - cur));
        if (!lnl) lnl = end;
        size_t llen = (size_t)(lnl - cur);
        if (llen > 0 && cur[llen - 1] == '\r') llen--;
        if (llen > 0) {
            const char *colon = memchr(cur, ':', llen);
            if (colon) {
                size_t klen = (size_t)(colon - cur);
                const char *val = colon + 1;
                size_t vlen = llen - klen - 1;
                while (vlen > 0 && (*val == ' ' || *val == '\t')) { val++; vlen--; }
                if (klen == 14 && starts_with_ci(cur, klen, "content-length")) {
                    char tmp[32];
                    size_t ncopy = vlen < sizeof(tmp) - 1 ? vlen : sizeof(tmp) - 1;
                    memcpy(tmp, val, ncopy);
                    tmp[ncopy] = '\0';
                    char *ep = NULL;
                    unsigned long long v = strtoull(tmp, &ep, 10);
                    if (ep != tmp) {
                        has_cl = 1;
                        cl_val = (uint64_t)v;
                    }
                } else if (klen == 17 && starts_with_ci(cur, klen, "transfer-encoding")) {
                    if (contains_ci(val, vlen, "chunked")) c->chunked = 1;
                } else if (klen == 10 && starts_with_ci(cur, klen, "connection")) {
                    if (contains_ci(val, vlen, "close")) c->close_after = 1;
                    else if (contains_ci(val, vlen, "keep-alive")) c->close_after = 0;
                }
            }
        }
        cur = (lnl < end) ? (lnl + 1) : end;
    }

    c->rpos = hdr_end + 4; /* advance past \r\n\r\n */

    if ((c->cur_req && c->cur_req->is_head) ||
        c->status_code == 204 || c->status_code == 304 ||
        (c->status_code >= 100 && c->status_code < 200)) {
        c->body_rem = 0;
        c->state = CS_READ_BODY_LEN;
    } else if (c->chunked) {
        c->state = CS_READ_CHUNK_SIZE;
    } else if (has_cl) {
        c->body_rem = cl_val;
        c->state = CS_READ_BODY_LEN;
    } else {
        c->close_after = 1;
        c->state = CS_READ_EOF;
    }
    return 0;
}

/* Process buffered data in c->rbuf[c->rpos .. c->rlen). Returns 1 if response completed, 0 need more, -1 error. */
static int conn_parse_buffered(conn_t *c, worker_t *w, uint64_t now) {
    for (;;) {
        size_t avail = c->rlen - c->rpos;
        if (c->state == CS_READ_HDR) {
            /* Search for \r\n\r\n */
            if (avail < 4) return 0;
            const char *base = c->rbuf + c->rpos;
            for (size_t i = 0; i + 3 < avail; i++) {
                if (base[i] == '\r' && base[i + 1] == '\n' && base[i + 2] == '\r' && base[i + 3] == '\n') {
                    if (parse_headers(c, c->rpos + i) < 0) return -1;
                    goto next_state;
                }
            }
            if (c->rlen > HDR_BUF_MAX) return -1;
            return 0;
        } else if (c->state == CS_READ_BODY_LEN) {
            if (c->body_rem == 0) {
                finish_response(c, w, now);
                return 1;
            }
            if (avail == 0) {
                c->rlen = c->rpos = 0;
                return 0;
            }
            uint64_t take = avail < c->body_rem ? (uint64_t)avail : c->body_rem;
            c->rpos += (size_t)take;
            c->body_rem -= take;
            if (c->rpos == c->rlen) c->rlen = c->rpos = 0;
            if (c->body_rem == 0) {
                finish_response(c, w, now);
                return 1;
            }
            return 0;
        } else if (c->state == CS_READ_CHUNK_SIZE) {
            if (avail < 2) return 0;
            const char *base = c->rbuf + c->rpos;
            const char *nl = memchr(base, '\n', avail);
            if (!nl) {
                if (avail > 1024) return -1;
                return 0;
            }
            size_t line_len = (size_t)(nl - base);
            char tmp[64];
            size_t nc = line_len < sizeof(tmp) - 1 ? line_len : sizeof(tmp) - 1;
            memcpy(tmp, base, nc);
            tmp[nc] = '\0';
            char *ep = NULL;
            unsigned long long sz = strtoull(tmp, &ep, 16);
            if (ep == tmp) return -1;
            c->rpos += line_len + 1;
            if (sz == 0) {
                c->state = CS_READ_CHUNK_TRAILER;
            } else {
                c->body_rem = (uint64_t)sz;
                c->state = CS_READ_CHUNK_DATA;
            }
        } else if (c->state == CS_READ_CHUNK_DATA) {
            if (avail == 0) {
                c->rlen = c->rpos = 0;
                return 0;
            }
            uint64_t take = avail < c->body_rem ? (uint64_t)avail : c->body_rem;
            c->rpos += (size_t)take;
            c->body_rem -= take;
            if (c->rpos == c->rlen) c->rlen = c->rpos = 0;
            if (c->body_rem == 0) {
                c->state = CS_READ_CHUNK_CRLF;
            } else {
                return 0;
            }
        } else if (c->state == CS_READ_CHUNK_CRLF) {
            if (avail < 2) return 0;
            if (c->rbuf[c->rpos] == '\r' && c->rbuf[c->rpos + 1] == '\n') {
                c->rpos += 2;
                c->state = CS_READ_CHUNK_SIZE;
            } else if (c->rbuf[c->rpos] == '\n') {
                c->rpos += 1;
                c->state = CS_READ_CHUNK_SIZE;
            } else {
                return -1;
            }
        } else if (c->state == CS_READ_CHUNK_TRAILER) {
            if (avail == 0) return 0;
            const char *base = c->rbuf + c->rpos;
            const char *nl = memchr(base, '\n', avail);
            if (!nl) return 0;
            size_t line_len = (size_t)(nl - base);
            c->rpos += line_len + 1;
            if (line_len == 0 || (line_len == 1 && base[0] == '\r')) {
                finish_response(c, w, now);
                return 1;
            }
        } else if (c->state == CS_READ_EOF) {
            c->rlen = c->rpos = 0;
            return 0;
        } else {
            return 0;
        }
    next_state:;
    }
}

static void conn_handle_write(conn_t *c, worker_t *w, uint64_t now) {
    while (c->send_off < c->send_len) {
        ssize_t n = send(c->fd, c->send_ptr + c->send_off, c->send_len - c->send_off, 0);
        if (n > 0) {
            c->send_off += (size_t)n;
            if (c->req_in_measure) w->stats.bytes_written += (uint64_t)n;
            c->req_active_ns = now;
        } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            return;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            if (c->req_in_measure) w->stats.write_errors++;
            conn_close(c);
            return;
        }
    }
    c->state = CS_READ_HDR;
    /* In case leftover data already arrived */
    if (c->rlen > c->rpos) {
        int rc = conn_parse_buffered(c, w, now);
        if (rc < 0) {
            if (c->req_in_measure) w->stats.parse_errors++;
            conn_close(c);
        }
    }
}

static void conn_handle_read(conn_t *c, worker_t *w, uint64_t now) {
    for (;;) {
        if (c->state == CS_READ_BODY_LEN || c->state == CS_READ_CHUNK_DATA || c->state == CS_READ_EOF) {
            /* Fast discard path when reading body bytes and buffer is empty */
            if (c->rlen == c->rpos && c->state != CS_READ_HDR) {
                c->rlen = c->rpos = 0;
            }
        }
        if (c->rlen == c->rcap) {
            if (c->rpos > 0) {
                size_t rem = c->rlen - c->rpos;
                if (rem > 0) memmove(c->rbuf, c->rbuf + c->rpos, rem);
                c->rlen = rem;
                c->rpos = 0;
            } else {
                size_t ncap = c->rcap * 2;
                if (ncap > HDR_BUF_MAX + READ_SCRATCH) {
                    if (c->req_in_measure) w->stats.parse_errors++;
                    conn_close(c);
                    return;
                }
                c->rbuf = (char *)realloc(c->rbuf, ncap);
                c->rcap = ncap;
            }
        }
        ssize_t n = recv(c->fd, c->rbuf + c->rlen, c->rcap - c->rlen, 0);
        if (n > 0) {
            c->rlen += (size_t)n;
            if (c->req_in_measure) w->stats.bytes_read += (uint64_t)n;
            c->req_active_ns = now;
            int rc = conn_parse_buffered(c, w, now);
            if (rc < 0) {
                if (c->req_in_measure) w->stats.parse_errors++;
                conn_close(c);
                return;
            }
            if (rc == 1) return; /* response done */
        } else if (n == 0) {
            if (c->state == CS_READ_EOF) {
                finish_response(c, w, now);
            } else {
                if (c->state != CS_IDLE && c->req_in_measure) w->stats.read_errors++;
                conn_close(c);
            }
            return;
        } else {
            if (errno == EAGAIN || errno == EWOULDBLOCK) return;
            if (errno == EINTR) continue;
            if (c->req_in_measure) w->stats.read_errors++;
            conn_close(c);
            return;
        }
    }
}

/* ---------------- Open-loop Schedule Helper ---------------- */

static uint64_t next_interarrival_ns(worker_t *w) {
    double mean_ns = 1e9 / w->thread_rate;
    if (w->cfg->pace_uniform) {
        return (uint64_t)(mean_ns + 0.5);
    }
    double u = rng_uniform(&w->rng);
    if (u < 1e-12) u = 1e-12;
    double dt = -log(u) * mean_ns;
    if (dt < 1.0) dt = 1.0;
    return (uint64_t)dt;
}

static void sched_push(worker_t *w, uint64_t ts) {
    if (w->q.count >= PENDING_CAP) {
        if (ts >= w->cfg->measure_start_ns && ts < w->cfg->measure_end_ns) {
            w->stats.queue_drops++;
        }
        return;
    }
    w->q.buf[w->q.tail] = ts;
    w->q.tail = (w->q.tail + 1) % PENDING_CAP;
    w->q.count++;
}

static int sched_pop(worker_t *w, uint64_t *out) {
    if (w->q.count == 0) return 0;
    *out = w->q.buf[w->q.head];
    w->q.head = (w->q.head + 1) % PENDING_CAP;
    w->q.count--;
    return 1;
}

/* ---------------- Worker Thread ---------------- */

static void *worker_main(void *arg) {
    worker_t *w = (worker_t *)arg;
    const config_t *cfg = w->cfg;
    int nc = w->n_conns;
    conn_t *conns = (conn_t *)calloc((size_t)nc, sizeof(conn_t));
    struct pollfd *pfds = (struct pollfd *)calloc((size_t)nc, sizeof(struct pollfd));
    int *pfd_map = (int *)calloc((size_t)nc, sizeof(int));

    uint64_t timeout_ns = (uint64_t)(cfg->timeout_s * 1e9);
    for (int i = 0; i < nc; i++) {
        conns[i].fd = -1;
        conns[i].state = CS_CLOSED;
        conns[i].rcap = READ_SCRATCH;
        conns[i].rbuf = (char *)malloc(conns[i].rcap);
    }

    int open_loop = (w->thread_rate > 0.0);
    uint64_t next_due_ns = cfg->start_ns;
    if (open_loop) {
        next_due_ns = now_ns() + next_interarrival_ns(w);
    }
    int measure_started = 0;

    /* Allow short drain (up to 1s) after measure_end_ns for requests started in window */
    uint64_t drain_end_ns = cfg->measure_end_ns + (timeout_ns < 2000000000ULL ? timeout_ns : 2000000000ULL);

    for (;;) {
        uint64_t now = now_ns();
        int past_end = (now >= cfg->measure_end_ns);
        if (!measure_started && now >= cfg->measure_start_ns) {
            measure_started = 1;
            /* Clear any pre-warmup open-loop backlog so warmup doesn't poison measurement */
            w->q.head = w->q.tail = w->q.count = 0;
            if (open_loop && next_due_ns < now) {
                next_due_ns = now + next_interarrival_ns(w);
            }
        }

        /* Generate due open-loop arrivals */
        if (open_loop && !past_end) {
            int gen_limit = 2048;
            while (next_due_ns <= now && gen_limit-- > 0) {
                if (next_due_ns < cfg->measure_end_ns) {
                    sched_push(w, next_due_ns);
                }
                next_due_ns += next_interarrival_ns(w);
            }
        }

        int inflight_measured = 0;
        int npfds = 0;

        for (int i = 0; i < nc; i++) {
            conn_t *c = &conns[i];
            if (c->state == CS_CLOSED && !past_end) {
                if (conn_start_connect(c, &cfg->addr, now) < 0) {
                    if (now >= cfg->measure_start_ns && now < cfg->measure_end_ns) {
                        w->stats.connect_errors++;
                    }
                    continue;
                }
            }
            if (c->state == CS_IDLE && !past_end) {
                if (open_loop) {
                    uint64_t sched_ts = 0;
                    if (sched_pop(w, &sched_ts)) {
                        conn_begin_request(c, w, sched_ts, now);
                        conn_handle_write(c, w, now);
                    }
                } else {
                    conn_begin_request(c, w, now, now);
                    conn_handle_write(c, w, now);
                }
            }
            /* Check timeout on active sockets */
            if (c->state != CS_CLOSED && c->state != CS_IDLE) {
                if (now > c->req_active_ns && (now - c->req_active_ns) >= timeout_ns) {
                    if (c->req_in_measure) w->stats.timeout_errors++;
                    conn_close(c);
                    continue;
                }
            }
            if (c->state != CS_CLOSED && c->state != CS_IDLE && c->req_in_measure) {
                inflight_measured++;
            }
            if (c->fd >= 0) {
                short ev = 0;
                if (c->state == CS_CONNECTING || c->state == CS_WRITING) ev = POLLOUT;
                else if (c->state == CS_IDLE) ev = POLLIN; /* detect server idle close */
                else ev = POLLIN;
                pfds[npfds].fd = c->fd;
                pfds[npfds].events = ev;
                pfds[npfds].revents = 0;
                pfd_map[npfds] = i;
                npfds++;
            }
        }

        if (past_end && (inflight_measured == 0 || now >= drain_end_ns)) {
            break;
        }

        /* Compute poll timeout in ms */
        int poll_ms = 5;
        if (open_loop && !past_end) {
            if (w->q.count > 0) {
                poll_ms = 0;
            } else if (next_due_ns > now) {
                uint64_t wait_us = (next_due_ns - now) / 1000ULL;
                if (wait_us < 1000ULL) poll_ms = 0; /* spin-poll sub-ms for accurate open-loop pacing */
                else {
                    uint64_t ms = wait_us / 1000ULL;
                    poll_ms = (ms < 5) ? (int)ms : 5;
                }
            } else {
                poll_ms = 0;
            }
        }
        if (past_end && poll_ms > 5) poll_ms = 5;

        int ready = 0;
        if (npfds > 0) {
            ready = poll(pfds, (nfds_t)npfds, poll_ms);
            if (ready == 0 && poll_ms == 0 && open_loop && !past_end && w->q.count == 0) {
                uint64_t tnow = now_ns();
                if (next_due_ns > tnow + 100000ULL) {
                    uint64_t slp = (next_due_ns - tnow) / 2ULL;
                    if (slp > 200000ULL) slp = 200000ULL;
                    struct timespec ts = {0, (long)slp};
                    nanosleep(&ts, NULL);
                }
            }
        } else if (poll_ms > 0) {
            struct timespec ts = {0, (long)poll_ms * 1000000L};
            nanosleep(&ts, NULL);
        }

        now = now_ns();
        if (ready > 0) {
            for (int k = 0; k < npfds; k++) {
                short rev = pfds[k].revents;
                if (!rev) continue;
                conn_t *c = &conns[pfd_map[k]];
                if (c->state == CS_CONNECTING) {
                    int err = 0;
                    socklen_t elen = sizeof(err);
                    if ((rev & (POLLERR | POLLHUP)) ||
                        getsockopt(c->fd, SOL_SOCKET, SO_ERROR, &err, &elen) < 0 || err != 0) {
                        if (now >= cfg->measure_start_ns && now < cfg->measure_end_ns) {
                            w->stats.connect_errors++;
                        }
                        conn_close(c);
                    } else {
                        c->state = CS_IDLE;
                        c->req_active_ns = now;
                    }
                    continue;
                }
                if (rev & POLLERR) {
                    if (c->state != CS_IDLE && c->req_in_measure) w->stats.read_errors++;
                    conn_close(c);
                    continue;
                }
                if (c->state == CS_IDLE) {
                    /* Server closed idle keep-alive socket; reconnect silently */
                    conn_close(c);
                    continue;
                }
                if ((rev & POLLOUT) && c->state == CS_WRITING) {
                    conn_handle_write(c, w, now);
                }
                if ((rev & (POLLIN | POLLHUP)) && c->state >= CS_READ_HDR) {
                    conn_handle_read(c, w, now);
                }
            }
        }
    }

    for (int i = 0; i < nc; i++) {
        conn_close(&conns[i]);
        free(conns[i].rbuf);
        free(conns[i].send_buf);
    }
    free(conns);
    free(pfds);
    free(pfd_map);
    return NULL;
}

/* ---------------- Fast Local HTTP/1.1 Mock Server (--mock-port) ---------------- */

#define MOCK_MAX_CONNS 256
#define MOCK_BUF_SIZE  (256 * 1024)

typedef struct {
    int fd;
    char *rbuf;
    size_t rlen;
    char *wbuf;
    size_t wlen;
    size_t woff;
    int close_after;
} mock_conn_t;

static volatile sig_atomic_t g_mock_stop = 0;
static void mock_sig_handler(int sig) { (void)sig; g_mock_stop = 1; }

static void mock_reset_conn(mock_conn_t *c) {
    if (c->fd >= 0) { close(c->fd); c->fd = -1; }
    c->rlen = 0; c->wlen = 0; c->woff = 0; c->close_after = 0;
}

static void mock_build_response(mock_conn_t *c, const char *method, const char *path,
                                const char *body, size_t body_len, int close_after) {
    c->close_after = close_after;
    const char *conn_hdr = close_after ? "close" : "keep-alive";
    if (strcmp(method, "GET") == 0 && strncmp(path, "/quote", 6) == 0) {
        char sym[64] = "ZPT";
        const char *q = strstr(path, "symbol=");
        if (q) {
            q += 7;
            size_t j = 0;
            while (q[j] && q[j] != '&' && q[j] != ' ' && j < sizeof(sym) - 1) {
                sym[j] = q[j];
                j++;
            }
            sym[j] = '\0';
        }
        unsigned sum = 0;
        for (size_t i = 0; sym[i]; i++) sum += (unsigned char)sym[i];
        double price = 42.5 + (double)(sum % 100) * 0.25;
        char jbody[256];
        int jlen = snprintf(jbody, sizeof(jbody),
                            "{\"symbol\":\"%s\",\"price\":%.2f,\"volume\":1000}", sym, price);
        c->wlen = (size_t)snprintf(c->wbuf, MOCK_BUF_SIZE,
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n"
            "Content-Length: %d\r\nConnection: %s\r\n\r\n%s",
            jlen, conn_hdr, jbody);
        c->woff = 0;
        return;
    }
    if (strcmp(method, "POST") == 0 && strncmp(path, "/echo", 5) == 0) {
        int hlen = snprintf(c->wbuf, MOCK_BUF_SIZE,
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n"
            "Content-Length: %zu\r\nConnection: %s\r\n\r\n",
            body_len, conn_hdr);
        if (hlen > 0 && (size_t)hlen + body_len <= MOCK_BUF_SIZE) {
            if (body_len > 0) memcpy(c->wbuf + hlen, body, body_len);
            c->wlen = (size_t)hlen + body_len;
            c->woff = 0;
            return;
        }
    }
    const char *nf = "{\"error\":\"not found\"}";
    c->wlen = (size_t)snprintf(c->wbuf, MOCK_BUF_SIZE,
        "HTTP/1.1 404 Not Found\r\nContent-Type: application/json\r\n"
        "Content-Length: %zu\r\nConnection: %s\r\n\r\n%s",
        strlen(nf), conn_hdr, nf);
    c->woff = 0;
}

static int run_mock_server(const char *host, int port) {
    signal(SIGTERM, mock_sig_handler);
    signal(SIGINT, mock_sig_handler);
    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    if (lfd < 0) return 1;
    int one = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    int fl = fcntl(lfd, F_GETFL, 0);
    if (fl >= 0) fcntl(lfd, F_SETFL, fl | O_NONBLOCK);

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    if (inet_pton(AF_INET, host, &addr.sin_addr) != 1) { close(lfd); return 2; }
    if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        fprintf(stderr, "load --mock-port: bind failed: %s\n", strerror(errno));
        close(lfd);
        return 1;
    }
    if (listen(lfd, 256) < 0) { close(lfd); return 1; }
    socklen_t alen = sizeof(addr);
    getsockname(lfd, (struct sockaddr *)&addr, &alen);
    printf("MOCK_READY %u\n", (unsigned)ntohs(addr.sin_port));
    fflush(stdout);

    mock_conn_t *cs = (mock_conn_t *)calloc(MOCK_MAX_CONNS, sizeof(mock_conn_t));
    for (int i = 0; i < MOCK_MAX_CONNS; i++) cs[i].fd = -1;
    struct pollfd pfds[MOCK_MAX_CONNS + 1];
    int pmap[MOCK_MAX_CONNS + 1];

    while (!g_mock_stop) {
        int np = 0;
        pfds[np].fd = lfd;
        pfds[np].events = POLLIN;
        pfds[np].revents = 0;
        pmap[np++] = -1;
        for (int i = 0; i < MOCK_MAX_CONNS; i++) {
            if (cs[i].fd < 0) continue;
            pfds[np].fd = cs[i].fd;
            pfds[np].events = (cs[i].woff < cs[i].wlen) ? POLLOUT : POLLIN;
            pfds[np].revents = 0;
            pmap[np++] = i;
        }
        int r = poll(pfds, (nfds_t)np, 50);
        if (r <= 0) continue;

        if (pfds[0].revents & POLLIN) {
            for (;;) {
                int cfd = accept(lfd, NULL, NULL);
                if (cfd < 0) break;
                int slot = -1;
                for (int i = 0; i < MOCK_MAX_CONNS; i++) {
                    if (cs[i].fd < 0) { slot = i; break; }
                }
                if (slot < 0) { close(cfd); continue; }
                int cfl = fcntl(cfd, F_GETFL, 0);
                if (cfl >= 0) fcntl(cfd, F_SETFL, cfl | O_NONBLOCK);
                setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
                if (!cs[slot].rbuf) cs[slot].rbuf = (char *)malloc(MOCK_BUF_SIZE);
                if (!cs[slot].wbuf) cs[slot].wbuf = (char *)malloc(MOCK_BUF_SIZE);
                cs[slot].fd = cfd;
                cs[slot].rlen = 0;
                cs[slot].wlen = 0;
                cs[slot].woff = 0;
                cs[slot].close_after = 0;
            }
        }

        for (int k = 1; k < np; k++) {
            short rev = pfds[k].revents;
            if (!rev) continue;
            mock_conn_t *c = &cs[pmap[k]];
            if (rev & POLLERR) { mock_reset_conn(c); continue; }
            if ((rev & POLLOUT) && c->woff < c->wlen) {
                while (c->woff < c->wlen) {
                    ssize_t n = send(c->fd, c->wbuf + c->woff, c->wlen - c->woff, 0);
                    if (n > 0) c->woff += (size_t)n;
                    else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
                    else if (n < 0 && errno == EINTR) continue;
                    else { mock_reset_conn(c); break; }
                }
                if (c->fd >= 0 && c->woff == c->wlen) {
                    c->wlen = c->woff = 0;
                    if (c->close_after) mock_reset_conn(c);
                }
                continue;
            }
            if ((rev & (POLLIN | POLLHUP)) && c->fd >= 0 && c->woff == c->wlen) {
                ssize_t n = recv(c->fd, c->rbuf + c->rlen, MOCK_BUF_SIZE - 1 - c->rlen, 0);
                if (n <= 0) {
                    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) continue;
                    mock_reset_conn(c);
                    continue;
                }
                c->rlen += (size_t)n;
                c->rbuf[c->rlen] = '\0';
                /* Check if full HTTP headers arrived */
                char *hend = strstr(c->rbuf, "\r\n\r\n");
                if (!hend) {
                    if (c->rlen >= MOCK_BUF_SIZE - 1) mock_reset_conn(c);
                    continue;
                }
                size_t hdr_bytes = (size_t)(hend - c->rbuf) + 4;
                size_t cl = 0;
                int close_after = 0;
                const char *cur = c->rbuf;
                while (cur < hend) {
                    const char *nl = strchr(cur, '\n');
                    if (!nl || nl > hend) break;
                    size_t ll = (size_t)(nl - cur);
                    if (starts_with_ci(cur, ll, "content-length:")) {
                        cl = (size_t)strtoull(cur + 15, NULL, 10);
                    } else if (starts_with_ci(cur, ll, "connection:") && contains_ci(cur, ll, "close")) {
                        close_after = 1;
                    }
                    cur = nl + 1;
                }
                if (c->rlen < hdr_bytes + cl) continue;
                char method[16] = "", path[512] = "";
                sscanf(c->rbuf, "%15s %511s", method, path);
                mock_build_response(c, method, path, c->rbuf + hdr_bytes, cl, close_after);
                size_t consumed = hdr_bytes + cl;
                if (c->rlen > consumed) {
                    memmove(c->rbuf, c->rbuf + consumed, c->rlen - consumed);
                    c->rlen -= consumed;
                } else {
                    c->rlen = 0;
                }
                /* Try immediate send */
                while (c->woff < c->wlen) {
                    ssize_t wn = send(c->fd, c->wbuf + c->woff, c->wlen - c->woff, 0);
                    if (wn > 0) c->woff += (size_t)wn;
                    else if (wn < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
                    else if (wn < 0 && errno == EINTR) continue;
                    else { mock_reset_conn(c); break; }
                }
                if (c->fd >= 0 && c->woff == c->wlen) {
                    c->wlen = c->woff = 0;
                    if (c->close_after) mock_reset_conn(c);
                }
            }
        }
    }

    for (int i = 0; i < MOCK_MAX_CONNS; i++) {
        mock_reset_conn(&cs[i]);
        free(cs[i].rbuf);
        free(cs[i].wbuf);
    }
    free(cs);
    close(lfd);
    return 0;
}

/* ---------------- Main ---------------- */

static void usage(void) {
    fprintf(stderr,
        "Usage: load --host 127.0.0.1 --port PORT --requests FILE\n"
        "            [--conns 16] [--threads 2] [--warmup 1.0] [--duration 5.0]\n"
        "            [--rate 0] [--pace poisson|uniform] [--timeout 5.0] [--seed 42]\n"
        "       load --mock-port PORT [--host 127.0.0.1]\n");
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);

    config_t cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.host = "127.0.0.1";
    cfg.port = 0;
    cfg.conns = 16;
    cfg.threads = 2;
    cfg.warmup_s = 1.0;
    cfg.duration_s = 5.0;
    cfg.rate = 0.0;
    cfg.timeout_s = 5.0;
    cfg.seed = 42;
    cfg.seq_counter = 1;
    const char *req_file = NULL;
    int mock_port = -1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--host") == 0 && i + 1 < argc) cfg.host = argv[++i];
        else if (strcmp(argv[i], "--mock-port") == 0 && i + 1 < argc) mock_port = atoi(argv[++i]);
        else if (strcmp(argv[i], "--port") == 0 && i + 1 < argc) cfg.port = atoi(argv[++i]);
        else if (strcmp(argv[i], "--requests") == 0 && i + 1 < argc) req_file = argv[++i];
        else if (strcmp(argv[i], "--conns") == 0 && i + 1 < argc) cfg.conns = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) cfg.threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--warmup") == 0 && i + 1 < argc) cfg.warmup_s = atof(argv[++i]);
        else if (strcmp(argv[i], "--duration") == 0 && i + 1 < argc) cfg.duration_s = atof(argv[++i]);
        else if (strcmp(argv[i], "--rate") == 0 && i + 1 < argc) cfg.rate = atof(argv[++i]);
        else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) cfg.timeout_s = atof(argv[++i]);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) cfg.seed = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--seq-start") == 0 && i + 1 < argc) cfg.seq_counter = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--pace") == 0 && i + 1 < argc) {
            const char *p = argv[++i];
            if (strcmp(p, "uniform") == 0) cfg.pace_uniform = 1;
            else if (strcmp(p, "poisson") == 0) cfg.pace_uniform = 0;
            else { usage(); return 2; }
        } else {
            usage();
            return 2;
        }
    }

    if (mock_port >= 0) {
        return run_mock_server(cfg.host, mock_port);
    }

    if (!req_file || cfg.port <= 0 || cfg.conns <= 0 || cfg.duration_s <= 0.0) {
        usage();
        return 2;
    }
    if (cfg.threads <= 0) cfg.threads = 1;
    if (cfg.threads > cfg.conns) cfg.threads = cfg.conns;

    if (load_scenario(req_file, &cfg.sc) < 0) return 1;

    memset(&cfg.addr, 0, sizeof(cfg.addr));
    cfg.addr.sin_family = AF_INET;
    cfg.addr.sin_port = htons((uint16_t)cfg.port);
    if (inet_pton(AF_INET, cfg.host, &cfg.addr.sin_addr) != 1) {
        fprintf(stderr, "load: invalid IPv4 host: %s\n", cfg.host);
        return 2;
    }

    cfg.start_ns = now_ns();
    cfg.measure_start_ns = cfg.start_ns + (uint64_t)(cfg.warmup_s * 1e9);
    cfg.measure_end_ns = cfg.measure_start_ns + (uint64_t)(cfg.duration_s * 1e9);

    worker_t *workers = (worker_t *)calloc((size_t)cfg.threads, sizeof(worker_t));
    pthread_t *tids = (pthread_t *)calloc((size_t)cfg.threads, sizeof(pthread_t));

    int base_c = cfg.conns / cfg.threads;
    int extra_c = cfg.conns % cfg.threads;

    for (int i = 0; i < cfg.threads; i++) {
        workers[i].tid = i;
        workers[i].cfg = &cfg;
        workers[i].mut_cfg = &cfg;
        workers[i].n_conns = base_c + (i < extra_c ? 1 : 0);
        workers[i].thread_rate = cfg.rate > 0.0 ? (cfg.rate / (double)cfg.threads) : 0.0;
        rng_seed(&workers[i].rng, cfg.seed + (uint64_t)(i + 1) * 0x9e3779b97f4a7c15ULL);
        hist_init(&workers[i].stats.hist);
        if (pthread_create(&tids[i], NULL, worker_main, &workers[i]) != 0) {
            fprintf(stderr, "load: pthread_create failed\n");
            return 1;
        }
    }

    stats_t total;
    memset(&total, 0, sizeof(total));
    hist_init(&total.hist);
    for (int i = 0; i < cfg.threads; i++) {
        pthread_join(tids[i], NULL);
        total.total_requests += workers[i].stats.total_requests;
        total.requests += workers[i].stats.requests;
        total.status_2xx += workers[i].stats.status_2xx;
        total.status_3xx += workers[i].stats.status_3xx;
        total.status_4xx += workers[i].stats.status_4xx;
        total.status_5xx += workers[i].stats.status_5xx;
        total.status_other += workers[i].stats.status_other;
        total.connect_errors += workers[i].stats.connect_errors;
        total.write_errors += workers[i].stats.write_errors;
        total.read_errors += workers[i].stats.read_errors;
        total.timeout_errors += workers[i].stats.timeout_errors;
        total.parse_errors += workers[i].stats.parse_errors;
        total.queue_drops += workers[i].stats.queue_drops;
        total.bytes_read += workers[i].stats.bytes_read;
        total.bytes_written += workers[i].stats.bytes_written;
        hist_merge(&total.hist, &workers[i].stats.hist);
    }

    double elapsed_s = cfg.duration_s;
    double rps = elapsed_s > 0.0 ? (double)total.requests / elapsed_s : 0.0;
    uint64_t non_2xx = total.status_3xx + total.status_4xx + total.status_5xx + total.status_other;
    uint64_t errors = total.connect_errors + total.write_errors + total.read_errors +
                      total.timeout_errors + total.parse_errors + total.queue_drops;
    double mean_us = total.hist.count > 0 ? (double)total.hist.sum_us / (double)total.hist.count : 0.0;
    uint64_t min_us = total.hist.count > 0 ? total.hist.min_us : 0;
    uint64_t max_us = total.hist.count > 0 ? total.hist.max_us : 0;

    printf("{\n"
           "  \"mode\": \"%s\",\n"
           "  \"target_rate\": %.2f,\n"
           "  \"conns\": %d,\n"
           "  \"threads\": %d,\n"
           "  \"warmup_s\": %.3f,\n"
           "  \"duration_s\": %.3f,\n"
           "  \"elapsed_s\": %.6f,\n"
           "  \"total_requests\": %" PRIu64 ",\n"
           "  \"requests\": %" PRIu64 ",\n"
           "  \"rps\": %.2f,\n"
           "  \"status_2xx\": %" PRIu64 ",\n"
           "  \"status_3xx\": %" PRIu64 ",\n"
           "  \"status_4xx\": %" PRIu64 ",\n"
           "  \"status_5xx\": %" PRIu64 ",\n"
           "  \"status_other\": %" PRIu64 ",\n"
           "  \"non_2xx\": %" PRIu64 ",\n"
           "  \"errors\": %" PRIu64 ",\n"
           "  \"connect_errors\": %" PRIu64 ",\n"
           "  \"write_errors\": %" PRIu64 ",\n"
           "  \"read_errors\": %" PRIu64 ",\n"
           "  \"timeout_errors\": %" PRIu64 ",\n"
           "  \"parse_errors\": %" PRIu64 ",\n"
           "  \"queue_drops\": %" PRIu64 ",\n"
           "  \"bytes_read\": %" PRIu64 ",\n"
           "  \"bytes_written\": %" PRIu64 ",\n"
           "  \"latency_us\": {\n"
           "    \"min\": %" PRIu64 ",\n"
           "    \"mean\": %.2f,\n"
           "    \"p50\": %" PRIu64 ",\n"
           "    \"p90\": %" PRIu64 ",\n"
           "    \"p95\": %" PRIu64 ",\n"
           "    \"p99\": %" PRIu64 ",\n"
           "    \"p999\": %" PRIu64 ",\n"
           "    \"max\": %" PRIu64 "\n"
           "  }\n"
           "}\n",
           cfg.rate > 0.0 ? "open" : "closed",
           cfg.rate, cfg.conns, cfg.threads, cfg.warmup_s, cfg.duration_s, elapsed_s,
           total.total_requests, total.requests, rps,
           total.status_2xx, total.status_3xx, total.status_4xx, total.status_5xx, total.status_other,
           non_2xx, errors,
           total.connect_errors, total.write_errors, total.read_errors,
           total.timeout_errors, total.parse_errors, total.queue_drops,
           total.bytes_read, total.bytes_written,
           min_us, mean_us,
           hist_quantile(&total.hist, 0.50),
           hist_quantile(&total.hist, 0.90),
           hist_quantile(&total.hist, 0.95),
           hist_quantile(&total.hist, 0.99),
           hist_quantile(&total.hist, 0.999),
           max_us);

    for (size_t i = 0; i < cfg.sc.count; i++) {
        free(cfg.sc.items[i].raw);
        free(cfg.sc.items[i].seq_offsets);
    }
    free(cfg.sc.items);
    free(workers);
    free(tids);
    return 0;
}
