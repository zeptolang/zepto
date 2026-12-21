// HTTPS: TLS between fetch.c and a socket, with the library in the TLS blob (tls.h).
//
// The library turns bytes into bytes: what the socket gives goes in, what must be sent and the plain text
// come out. So nothing here waits: a function that cannot go on says what it needs (fetch.h), and is
// called again.
#include "tls.h"
#include "fetch.h"
#include "rt.h"
#include "sys.h"

#define LINUX (rt_os == 0)

i64 now_(void);
extern char **rt_envp;
void flushOut(void);

// --- memory ---
//
// The library does not use the collected heap: the collector would have to know its pointers, and keys
// should not lie about. Every connection has a heap of its own, made of chunks from the system, and gives
// all of them back when it is closed. What all connections share (the roots) has one too. The library
// does not know about heaps: tls.c says whose turn it is (heap_now) before every call, and a block finds
// its chunk by its address.

enum { CHUNK = 1 << 18, LARGE = 1 << 16, CLASSES = 64 + 24 };

typedef struct Chunk {
    struct Heap *heap;
    struct Chunk *next, **link; // of the heap; link points to the pointer to this one
    u64 size;                   // bytes mapped, a multiple of CHUNK
} Chunk;

typedef struct Heap {
    Chunk *chunks;
    u8 *at, *end; // what is left of the newest chunk for small blocks
    void *free[CLASSES];
    i64 live;  // blocks in use
    bool dead; // closed: it goes away with its last block
} Heap;

static Heap *heap_now;
i64 tls_live_bytes, tls_live_heaps;

// size bytes (a multiple of CHUNK) at a multiple of CHUNK, or 0.
static Chunk *chunk_new(Heap *h, u64 size) {
    u8 *p = sys_mmap(size + CHUNK);
    if (!p) return 0;
    u8 *q = (u8 *)(((u64)p + CHUNK - 1) & ~(u64)(CHUNK - 1));
    if (q > p) sys_munmap(p, q - p);
    if (p + CHUNK > q) sys_munmap(q + size, p + CHUNK - q);
    tls_live_bytes += size;
    Chunk *c = (Chunk *)q;
    c->heap = h, c->size = size;
    return c;
}

static void chunk_link(Heap *h, Chunk *c) {
    c->next = h->chunks, c->link = &h->chunks;
    if (c->next) c->next->link = &c->next;
    h->chunks = c;
}

static void chunk_free(Chunk *c) {
    tls_live_bytes -= c->size;
    sys_munmap(c, c->size);
}

// A heap lives in its own first chunk.
static Heap *heap_new(void) {
    Chunk *c = chunk_new(0, CHUNK);
    if (!c) return 0;
    Heap *h = (Heap *)(c + 1); // zero, as the pages are new
    c->heap = h;
    chunk_link(h, c);
    h->at = (u8 *)(((u64)(h + 1) + 15) & ~(u64)15), h->end = (u8 *)c + CHUNK;
    tls_live_heaps++;
    return h;
}

static void heap_unmap(Heap *h) {
    tls_live_heaps--;
    for (Chunk *c = h->chunks, *next; c; c = next) {
        next = c->next; // the heap itself is in one of them
        chunk_free(c);
    }
}

static void heap_close(Heap *h) {
    h->dead = true;
    if (h->live == 0) heap_unmap(h);
}

// Blocks up to 1 KB in steps of 16 bytes, up to LARGE in four steps for each doubling.
static int size_class(u64 *n) {
    if (*n <= 1024) {
        *n = *n ? (*n + 15) & ~(u64)15 : 16;
        return *n / 16 - 1;
    }
    int top = 63 - __builtin_clzll(*n - 1); // 2^top < n <= 2^(top+1)
    u64 step = (u64)1 << (top - 2), k = (*n - 1 - ((u64)1 << top)) / step;
    *n = ((u64)1 << top) + (k + 1) * step;
    return 64 + (top - 10) * 4 + (int)k;
}

// The library gives a block back with the size and alignment it asked for, so blocks need no head.
static bool is_large(u64 n, u64 align) { return n > LARGE || align > 16; }

static void *tls_alloc(u64 n, u64 align) {
    Heap *h = heap_now;
    if (is_large(n, align)) { // a mapping of its own; the block starts after its head
        if (n > (u64)1 << 40 || align > CHUNK / 2) return 0;
        u64 at = align > 64 ? align : 64;
        Chunk *c = chunk_new(h, (n + at + CHUNK - 1) & ~(u64)(CHUNK - 1));
        if (!c) return 0;
        chunk_link(h, c);
        h->live++;
        return (u8 *)c + at;
    }
    int k = size_class(&n);
    void *p = h->free[k];
    if (p) h->free[k] = *(void **)p;
    else {
        if ((u64)(h->end - h->at) < n) {
            Chunk *c = chunk_new(h, CHUNK);
            if (!c) return 0;
            chunk_link(h, c);
            h->at = (u8 *)c + 64, h->end = (u8 *)c + CHUNK;
        }
        p = h->at;
        h->at += n;
    }
    h->live++;
    return p;
}

static void tls_free(void *p, u64 n, u64 align) {
    Chunk *c = (Chunk *)((u64)p & ~(u64)(CHUNK - 1));
    Heap *h = c->heap; // not always heap_now: the last connection of old roots frees them
    if (is_large(n, align)) {
        *c->link = c->next;
        if (c->next) c->next->link = c->link;
        chunk_free(c);
    } else {
        int k = size_class(&n);
        *(void **)p = h->free[k];
        h->free[k] = p;
    }
    if (--h->live == 0 && h->dead) heap_unmap(h);
}

// --- what the library asks for ---

static _Noreturn void die(const char *why, i64 n) {
    static const char head[] = "fatal error: TLS: ";
    flushOut();
    sys_write(2, (const u8 *)head, sizeof head - 1);
    sys_write(2, (const u8 *)why, n);
    sys_write(2, (const u8 *)"\n", 1);
    sys_exit(2);
}

static void tls_die(const u8 *p, u64 n) { die((const char *)p, (i64)n); }

// Keys are made of these numbers. A program that cannot have them must not go on: every way to continue
// would send data that others can read.
static void tls_random(u8 *p, u64 n) {
    while (n > 0) {
        i64 k = n > 256 ? 256 : (i64)n, r;
        if (LINUX) r = sys_call(278, 0, (i64)p, k, 0, 0, 0, 0); // getrandom
        else r = sys_call(0, 500, (i64)p, k, 0, 0, 0, 0) == 0 ? k : -1; // getentropy
        if (r == -4) continue; // EINTR
        if (r <= 0 || r > k) die("the system gives no random numbers", 34);
        p += r, n -= (u64)r;
    }
}

// --- the blob ---

static const TlsLink *link_;
static const TlsImage *image;
static TlsHost host;
static u64 page_size;

#define CALL(name, result, ...) ((result(*)(__VA_ARGS__))((u8 *)image + image->name))

void rt_tls_link(const TlsLink *l) { link_ = l; }

// The auxiliary vector of Linux stands behind the environment.
static u64 auxiliary(u64 what) {
    char **e = rt_envp;
    while (*e) e++;
    for (u64 *a = (u64 *)(e + 1); a[0]; a += 2)
        if (a[0] == what) return a[1];
    return 0;
}

// Adds the address of the image to every word that needs it. RELR: an even entry is the place of one
// word; an odd one is a map of the 63 words after the last place, its bit 0 being only the mark.
static void relocate(u8 *base, const TlsImage *m) {
    u64 *at = 0;
    for (const u64 *e = (const u64 *)(base + m->relr); e < (const u64 *)(base + m->relr_end); e++) {
        if (!(*e & 1)) {
            at = (u64 *)(base + *e);
            *at++ += (u64)base;
            continue;
        }
        for (u64 bits = *e >> 1, i = 0; bits; bits >>= 1, i++)
            if (bits & 1) at[i] += (u64)base;
        at += 63;
    }
}

static void load(void) {
    if (image) return;
    const TlsImage *m = (const TlsImage *)link_->image;
    if (m->magic != 0x31304253544c545a) die("the TLS part of this program is damaged", 39);
    relocate(link_->image, m);
    page_size = LINUX ? auxiliary(6) : 0x4000; // AT_PAGESZ
    if (page_size < 0x1000) page_size = 0x10000;
    // The tables of functions are complete now: as far as whole pages go, nobody can change them any more.
    u64 from = ((u64)link_->image + m->data + page_size - 1) & ~(page_size - 1);
    u64 to = ((u64)link_->image + m->const_end) & ~(page_size - 1);
    if (from < to) sys_call(226, 74, (i64)from, (i64)(to - from), 1, 0, 0, 0); // mprotect(PROT_READ)
    host.alloc = tls_alloc, host.free = tls_free, host.random = tls_random, host.now = now_, host.die = tls_die;
    // AT_HWCAP; every processor of Apple since the M1 has AES, PMULL, SHA256 and SHA512
    host.hwcap = LINUX ? auxiliary(16) : 1 << 3 | 1 << 4 | 1 << 6 | 1 << 21;
    image = m;
    CALL(init, void, const TlsHost *)(&host);
}

// --- who is trusted ---

static void *config; // of the library, with the roots; in a heap of its own
static Heap *config_heap;
static u64 config_stamp;
static i64 config_checked; // rt_now() when the files were last looked at
static void *reading;      // the list of roots being filled
static Str *name_now;      // of the connection that runs: for roots_system_check

static bool add_root(const u8 *der, i64 n) { return CALL(roots_add, u32, void *, const u8 *, u64)(reading, der, (u64)n); }

static u32 ask_system(const TlsPiece *chain, u64 n) { return roots_system_check(chain, (i64)n, name_now); }

// The roots are read once, and again when their files have changed: a service runs for months, and
// authorities come and go.
static bool trust(Str **why) {
    bool system = roots_system();
    if (config) {
        if (system || rt_now() - config_checked < 1000000000) return true;
        config_checked = rt_now();
        if (roots_stamp() == config_stamp) return true;
    } else if (system && !roots_system_open(link_, why)) return false;
    u64 stamp = system ? 0 : roots_stamp(); // before reading: a change meanwhile is seen the next time
    Heap *h = heap_now = heap_new();
    if (!h) return *why = S("out of memory"), false;
    reading = CALL(roots_new, void *, void)();
    if (!system && roots_read(add_root, why) < 0) {
        // give the list back, and go on with the old roots if there are any: an update may be half done
        CALL(config_free, void, const void *)(CALL(config_new, void *, void *, const u8 *, u64, void *)(reading, 0, 0, 0));
        heap_close(h);
        return config != 0;
    }
    void *c = CALL(config_new, void *, void *, const u8 *, u64, u32 (*)(const TlsPiece *, u64))(
        reading, tls_blocked[0], (u64)tls_blocked_n, system ? ask_system : 0);
    if (config) { // connections that still run keep the old one
        CALL(config_free, void, const void *)(config);
        heap_close(config_heap);
    }
    config = c, config_heap = h, config_stamp = stamp, config_checked = rt_now();
    return true;
}

// --- a connection ---

typedef struct Tls { // in the heap of the connection, which the collector does not see
    Heap *heap;
    void *conn;
    i64 taken; // plain text that write() has encrypted but not yet sent
} Tls;

enum { ROUNDS = 32 }; // after so many reads without a result the others get a turn: a server could feed us for ever

// The library works for this connection now.
static Tls *enter(Wire *w) {
    Tls *t = w->state;
    heap_now = t->heap, name_now = w->host;
    return t;
}

static Str *explain(Wire *w, Tls *t) {
    const u8 *p;
    u64 n;
    u32 code = CALL(error, u32, void *, const u8 **, u64 *)(t->conn, &p, &n);
    Str *more = str_new(p, (i64)n);
    switch (code) {
    case TLS_EXPIRED: return S("the certificate has expired");
    case TLS_NOT_YET: return S("the certificate is not valid yet, or the clock of this computer is wrong");
    case TLS_WRONG_NAME:
        if (n == 0) return rt_sprintf("the certificate is not for %s", w->host);
        return rt_sprintf("the certificate is for %s, not for %s", more, w->host);
    case TLS_UNKNOWN_ISSUER: return S("the certificate comes from an unknown authority, or the server does not send the certificates in between");
    case TLS_SELF_SIGNED: return S("the certificate is self-signed");
    case TLS_NOT_A_CA: return S("the certificate is signed by one that may not sign others");
    case TLS_CONSTRAINTS: return rt_sprintf("the authority of the certificate may not vouch for %s", w->host);
    case TLS_PURPOSE: return S("the certificate is not made for servers");
    case TLS_BLOCKED: return S("the certificate comes from an authority that is blocked because its keys are not safe");
    case TLS_WEAK: return S("the certificate has a key or signature that is too weak or unknown");
    case TLS_BAD_SIGNATURE: return S("a signature does not fit: the certificate is forged or damaged, or its RSA key has fewer than 2048 bits");
    case TLS_BAD_CERTIFICATE: return S("the certificate cannot be read");
    case TLS_CA_AS_SERVER: return S("the certificate belongs to an authority, not to a server");
    case TLS_REVOKED: return S("the certificate has been revoked");
    case TLS_SYSTEM: return rt_sprintf("macOS does not trust the certificate (error %d)", roots_system_status());
    case TLS_NOT_TLS: return S("the server does not speak TLS on this port: is it http:// instead of https://?");
    case TLS_OLD_VERSION: return S("the server offers neither TLS 1.2 nor TLS 1.3");
    case TLS_NOTHING_IN_COMMON: return S("the server offers no kind of encryption that is safe and known here");
    case TLS_DAMAGED: return S("the connection is damaged: TLS data does not fit");
    case TLS_ALERT: return rt_sprintf("the server refuses the connection (%s)", more);
    case TLS_NO_HTTP11: return S("the server does not speak HTTP/1.1");
    case TLS_CLIENT_CERTIFICATE: return S("the server wants a certificate from the client");
    default: return rt_sprintf("the server does not keep to the rules of TLS (%s)", more);
    }
}

static i64 failed(Wire *w, Tls *t) {
    w->why = explain(w, t);
    return WIRE_FAILED;
}

// Sends what the library has ready. 1: all of it, 0: the socket is full, or a negative errno.
static i64 flush(Wire *w, Tls *t) {
    for (;;) {
        u64 n;
        const u8 *p = CALL(out, const u8 *, void *, u64 *)(t->conn, &n);
        if (n == 0) return 1;
        i64 r = net_send(w->fd, p, (i64)n);
        if (net_would_block(r)) return 0;
        if (r < 0) return r;
        CALL(sent, u32, void *, u64)(t->conn, (u64)r);
    }
}

// Reads once from the socket into the library: its state, or a negative errno, or WIRE_WANT_READ, or
// WIRE_CUT when the other side has closed the socket.
static i64 feed(Wire *w, Tls *t) {
    u64 n;
    u8 *p = CALL(space, u8 *, void *, u64 *)(t->conn, &n);
    if (n == 0) return w->why = S("the server does not keep to the rules of TLS (a message without end)"), WIRE_FAILED;
    i64 r = sys_read(w->fd, p, (i64)n);
    if (net_would_block(r) || r == -4) return WIRE_WANT_READ;
    if (r == 0) return WIRE_CUT;
    return r < 0 ? r : (i64)CALL(fed, u32, void *, u64)(t->conn, (u64)r);
}

// The name as certificates have it: without the interface of an IPv6 address (fe80::1%3). The dot at the end
// of a full name (example.com.) is the business of the library.
static Str *plain_name(Str *s) {
    i64 n = 0;
    while (n < s->len && s->p[n] != '%') n++;
    return str_new(s->p, n);
}

static i64 tls_start(Wire *w) {
    if (!w->state) {
        load();
        if (!trust(&w->why)) return WIRE_FAILED;
        Heap *h = heap_now = heap_new();
        Tls *t = h ? tls_alloc(sizeof *t, 16) : 0;
        if (!t) return w->why = S("out of memory"), WIRE_FAILED;
        w->host = plain_name(w->host);
        t->heap = h, t->taken = 0;
        t->conn = CALL(new, void *, const void *, const u8 *, u64)(config, w->host->p, (u64)w->host->len);
        if (!t->conn) {
            tls_free(t, sizeof *t, 16);
            heap_close(h);
            return w->why = rt_sprintf("`%s` is not a name a certificate can have", w->host), WIRE_FAILED;
        }
        w->state = t;
        CALL(fed, u32, void *, u64)(t->conn, 0); // makes the first message
    }
    Tls *t = enter(w);
    i64 state = CALL(sent, u32, void *, u64)(t->conn, 0);
    for (i64 i = 0; i < ROUNDS; i++) {
        i64 r = flush(w, t); // also the alert that tells the server why we go
        if (state & TLS_FAILED) return failed(w, t);
        if (r < 0) return r;
        if (r == 0) return WIRE_WANT_WRITE;
        if (state & TLS_READY) return 0;
        state = feed(w, t);
        if (state == WIRE_CUT) return w->why = S("the server closed the connection before TLS was set up"), WIRE_FAILED;
        if (state < 0) return state;
    }
    return WIRE_WANT_READ;
}

static i64 tls_read(Wire *w, u8 *p, i64 n) {
    Tls *t = enter(w);
    i64 state = CALL(sent, u32, void *, u64)(t->conn, 0);
    for (i64 i = 0; i < ROUNDS; i++) {
        i64 k = (i64)CALL(read, u64, void *, u8 *, u64)(t->conn, p, (u64)n);
        if (k > 0) return k;
        // An answer to a change of keys may wait to be sent. If the socket is full or closed for it, reading
        // goes on all the same: what arrives counts.
        flush(w, t);
        if (state & TLS_FAILED) return failed(w, t);
        if (state & TLS_ENDED) return 0;
        state = feed(w, t);
        if (state < 0) return state; // WIRE_CUT: the socket ended without close_notify
    }
    return WIRE_WANT_READ;
}

// Says that bytes are taken only when they are sent: between two calls nothing waits here, and fetch may
// turn to reading.
static i64 tls_write(Wire *w, const u8 *p, i64 n) {
    Tls *t = enter(w);
    if (t->taken == 0) {
        i64 r = flush(w, t); // what the library itself had to say comes first
        if (r <= 0) return r == 0 ? WIRE_WANT_WRITE : r;
        t->taken = (i64)CALL(write, u64, void *, const u8 *, u64)(t->conn, p, (u64)n);
        if (t->taken == 0) {
            i64 state = CALL(sent, u32, void *, u64)(t->conn, 0);
            return state & TLS_FAILED ? failed(w, t) : -32; // peer sent close_notify: EPIPE
        }
    }
    i64 r = flush(w, t);
    if (r <= 0) return r == 0 ? WIRE_WANT_WRITE : r;
    r = t->taken, t->taken = 0;
    return r;
}

static void tls_close(Wire *w) {
    if (w->state) {
        Tls *t = enter(w);
        CALL(close, u32, void *)(t->conn);
        flush(w, t); // as much as the socket takes at once
        CALL(free, void, void *)(t->conn);
        Heap *h = t->heap;
        tls_free(t, sizeof *t, 16);
        heap_close(h);
        w->state = 0;
    }
    net_close(w->fd);
}

void tls_wire(Wire *w) {
    if (!link_ || !link_->image) failc("native: this program was linked without TLS");
    w->start = tls_start, w->read = tls_read, w->write = tls_write, w->close = tls_close;
}
