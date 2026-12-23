// Names and sockets for fetch (fetch.h): /etc/hosts, /etc/resolv.conf and a DNS client, modelled on Go's
// own resolver (in its package net: client, hosts, resolv.conf, order of addresses), so that a name gives
// the same addresses and the same errors as in the Go build on Linux. Everything waits through rt_wait,
// so other routes run meanwhile. Two things are quicker than in Go:
//   - the second server is asked when the first has not answered for 0.3 s (Go: 5 s), and the first may
//     still answer. Not all at once as musl does: a public second server would then say "no such host"
//     to a name that only the first, internal one knows.
//   - when A has brought addresses, AAAA gets one more second, and the other way round.
// Where it leaves Go on purpose: A/AAAA records whose RDLENGTH is not 4/16 or runs past the packet
// are refused (Go's dnsmessage reads across record boundaries), and AAAA's "no such host" never
// masks a real error of A.
//
// Not here: nsswitch.conf (the order is always files, then DNS), mDNS (.local), and on macOS the
// resolvers of single domains that a VPN sets up (scutil --dns); /etc/resolv.conf has the main ones.
#include "desc.h"
#include "fetch.h"
#include "rt.h"
#include "sys.h"

#define LINUX (rt_os == 0)
#define MS ((i64)1000000)

Str *rt_errno_text(i64 e);
extern bool rt_arena_on;

const char *dns_resolv_conf, *dns_hosts;

i64 net_wait(FdWait *w, i64 n, i64 until) {
    i64 now = rt_now();
    i64 r = rt_wait(w, n, until <= now ? 0 : (until - now + MS - 1) / MS);
    return r < 0 ? NET_STOP : r;
}

// --- sockets ---

bool net_would_block(i64 r) { return r == -(LINUX ? 11 : 35); }
bool net_pending(i64 r) { return r == -(LINUX ? 115 : 36) || r == -4; }

void net_close(i64 fd) { sys_call(57, 6, fd, 0, 0, 0, 0, 0); }

i64 net_socket(i64 v6, bool udp) {
    i64 fam = v6 ? (LINUX ? 10 : 30) : 2, type = udp ? 2 : 1, one = 1;
    if (LINUX) return sys_call(198, 0, fam, type | 0x800 | 0x80000, 0, 0, 0, 0); // SOCK_NONBLOCK | SOCK_CLOEXEC
    i64 fd = sys_call(0, 97, fam, type, 0, 0, 0, 0);
    if (fd < 0) return fd;
    sys_call(0, 92, fd, 4, 4, 0, 0, 0);                    // F_SETFL, O_NONBLOCK
    sys_call(0, 92, fd, 2, 1, 0, 0, 0);                    // F_SETFD, FD_CLOEXEC
    sys_call(0, 105, fd, 0xffff, 0x1022, (i64)&one, 4, 0); // SO_NOSIGPIPE
    return fd;
}

i64 net_connect(i64 fd, NetAddr *a, i64 port) {
    u8 sa[28];
    memset(sa, 0, sizeof sa);
    i64 len = a->v6 ? 28 : 16, fam = a->v6 ? (LINUX ? 10 : 30) : 2;
    if (LINUX) sa[0] = (u8)fam;
    else sa[0] = (u8)len, sa[1] = (u8)fam;
    sa[2] = (u8)(port >> 8), sa[3] = (u8)port;
    memcpy(sa + (a->v6 ? 8 : 4), a->ip, a->v6 ? 16 : 4);
    if (a->v6)
        for (int i = 0; i < 4; i++) sa[24 + i] = (u8)(a->scope >> (8 * i));
    return sys_call(203, 98, fd, (i64)sa, len, 0, 0, 0);
}

// The address of one side of a socket: getsockname, or getpeername for the other side.
static i64 sock_name(i64 fd, bool peer, NetAddr *a, i64 *port) {
    u8 sa[64];
    memset(sa, 0, sizeof sa);
    i32 len = sizeof sa;
    i64 r = peer ? sys_call(205, 31, fd, (i64)sa, (i64)&len, 0, 0, 0) : sys_call(204, 32, fd, (i64)sa, (i64)&len, 0, 0, 0);
    if (r < 0) return r;
    i64 fam = LINUX ? sa[0] : sa[1];
    memset(a, 0, sizeof *a);
    a->v6 = fam != 2;
    memcpy(a->ip, sa + (a->v6 ? 8 : 4), a->v6 ? 16 : 4);
    *port = sa[2] << 8 | sa[3];
    return 0;
}

i64 net_connected(i64 fd) {
    i32 e = 0, len = 4;
    i64 r = sys_call(209, 118, fd, LINUX ? 1 : 0xffff, LINUX ? 4 : 0x1007, (i64)&e, (i64)&len, 0); // SO_ERROR
    if (r < 0) return r;
    if (e) return -(i64)e;
    NetAddr a;
    i64 port;
    return sock_name(fd, true, &a, &port) == 0;
}

i64 net_send(i64 fd, const u8 *p, i64 n) { // no SIGPIPE: MSG_NOSIGNAL on Linux, SO_NOSIGPIPE on macOS
    return sys_call(206, 133, fd, (i64)p, n, LINUX ? 0x4000 : 0, 0, 0);
}

// --- addresses as text ---

static i64 hex_digit(u8 c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1; }

static bool parse_v4(const u8 *p, i64 n, u8 *out) { // netip: four numbers without leading zeros
    i64 part = 0, digits = 0, v = 0;
    for (i64 i = 0; i <= n; i++) {
        if (i == n || p[i] == '.') {
            if (digits == 0 || part == 4) return false;
            out[part++] = (u8)v;
            v = digits = 0;
        } else if (p[i] >= '0' && p[i] <= '9') {
            if (digits == 1 && v == 0) return false;
            v = v * 10 + (p[i] - '0'), digits++;
            if (v > 255) return false;
        } else {
            return false;
        }
    }
    return part == 4;
}

i64 net_parse_ip(const u8 *p, i64 n, NetAddr *a) {
    memset(a, 0, sizeof *a);
    bool colon = false;
    i64 zone = n;
    for (i64 i = 0; i < n && !colon; i++) {
        if (p[i] == '.') return parse_v4(p, n, a->ip);
        if (p[i] == '%') return 0;
        colon = p[i] == ':';
    }
    if (!colon) return 0;
    for (i64 i = 0; i < n && zone == n; i++)
        if (p[i] == '%') zone = i;
    if (zone == n - 1) return 0;
    a->v6 = 1;
    i64 i = 0, k = 0, gap = -1, e = zone; // gap: where :: stands
    if (e >= 2 && p[0] == ':' && p[1] == ':') gap = 0, i = 2;
    while (i < e && k < 16) {
        i64 s = i, v = 0;
        while (i < e && hex_digit(p[i]) >= 0 && i - s < 5) v = v * 16 + hex_digit(p[i++]);
        if (i == s || i - s > 4) return 0;
        if (i < e && p[i] == '.') { // the last four bytes as IPv4
            if ((gap < 0 && k != 12) || k + 4 > 16 || !parse_v4(p + s, e - s, a->ip + k)) return 0;
            k += 4, i = e;
            break;
        }
        a->ip[k++] = (u8)(v >> 8), a->ip[k++] = (u8)v;
        if (i == e) break;
        if (p[i] != ':' || i + 1 == e) return 0;
        i++;
        if (p[i] == ':') {
            if (gap >= 0) return 0;
            gap = k, i++;
        }
    }
    if (i != e) return 0;
    if (k < 16) {
        if (gap < 0) return 0;
        i64 n0 = 16 - k;
        for (i64 j = k - 1; j >= gap; j--) a->ip[j + n0] = a->ip[j];
        for (i64 j = gap; j < gap + n0; j++) a->ip[j] = 0;
    } else if (gap >= 0) {
        return 0;
    }
    bool mapped = a->ip[10] == 0xff && a->ip[11] == 0xff;
    for (i64 j = 0; j < 10; j++) mapped = mapped && a->ip[j] == 0;
    if (mapped) {
        u8 v4[4];
        memcpy(v4, a->ip + 12, 4);
        memset(a, 0, sizeof *a);
        memcpy(a->ip, v4, 4);
        return 1;
    }
    for (i64 j = zone + 1; j < n; j++) {
        if (p[j] < '0' || p[j] > '9' || a->scope > 400000000) return -1;
        a->scope = a->scope * 10 + (p[j] - '0');
    }
    return 1;
}

Str *net_show(NetAddr *a, i64 port) {
    if (a->none) return rt_sprintf(":%d", port);
    if (!a->v6) return rt_sprintf("%d.%d.%d.%d:%d", (i64)a->ip[0], (i64)a->ip[1], (i64)a->ip[2], (i64)a->ip[3], port);
    i64 best = -1, len = 1, at = -1, run = 0; // the longest run of zeros, if it is two fields or more
    for (i64 k = 0; k < 8; k++) {
        if (a->ip[2 * k] || a->ip[2 * k + 1]) {
            run = 0;
            continue;
        }
        if (run++ == 0) at = k;
        if (run > len) best = at, len = run;
    }
    static const char hx[] = "0123456789abcdef";
    u8 b[64];
    i64 n = 0;
    b[n++] = '[';
    for (i64 k = 0; k < 8; k++) {
        if (k == best) {
            b[n++] = ':', b[n++] = ':';
            k += len - 1;
            continue;
        }
        if (k > 0 && b[n - 1] != ':') b[n++] = ':';
        i64 v = a->ip[2 * k] << 8 | a->ip[2 * k + 1];
        for (int s = 12; s >= 0; s -= 4)
            if (v >> s || s == 0) b[n++] = (u8)hx[v >> s & 15];
    }
    Str *t = str_new(b, n);
    return a->scope ? rt_sprintf("%s%%%d]:%d", t, a->scope, port) : rt_sprintf("%s]:%d", t, port);
}

static Str *side(i64 fd, bool peer) {
    NetAddr a;
    i64 port;
    if (sock_name(fd, peer, &a, &port) < 0) return S("?");
    return net_show(&a, port);
}

Str *net_local(i64 fd) { return side(fd, false); }
Str *net_remote(i64 fd) { return side(fd, true); }

// --- the two files, read again when five seconds have gone by ---

typedef struct CachedFile {
    const char *path;
    Str *text;
    i64 until;
} CachedFile;
static CachedFile file_hosts, file_resolv;

enum { MAX_FILE = 32 << 20 };

static Str *read_cached(CachedFile *c, const char *path) {
    i64 now = rt_now();
    if (c->text && c->path == path && now < c->until) return c->text;
    bool arena = rt_arena_on;
    rt_arena_on = false; // it outlives the request
    i64 fd = LINUX ? sys_call(56, 0, -100, (i64)path, 0x80000, 0, 0, 0) : sys_call(0, 5, (i64)path, 0x1000000, 0, 0, 0, 0);
    i64 cap = 4096, n = 0;
    u8 *b = rt_alloc(cap, ATOMIC);
    while (fd >= 0 && n < MAX_FILE) {
        if (n == cap) {
            u8 *nb = rt_alloc(cap * 2, ATOMIC);
            memcpy(nb, b, n);
            b = nb, cap *= 2;
        }
        i64 r = sys_read(fd, b + n, cap - n);
        if (r == -4) continue;
        if (r <= 0) break;
        n += r;
    }
    if (fd >= 0) net_close(fd);
    c->text = str_new(b, n), c->path = path, c->until = now + 5000 * MS;
    rt_arena_on = arena;
    return c->text;
}

static bool blank(u8 c) { return c == ' ' || c == '\t' || c == '\r'; }
static u8 low(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

// The next word of p[*at..end): its place and length; false if there is none.
static bool word(const u8 *p, i64 *at, i64 end, const u8 **w, i64 *n) {
    i64 s = *at;
    while (s < end && blank(p[s])) s++;
    i64 e = s;
    while (e < end && !blank(p[e])) e++;
    *at = e, *w = p + s, *n = e - s;
    return e > s;
}

static i64 line_end(Str *t, i64 at) {
    while (at < t->len && t->p[at] != '\n') at++;
    return at;
}

static i64 no_last_dot(const u8 *p, i64 n) { // "a.b." is "a.b", but "a." is not "a" (absDomainName)
    i64 dots = 0;
    for (i64 i = 0; i < n; i++) dots += p[i] == '.';
    return dots > 1 && p[n - 1] == '.' ? n - 1 : n;
}

static bool same_name(const u8 *a, i64 n, const u8 *b, i64 m) {
    n = no_last_dot(a, n), m = no_last_dot(b, m);
    if (n != m) return false;
    for (i64 i = 0; i < n; i++)
        if (low(a[i]) != low(b[i])) return false;
    return true;
}

static i64 from_hosts(Str *name, NetAddr *out) {
    Str *t = read_cached(&file_hosts, dns_hosts ? dns_hosts : "/etc/hosts");
    i64 n = 0;
    for (i64 at = 0, e; at < t->len && n < DNS_MAX; at = e + 1) {
        e = line_end(t, at);
        i64 end = at, len;
        while (end < e && t->p[end] != '#') end++;
        const u8 *w;
        NetAddr a;
        if (!word(t->p, &at, end, &w, &len) || net_parse_ip(w, len, &a) != 1) continue;
        bool found = false;
        while (!found && word(t->p, &at, end, &w, &len)) found = same_name(w, len, name->p, name->len);
        if (found) out[n++] = a;
    }
    return n;
}

// --- /etc/resolv.conf ---

typedef struct Server {
    NetAddr a;
    i64 port;
} Server;

enum { MAX_SERVERS = 3, MAX_SEARCH = 16 };

typedef struct Conf {
    Server servers[MAX_SERVERS];
    i64 nservers, ndots, timeout, attempts; // timeout in seconds
    bool rotate, single, tcp, ad;
    Str *search[MAX_SEARCH]; // each with a dot at the end
    i64 nsearch;
} Conf;

static i64 number(const u8 *p, i64 n) { // the digits at the start; -1 without any; large ones are cut
    i64 v = 0, i = 0;
    for (; i < n && p[i] >= '0' && p[i] <= '9'; i++)
        if (v < 100000) v = v * 10 + (p[i] - '0');
    return i ? v : -1;
}

static bool is_word(const u8 *p, i64 n, const char *s) {
    i64 k = 0;
    while (s[k]) k++;
    return n == k && memcmp(p, s, k) == 0;
}

// "ndots:5": true for the option s, with its number in *v, at least min
static bool option(const u8 *p, i64 n, const char *s, i64 min, i64 *v) {
    i64 k = 0;
    while (s[k]) k++;
    if (n < k || memcmp(p, s, k) != 0) return false;
    *v = number(p + k, n - k);
    if (*v < min) *v = min;
    return true;
}

static Str *rooted(const u8 *p, i64 n) {
    u8 *b;
    bool dot = n > 0 && p[n - 1] == '.';
    Str *s = str_buf(n + !dot, &b);
    if (n > 0) memcpy(b, p, n);
    if (!dot) b[n] = '.';
    return s;
}

static bool parse_server(const u8 *p, i64 n, Server *s) {
    s->port = 53;
    if (n > 2 && p[0] == '[') { // [address]:port, as OpenBSD writes it; glibc and Go ignore such a line
        i64 e = 1;
        while (e < n && p[e] != ']') e++;
        if (e == n || net_parse_ip(p + 1, e - 1, &s->a) != 1) return false;
        if (e + 1 == n) return true;
        s->port = p[e + 1] == ':' ? number(p + e + 2, n - e - 2) : -1;
        return s->port > 0 && s->port < 65536;
    }
    return net_parse_ip(p, n, &s->a) == 1;
}

static Conf *read_conf(void) {
    Conf *c = rt_alloc(sizeof(Conf), SCAN);
    c->ndots = 1, c->timeout = 5, c->attempts = 2;
    Str *t = read_cached(&file_resolv, dns_resolv_conf ? dns_resolv_conf : "/etc/resolv.conf");
    for (i64 at = 0, e; at < t->len; at = e + 1) {
        e = line_end(t, at);
        const u8 *k, *w;
        i64 kn, n;
        if (t->p[at] == ';' || t->p[at] == '#' || !word(t->p, &at, e, &k, &kn)) continue;
        if (is_word(k, kn, "nameserver")) {
            if (c->nservers < MAX_SERVERS && word(t->p, &at, e, &w, &n) && parse_server(w, n, &c->servers[c->nservers])) c->nservers++;
        } else if (is_word(k, kn, "domain")) {
            if (word(t->p, &at, e, &w, &n)) c->search[0] = rooted(w, n), c->nsearch = 1;
        } else if (is_word(k, kn, "search")) {
            c->nsearch = 0;
            while (c->nsearch < MAX_SEARCH && word(t->p, &at, e, &w, &n))
                if (!is_word(w, n, ".")) c->search[c->nsearch++] = rooted(w, n);
        } else if (is_word(k, kn, "options")) {
            while (word(t->p, &at, e, &w, &n)) {
                if (option(w, n, "ndots:", 0, &c->ndots)) c->ndots = c->ndots > 15 ? 15 : c->ndots;
                else if (option(w, n, "timeout:", 1, &c->timeout) || option(w, n, "attempts:", 1, &c->attempts)) continue;
                else if (is_word(w, n, "rotate")) c->rotate = true;
                else if (is_word(w, n, "single-request") || is_word(w, n, "single-request-reopen")) c->single = true;
                else if (is_word(w, n, "use-vc") || is_word(w, n, "usevc") || is_word(w, n, "tcp")) c->tcp = true;
                else if (is_word(w, n, "trust-ad")) c->ad = true;
            }
        }
    }
    if (c->nservers == 0) { // Go's defaultNS: 127.0.0.1 and ::1
        memset(c->servers, 0, sizeof c->servers);
        c->servers[0].a.ip[0] = 127, c->servers[0].a.ip[3] = 1, c->servers[0].port = 53;
        c->servers[1].a.v6 = 1, c->servers[1].a.ip[15] = 1, c->servers[1].port = 53;
        c->nservers = 2;
    }
    return c;
}

// --- one question to one server ---

enum { T_A = 1, T_AAAA = 28, T_OPT = 41 };
enum { QUERY_MAX = 2 + 12 + 256 + 4 + 11, UDP_MAX = 1232 };
// Q_LATER: not asked yet; Q_NEXT: to be asked (again); Q_ANSWER: an answer that has to be read
enum { Q_LATER, Q_NEXT, Q_UDP, Q_CONNECT, Q_WRITE, Q_READ, Q_ANSWER, Q_FAILED };

typedef struct Question {
    i64 type, state;
    i64 tries;
    i64 fd, until;
    Server *server;
    i64 qlen; // of the message in query
    i64 done; // TCP: bytes written or read
    u8 *msg;  // the answer
    i64 len, cap;
    Str *err;            // why it did not help
    u8 query[QUERY_MAX]; // two bytes of length for TCP, then the message
} Question;

static void random_bytes(u8 *p, i64 n) {
    for (;;) {
        i64 r = LINUX ? sys_call(278, 0, (i64)p, n, 0, 0, 0, 0) : sys_call(0, 500, (i64)p, n, 0, 0, 0, 0);
        if (LINUX ? r == n : r == 0) return;
        if (r < 0 && r != -4) failc("the system gives no random numbers");
    }
}

static i64 be16(const u8 *p) { return p[0] << 8 | p[1]; }

// The query for a name with a dot at the end, which is_domain has checked.
static void make_query(Question *q, Str *name, bool ad) {
    u8 *b = q->query + 2;
    memset(q->query, 0, QUERY_MAX);
    random_bytes(b, 2);
    b[2] = 1;             // recursion desired
    b[3] = ad ? 0x20 : 0; // authentic data
    b[5] = 1, b[11] = 1;  // one question, one additional record
    i64 n = 12, s = 0;
    for (i64 i = 0; i < name->len; i++) {
        if (name->p[i] != '.') continue;
        if (i > s) {
            b[n++] = (u8)(i - s);
            memcpy(b + n, name->p + s, i - s);
            n += i - s;
        }
        s = i + 1;
    }
    b[n++] = 0;
    b[n++] = 0, b[n++] = (u8)q->type, b[n++] = 0, b[n++] = 1;
    b[n++] = 0, b[n++] = 0, b[n++] = T_OPT, b[n++] = UDP_MAX >> 8, b[n++] = UDP_MAX & 255; // EDNS0: answers up to 1,232 bytes by UDP
    n += 6;
    q->qlen = n;
    q->query[0] = (u8)(n >> 8), q->query[1] = (u8)n;
}

// The place after the name at off, or -1. A pointer ends it and is not followed, so nothing loops.
static i64 skip_name(const u8 *m, i64 len, i64 off) {
    while (off < len) {
        u8 c = m[off];
        if (c == 0) return off + 1;
        if ((c & 0xC0) == 0xC0) return off + 2 <= len ? off + 2 : -1;
        if (c & 0xC0) return -1;
        off += 1 + c;
    }
    return -1;
}

// Is the name at 12 in the answer the one at 12 in the query? At most ten pointers are followed.
static bool same_question(const u8 *m, i64 len, const u8 *q) {
    i64 off = 12, k = 12;
    for (int jumps = 0; off < len;) {
        u8 c = m[off];
        if ((c & 0xC0) == 0xC0) {
            if (off + 2 > len || ++jumps > 10) return false;
            off = (c & 0x3F) << 8 | m[off + 1];
            continue;
        }
        if (c != q[k]) return false; // the labels of q are at most 63 long, so c is no reserved kind
        if (c == 0) return true;
        if (off + 1 + c > len) return false;
        for (i64 i = 1; i <= c; i++)
            if (low(m[off + i]) != low(q[k + i])) return false;
        off += 1 + c, k += 1 + c;
    }
    return false;
}

// checkResponse: an answer, with our id, to our question. Others are thrown away: they may be forged.
static bool is_answer(Question *q) {
    const u8 *m = q->msg, *b = q->query + 2;
    if (q->len < 12 || m[0] != b[0] || m[1] != b[1] || !(m[2] & 0x80) || be16(m + 4) == 0) return false;
    i64 e = skip_name(m, q->len, 12);
    return e > 0 && e + 4 <= q->len && be16(m + e) == q->type && be16(m + e + 2) == 1 && same_question(m, q->len, b);
}

// Can the name at off be read to its end? At most ten pointers are followed, so it ends.
static bool name_ok(const u8 *m, i64 len, i64 off) {
    for (i64 jumps = 0, total = 0; off < len;) {
        u8 c = m[off++];
        if (c == 0) return total <= 255;
        if ((c & 0xC0) == 0xC0) {
            if (off >= len || ++jumps > 10) return false;
            off = (c & 0x3F) << 8 | m[off];
            continue;
        }
        if ((c & 0xC0) || off + c > len) return false;
        for (i64 i = 0; i < c; i++)
            if (m[off + i] == '.') return false;
        off += c, total += c + 1;
    }
    return false;
}

typedef struct Record {
    i64 type, ttl, data, next;
} Record;

// The record at off, without its data: next may lie behind the end. check: its name counts too.
static bool record(const u8 *m, i64 len, i64 off, Record *r, bool check) {
    i64 e = skip_name(m, len, off);
    if (e < 0 || e + 10 > len || (check && !name_ok(m, len, off))) return false;
    r->type = be16(m + e), r->ttl = be16(m + e + 4) << 16 | be16(m + e + 6);
    r->data = e + 10, r->next = r->data + be16(m + e + 8);
    return true;
}

enum { A_FOUND, A_NONE, A_LAME, A_MISBEHAVES, A_BROKEN, A_INVALID };

// What an answer says: A_FOUND when its addresses have been put into out, or why not. The checks come in
// the order of exchange, checkHeader, skipToAnswer and goLookupIPCNAMEOrder in Go.
static int read_answer(Question *q, NetAddr *out, i64 *n) {
    const u8 *m = q->msg;
    i64 len = q->len, start = skip_name(m, len, 12) + 4, code = m[3] & 15;
    i64 an = be16(m + 6), ns = be16(m + 8), ar = be16(m + 10);
    if (be16(m + 4) != 1) return A_INVALID;
    Record r;
    bool extra = false;
    i64 off = start, i = 0;
    for (; i < an + ns + ar; i++, off = r.next) {
        if (!record(m, len, off, &r, i >= an + ns)) break;
        extra = extra || i >= an + ns;
        if (i >= an + ns && r.type == T_OPT) { // version 0 has the upper bits of the code
            if (!(r.ttl >> 16 & 255)) code |= (r.ttl >> 24 & 255) << 4;
            break;
        }
        if (r.next > len) break;
    }
    if (code == 3) return A_NONE;
    if (an > 0 && !record(m, len, start, &r, true)) return A_BROKEN;
    if (code == 0 && !(m[2] & 4) && !(m[3] & 0x80) && an == 0 && !extra) return A_LAME;
    if (code != 0) return A_MISBEHAVES;
    for (i = 0, off = start;; i++, off = r.next) { // past the CNAMEs to the first record of the type
        if (i == an) return A_NONE;
        if (!record(m, len, off, &r, true)) return A_BROKEN;
        if (r.type == q->type) break;
        if (r.next > len) return A_BROKEN;
    }
    i64 before = *n;
    bool broken = false;
    for (; i < an; i++, off = r.next) {
        broken = !record(m, len, off, &r, true);
        if (broken) break;
        i64 size = r.type == T_A ? 4 : r.type == T_AAAA ? 16 : 0;
        broken = r.next > len || (size && r.next - r.data != size);
        if (broken) break;
        if (!size || *n == DNS_MAX) continue;
        NetAddr *a = &out[(*n)++];
        memset(a, 0, sizeof *a);
        memcpy(a->ip, m + r.data, size);
        a->v6 = size == 16;
    }
    return *n > before || !broken ? A_FOUND : A_BROKEN;
}

static void q_close(Question *q) {
    if (q->fd >= 0) net_close(q->fd);
    q->fd = -1;
}

static void q_next(Question *q, Str *why) { // this try did not help
    q_close(q);
    q->err = why, q->state = Q_NEXT;
}

// op is "dial", "read" or "write", call the system call
static void q_os_error(Question *q, const char *op, const char *call, i64 r) {
    const char *net = q->state == Q_UDP ? "udp" : "tcp";
    Str *to = net_show(&q->server->a, q->server->port), *e = rt_errno_text(-r);
    q_next(q, op[0] == 'd' ? rt_sprintf("dial %c %s: %c: %s", net, to, call, e) : rt_sprintf("%c %c %s->%s: %c: %s", op, net, net_local(q->fd), to, call, e));
}

static void q_start(Question *q, bool tcp, i64 timeout) {
    q->state = tcp ? Q_CONNECT : Q_UDP;
    q->until = rt_now() + timeout * 1000 * MS;
    q->done = q->len = 0;
    q->fd = net_socket(q->server->a.v6, !tcp);
    if (q->fd < 0) {
        q_os_error(q, "dial", "socket", q->fd);
        return;
    }
    i64 r = net_connect(q->fd, &q->server->a, q->server->port); // UDP: only what this server sends comes in, at a random port
    if (r < 0 && !(tcp && net_pending(r))) {
        q_os_error(q, "dial", "connect", r);
        return;
    }
    if (tcp) return;
    r = net_send(q->fd, q->query + 2, q->qlen);
    if (r < 0) q_os_error(q, "write", "write", r);
}

static void q_room(Question *q, i64 cap) { // keeps what is there
    if (q->cap >= cap) return;
    u8 *b = rt_alloc(cap, ATOMIC);
    if (q->cap) memcpy(b, q->msg, q->cap);
    q->msg = b, q->cap = cap;
}

// Goes on with a question whose socket is ready; Q_ANSWER when the answer is there.
static void q_step(Question *q, i64 timeout) {
    i64 r;
    if (q->state == Q_UDP) {
        q_room(q, UDP_MAX);
        for (int k = 0; k < 64; k++) { // not for ever: a flood of wrong answers must not keep the others waiting
            r = sys_read(q->fd, q->msg, UDP_MAX);
            if (r == -4) continue;
            if (net_would_block(r)) return;
            if (r < 0) {
                q_os_error(q, "read", "read", r);
                return;
            }
            q->len = r;
            if (!is_answer(q)) continue;
            q_close(q);
            if (q->msg[2] & 2) q_start(q, true, timeout); // truncated: again by TCP
            else q->state = Q_ANSWER;
            return;
        }
        return;
    }
    if (q->state == Q_CONNECT) {
        r = net_connected(q->fd);
        if (r == 0) return;
        if (r < 0) {
            q_os_error(q, "dial", "connect", r);
            return;
        }
        q->state = Q_WRITE;
    }
    while (q->state == Q_WRITE) {
        r = net_send(q->fd, q->query + q->done, q->qlen + 2 - q->done);
        if (r == -4) continue;
        if (net_would_block(r)) return;
        if (r < 0) {
            q_os_error(q, "write", "write", r);
            return;
        }
        q->done += r;
        if (q->done == q->qlen + 2) q->state = Q_READ, q->done = 0;
    }
    q_room(q, 2);
    for (;;) { // two bytes of length, then the message
        i64 end = 2;
        if (q->done >= 2) end = 2 + be16(q->msg), q_room(q, end);
        if (q->done >= 2 && q->done == end) break;
        r = sys_read(q->fd, q->msg + q->done, end - q->done);
        if (r == -4) continue;
        if (net_would_block(r)) return;
        if (r < 0) {
            q_os_error(q, "read", "read", r);
            return;
        }
        if (r == 0) {
            q_next(q, q->done ? S("unexpected EOF") : S("EOF"));
            return;
        }
        q->done += r;
    }
    q->len = q->done - 2;
    if (q->len > 0) memmove(q->msg, q->msg + 2, q->len);
    if (q->len < 12 || be16(q->msg + 4) == 0) q_next(q, S("cannot unmarshal DNS message"));
    else if (!is_answer(q)) q_next(q, S("invalid DNS response"));
    else q_close(q), q->state = Q_ANSWER;
}

// --- one name, as it is asked: A and AAAA, up to three servers ---

typedef struct Lookup {
    Conf *c;
    Str *name; // as the program wrote it: for the errors
    i64 offset, until;
    NetAddr *out;
    i64 n;
    Str *err[2];      // of A and of AAAA
    bool notfound[2]; // err[t] is A_NONE ("no such host"), not a server or format error
    Question q[2][MAX_SERVERS];
} Lookup;

enum { NEXT_SERVER = 300, OTHER_FAMILY = 1000 }; // milliseconds

static Str *q_error(Lookup *l, Question *q, Str *why) { return rt_sprintf("lookup %s on %s: %s", l->name, net_show(&q->server->a, q->server->port), why); }

// Asks for the types from `from` to `to` (0 is A, 1 is AAAA) at the same time. Each server has `attempts`
// tries of `timeout` seconds; the next one joins in after NEXT_SERVER or when the one before has failed
// once. The first answer that says something counts. 0, NET_TIMEOUT or NET_STOP.
static i64 ask(Lookup *l, Str *fqdn, int from, int to) {
    Conf *c = l->c;
    i64 res = 0, t0 = rt_now(), until = l->until;
    bool done[2] = {from > 0, to < 1};
    for (int t = from; t <= to; t++) {
        l->err[t] = 0, l->notfound[t] = false;
        for (i64 s = 0; s < c->nservers; s++) {
            Question *q = &l->q[t][s];
            q->type = t ? T_AAAA : T_A, q->state = Q_LATER, q->tries = 0, q->fd = -1, q->err = 0;
            q->server = &c->servers[(l->offset + s) % c->nservers];
        }
    }
    for (;;) {
        FdWait w[2 * MAX_SERVERS];
        Question *of[2 * MAX_SERVERS];
        i64 k = 0, first = until, now = rt_now();
        for (int t = 0; t < 2; t++) {
            if (done[t]) continue;
            i64 failed = 0;
            for (i64 s = 0; s < c->nservers; s++) {
                Question *q = &l->q[t][s];
                if (q->state == Q_LATER) {
                    i64 start = t0 + s * NEXT_SERVER * MS;
                    if (now < start && !(s > 0 && q[-1].err)) {
                        if (start < first) first = start;
                        continue;
                    }
                    q->state = Q_NEXT;
                }
                while (q->state == Q_NEXT) {
                    if (q->err) l->err[t] = q_error(l, q, q->err), l->notfound[t] = false;
                    if (q->tries++ == c->attempts) {
                        q->state = Q_FAILED;
                        break;
                    }
                    make_query(q, fqdn, c->ad);
                    q_start(q, c->tcp, c->timeout);
                }
                if (q->state == Q_FAILED) {
                    failed++;
                    continue;
                }
                w[k].fd = q->fd, w[k].want = q->state == Q_CONNECT || q->state == Q_WRITE ? WAIT_WRITE : WAIT_READ;
                of[k++] = q;
                if (q->until < first) first = q->until;
            }
            done[t] = failed == c->nservers;
        }
        if (done[0] && done[1]) break;
        res = net_wait(w, k, first);
        if (res == NET_STOP) break;
        res = 0;
        now = rt_now();
        for (i64 i = 0; i < k; i++) {
            Question *q = of[i];
            int t = q->type == T_AAAA;
            if (done[t]) continue;
            if (w[i].ready) q_step(q, c->timeout);
            if (q->state == Q_ANSWER) {
                int a = read_answer(q, l->out, &l->n);
                if (a == A_FOUND || a == A_NONE) { // none: another server would say the same
                    done[t] = true;
                    l->err[t] = a == A_NONE ? q_error(l, q, S("no such host")) : 0;
                    l->notfound[t] = a == A_NONE;
                    for (i64 s = 0; s < c->nservers; s++) q_close(&l->q[t][s]);
                    if (a == A_FOUND && now + OTHER_FAMILY * MS < until) until = now + OTHER_FAMILY * MS;
                    continue;
                }
                q_next(q, a == A_LAME ? S("lame referral") : a == A_MISBEHAVES ? S("server misbehaving") : a == A_INVALID ? S("invalid DNS response") : S("cannot unmarshal DNS message"));
            } else if (q->state != Q_NEXT && now >= q->until) {
                q_next(q, S("i/o timeout"));
            }
        }
        if (now >= until && !(done[0] && done[1])) {
            res = NET_TIMEOUT;
            break;
        }
    }
    for (int t = from; t <= to; t++)
        for (i64 s = 0; s < c->nservers; s++) q_close(&l->q[t][s]);
    return res;
}

// isDomainName: letters, digits, - and _ in labels of 1 to 63; not only digits.
static bool is_domain(Str *s) {
    i64 l = s->len, part = 0;
    if (l == 1 && s->p[0] == '.') return true;
    if (l == 0 || l > 254 || (l == 254 && s->p[l - 1] != '.')) return false;
    u8 last = '.';
    bool letters = false;
    for (i64 i = 0; i < l; i++) {
        u8 c = s->p[i];
        if (c == '.') {
            if (last == '.' || last == '-' || part > 63) return false;
            part = 0;
        } else {
            if (c == '-' && last == '.') return false;
            if (!(low(c) >= 'a' && low(c) <= 'z') && !(c >= '0' && c <= '9') && c != '_' && c != '-') return false;
            letters = letters || c < '0' || c > '9';
            part++;
        }
        last = c;
    }
    return last != '-' && part <= 63 && letters;
}

static bool is_onion(Str *s) { // RFC 7686: never asked by DNS
    static const char o[] = ".onion";
    i64 n = s->len;
    if (n && s->p[n - 1] == '.') n--;
    if (n < 6) return false;
    for (i64 i = 0; i < 6; i++)
        if (low(s->p[n - 6 + i]) != (u8)o[i]) return false;
    return true;
}

// --- the order of addresses (RFC 6724, as in Go's package net) ---

typedef struct Ranked {
    NetAddr a, src;
    i64 has, scope, prec, label, sscope, slabel;
} Ranked;

static void classify(NetAddr *a, i64 *scope, i64 *prec, i64 *label) {
    const u8 *b = a->ip;
    *scope = 14;
    if (!a->v6) {
        if (b[0] == 127 || (b[0] == 169 && b[1] == 254)) *scope = 2;
        *prec = 35, *label = 4;
        return;
    }
    i64 zeros = 0;
    while (zeros < 16 && b[zeros] == 0) zeros++;
    bool loop = zeros == 15 && b[15] == 1;
    if (loop || (b[0] == 0xfe && (b[1] & 0xc0) == 0x80)) *scope = 2;
    else if (b[0] == 0xff) *scope = b[1] & 15;
    else if (b[0] == 0xfe && (b[1] & 0xc0) == 0xc0) *scope = 5;
    if (loop) *prec = 50, *label = 0;
    else if (zeros >= 12) *prec = 1, *label = 3;
    else if (b[0] == 0x20 && b[1] == 1 && b[2] == 0 && b[3] == 0) *prec = 5, *label = 5;
    else if (b[0] == 0x20 && b[1] == 2) *prec = 30, *label = 2;
    else if (b[0] == 0x3f && b[1] == 0xfe) *prec = 1, *label = 12;
    else if (b[0] == 0xfe && (b[1] & 0xc0) == 0xc0) *prec = 1, *label = 11;
    else if ((b[0] & 0xfe) == 0xfc) *prec = 3, *label = 13;
    else *prec = 40, *label = 1;
}

static i64 common_bits(NetAddr *a, NetAddr *b) { // of the first 64
    if (a->v6 != b->v6) return 0;
    i64 n = 0;
    while (n < 64 && !((a->ip[n / 8] ^ b->ip[n / 8]) >> (7 - n % 8) & 1)) n++;
    return n;
}

static i64 compare(Ranked *a, Ranked *b) { // negative: a first
    if (!a->has || !b->has) return b->has - a->has;
    i64 x = a->scope == a->sscope, y = b->scope == b->sscope;
    if (x != y) return y - x;
    x = a->label == a->slabel, y = b->label == b->slabel;
    if (x != y) return y - x;
    if (a->prec != b->prec) return b->prec - a->prec;
    if (a->scope != b->scope) return a->scope - b->scope;
    if (a->a.v6 && b->a.v6) return common_bits(&b->src, &b->a) - common_bits(&a->src, &a->a);
    return 0;
}

static void sort_addrs(NetAddr *as, i64 n) {
    if (n < 2) return;
    Ranked *r = rt_alloc(n * (i64)sizeof(Ranked), ATOMIC), x;
    for (i64 i = 0; i < n; i++) {
        memset(&x, 0, sizeof x);
        x.a = as[i];
        i64 port, prec, fd = net_socket(as[i].v6, true); // connect() of UDP sends nothing: it only chooses the address of this side
        if (fd >= 0) {
            x.has = net_connect(fd, &as[i], 53) == 0 && sock_name(fd, false, &x.src, &port) == 0;
            net_close(fd);
        }
        classify(&x.a, &x.scope, &x.prec, &x.label);
        if (x.has) classify(&x.src, &x.sscope, &prec, &x.slabel);
        i64 k = i;
        for (; k > 0 && compare(&x, &r[k - 1]) < 0; k--) r[k] = r[k - 1];
        r[k] = x;
    }
    for (i64 i = 0; i < n; i++) as[i] = r[i].a;
}

// --- a name ---

static u64 rotation;

i64 dns_lookup(Str *name, i64 until, NetAddr *out, Str **why) {
    i64 n = from_hosts(name, out);
    if (n == 0 && same_name(name->p, name->len, (const u8 *)"localhost", 9)) { // RFC 6761, when the file does not have it
        memset(out, 0, 2 * sizeof *out);
        out[0].v6 = 1, out[0].ip[15] = 1;
        out[1].ip[0] = 127, out[1].ip[3] = 1;
        n = 2;
    }
    if (n > 0) {
        sort_addrs(out, n);
        return n;
    }
    *why = rt_sprintf("lookup %s: no such host", name);
    if (!is_domain(name)) return 0;
    Lookup *l = rt_alloc(sizeof(Lookup), SCAN);
    Conf *c = l->c = read_conf();
    l->name = name, l->until = until, l->out = out, l->offset = c->rotate ? (i64)(rotation++ % (u64)c->nservers) : 0;
    // nameList: a name with ndots dots or more is tried as it is first, otherwise after the search list
    bool has_dot = name->p[name->len - 1] == '.';
    i64 dots = 0, nn = 0;
    for (i64 i = 0; i < name->len; i++) dots += name->p[i] == '.';
    Str *full = has_dot ? name : rt_sprintf("%s.", name), **names = rt_alloc((MAX_SEARCH + 1) * 8, SCAN);
    bool first = has_dot || dots >= c->ndots, asis = !is_onion(full);
    if (first && asis) names[nn++] = full;
    for (i64 i = 0; i < c->nsearch && !has_dot; i++) {
        Str *s = rt_sprintf("%s%s", full, c->search[i]);
        if (!is_onion(s) && is_domain(s)) names[nn++] = s;
    }
    if (!first && asis) names[nn++] = full;
    if (nn == 0) *why = rt_sprintf("address %s: no suitable address found", name); // x.onion
    Str *err = 0;
    for (i64 i = 0; i < nn && l->n == 0; i++) {
        i64 r = ask(l, names[i], 0, c->single ? 0 : 1);
        if (r == 0 && c->single) r = ask(l, names[i], 1, 1);
        if (r == NET_STOP || (r < 0 && l->n == 0)) return r;
        Str *e = 0;
        if (l->err[0] && !l->notfound[0] && l->notfound[1]) e = l->err[0];
        else if (l->err[1]) e = l->err[1];
        else if (l->err[0]) e = l->err[0];
        if (e && (!err || names[i] == full)) err = e; // the error of the name itself counts most
    }
    if (l->n == 0) {
        if (err) *why = err;
        return 0;
    }
    sort_addrs(out, l->n);
    return l->n;
}
