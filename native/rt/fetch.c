// fetch, the HTTP client (fetch.h): HTTP/1.1 as the client of Go's net/http speaks it, because the Go
// build uses that one: the same requests byte for byte, the same answers taken and refused, the same
// texts. The steps of a call: address_parse, build_request, a connection (pool_take or net_dial), then
// read_head and read_body, which also write the request (fill). Waiting: net_wait (dns.c), nothing else.
//
// Where it leaves Go on purpose:
//   - a password in the address (http://u:p@h) is replaced by xxxxx in error messages (Go shows it);
//   - a 3xx answer whose Location cannot be read is an answer like any other (Go: an error, although fetch
//     follows no redirect);
//   - a space in the query is sent as %20 (Go sends it as it is, which breaks the first line of the request);
//   - "no answer within N seconds" only when N seconds have gone by; a connection or a DNS server that gives up
//     earlier is named (Go says N seconds for every time limit, its own 30 s for a connection included);
//   - the headers of the answer are in the order in which they came (Go: in a new random order each time);
//   - the answer counts when the server sent one and closed before it had taken the whole body of the request;
//   - which connections are kept, and for which requests they are used again (see pool).
// Not here, but in Go: names with other letters than a-z (refused), fe80::1%en0 with the name of an interface
// (refused), and HTTP_PROXY (ignored: the connection is made directly).
#include "desc.h"
#include "fetch.h"
#include "map.h"
#include "record.h"
#include "tls.h"
#include "rt.h"
#include "sys.h"
#include "uni.h"

void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 *map_find(void *m, u64 k);
i64 map_next(void *m, i64 i, i64 n); // n: the number of keys, the first word of a map
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);
void *map_copy(void *m);
i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
Str *rt_errno_text(i64 e);
extern bool rt_arena_on;

#define LIMIT ((i64)10 << 20)      // of the body
#define HEAD_LIMIT ((i64)10 << 20) // of all header lines, those of 1xx answers included (net/http)
#define MAX_HEADERS 65536          // distinct header names in one answer
#define SECOND ((i64)1000000000)

i64 (*rt_fetch_changed)(void);
bool (*rt_fetch_stored)(void);
extern i64 (*rt_tables_wait)(void); // table.h: also in a test or a playback, where nothing waits, a method sees what it would see in a service
extern void (*rt_tables_go_on)(i64 held);

static const Desc str_desc = {K_STR, 0};
static void *new_headers(void) { return map_new((Desc *)&str_desc, SCAN, SCAN); }

// --- text ---

static u8 low(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }
static bool alnum(u8 c) { return (c >= '0' && c <= '9') || (low(c) >= 'a' && low(c) <= 'z'); }

static i64 hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    c = low(c);
    return c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
}

static bool in_set(u8 c, const char *set) {
    for (; *set; set++)
        if ((u8)*set == c) return true;
    return false;
}

static bool is_mem(const u8 *p, i64 n, const char *t) {
    i64 k = 0;
    while (t[k]) k++;
    return n == k && memcmp(p, t, k) == 0;
}

static bool is(Str *s, const char *t) { return is_mem(s->p, s->len, t); }

static bool is_fold(const u8 *p, i64 len, const char *t) {
    i64 n = 0;
    for (; t[n]; n++)
        if (n >= len || low(p[n]) != low((u8)t[n])) return false;
    return n == len;
}

static Str *part(const u8 *p, i64 from, i64 to) { return to > from ? str_new(p + from, to - from) : S(""); }

static bool tchar(u8 c) { return alnum(c) || in_set(c, "!#$%&'*+-.^_`|~"); }

static bool is_token(Str *s) {
    for (i64 i = 0; i < s->len; i++)
        if (!tchar(s->p[i])) return false;
    return s->len > 0;
}

// strconv.Quote: what %q gives in Go's messages
static void buf_quote(Buf *b, const u8 *p, i64 n) {
    static const char hx[] = "0123456789abcdef";
    buf_c(b, "\"");
    for (i64 i = 0; i < n;) {
        i32 r;
        i64 w = uni_decode(p + i, n - i, &r);
        u8 e[12] = {'\\', 0};
        i64 k = 2;
        if (r == 0xFFFD && w == 1) e[1] = 'x', e[2] = (u8)hx[p[i] >> 4], e[3] = (u8)hx[p[i] & 15], k = 4;
        else if (r == '"' || r == '\\') e[1] = (u8)r;
        else if (rune_isprint(r)) k = 0;
        else if (r >= 7 && r <= 13) e[1] = (u8) "abtnvfr"[r - 7];
        else if (r < 0x20 || r == 0x7f) e[1] = 'x', e[2] = (u8)hx[r >> 4], e[3] = (u8)hx[r & 15], k = 4;
        else {
            i64 d = r < 0x10000 ? 4 : 8;
            e[1] = d == 4 ? 'u' : 'U', k = 2 + d;
            for (i64 j = 0; j < d; j++) e[2 + j] = (u8)hx[r >> (4 * (d - 1 - j)) & 15];
        }
        if (k) buf_add(b, e, k);
        else buf_add(b, p + i, w);
        i += w;
    }
    buf_c(b, "\"");
}

static Str *quoted(const char *what, const u8 *p, i64 n) { // what "..."
    Buf b = {0};
    buf_c(&b, what);
    buf_c(&b, " ");
    buf_quote(&b, p, n);
    return buf_done(&b);
}

static void canonical_in_place(u8 *p, i64 n) {
    for (i64 i = 0; i < n; i++)
        if (!tchar(p[i])) return;
    bool up = true;
    for (i64 i = 0; i < n; i++) {
        if (up && p[i] >= 'a' && p[i] <= 'z') p[i] -= 32;
        else if (!up) p[i] = low(p[i]);
        up = p[i] == '-';
    }
}

// textproto.CanonicalMIMEHeaderKey: content-type is Content-Type; a name with other characters stays
static Str *canonical(const u8 *p, i64 n) {
    u8 *b;
    Str *r = str_buf(n, &b);
    if (n > 0) memcpy(b, p, n);
    canonical_in_place(b, n);
    return r;
}

static bool space(u8 c) { return c == ' ' || c == '\t'; }

// textproto.TrimString: spaces, tabs and line ends
static Str *trimmed(const u8 *p, i64 n) {
    while (n && (space(*p) || *p == '\r' || *p == '\n')) p++, n--;
    while (n && (space(p[n - 1]) || p[n - 1] == '\r' || p[n - 1] == '\n')) n--;
    return n ? str_new(p, n) : S("");
}

// httpguts.HeaderValuesContainsToken in "a, b" (the values of several lines have been joined like that)
static bool has_token(Str *v, const char *tok) {
    if (!v) return false;
    for (i64 i = 0; i <= v->len;) {
        i64 e = i;
        while (e < v->len && v->p[e] != ',') e++;
        i64 a = i, z = e;
        while (a < z && space(v->p[a])) a++;
        while (z > a && space(v->p[z - 1])) z--;
        if (is_fold(v->p + a, z - a, tok)) return true;
        i = e + 1;
    }
    return false;
}

static Str *base64(Str *s) {
    static const char a[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    u8 *b;
    Str *r = str_buf((s->len + 2) / 3 * 4, &b);
    for (i64 i = 0; i < s->len; i += 3) {
        i64 left = s->len - i;
        u32 v = (u32)s->p[i] << 16 | (left > 1 ? (u32)s->p[i + 1] << 8 : 0) | (left > 2 ? s->p[i + 2] : 0);
        *b++ = (u8)a[v >> 18], *b++ = (u8)a[v >> 12 & 63];
        *b++ = left > 1 ? (u8)a[v >> 6 & 63] : '=', *b++ = left > 2 ? (u8)a[v & 63] : '=';
    }
    return r;
}

// strconv.FormatFloat(f, 'g', -1, 64): the timeout in "no answer within 2.5 seconds"
static Str *float_g(f64 f) {
    if (f > 1.7976931348623157e308) return S("+Inf");
    Str *e = formatFloat(f, 'e', -1);
    i64 i = 0, x = 0;
    while (e->p[i] != 'e') i++;
    for (i64 k = i + 2; k < e->len; k++) x = x * 10 + (e->p[k] - '0');
    if (e->p[i + 1] == '-') x = -x;
    if (x < -4) return e;
    return x >= 6 ? e : formatFloat(f, 'f', -1);
}

// --- the address (net/url) ---

typedef struct Address {
    Str *scheme;     // in lower case
    Str *user;       // "name:password", unescaped, or 0
    Str *full;       // host and port as written, unescaped
    Str *host;       // the same for the line "Host:": without a colon at the end
    Str *path;       // as it is sent: escaped, with ?query; "" if the address has no path
    Str *name;       // the host without brackets and port
    Str *port;       // the digits, or ""
} Address;

enum { IN_PATH, IN_HOST, IN_ZONE, IN_USER, IN_FRAGMENT };

static bool host_char(u8 c) { return alnum(c) || in_set(c, "!\"$&'()*+,-.:;<=>[]_~"); }

// url.unescape; 0 if it is refused there
static Str *unescape(const u8 *p, i64 n, int mode) {
    u8 *b;
    Str *r = str_buf(n, &b);
    i64 k = 0;
    for (i64 i = 0; i < n; i++) {
        u8 c = p[i];
        if (c == '%') {
            if (i + 2 >= n || hexval(p[i + 1]) < 0 || hexval(p[i + 2]) < 0) return 0;
            c = (u8)(hexval(p[i + 1]) << 4 | hexval(p[i + 2]));
            bool percent = p[i + 1] == '2' && p[i + 2] == '5';
            if (mode == IN_HOST && c < 0x80 && !percent) return 0; // only letters of other scripts may be escaped
            if (mode == IN_ZONE && !percent && c != ' ' && !host_char(c)) return 0;
            i += 2;
        } else if ((mode == IN_HOST || mode == IN_ZONE) && c < 0x80 && !host_char(c)) {
            return 0;
        }
        b[k++] = c;
    }
    r->len = k;
    return r;
}

// EscapedPath: what is sent for a path. A path that is escaped in any correct way stays as it is.
static Str *escaped_path(const u8 *p, i64 n) {
    Str *plain = unescape(p, n, IN_PATH);
    if (!plain) return 0;
    bool valid = true;
    for (i64 i = 0; i < n && valid; i++) valid = alnum(p[i]) || in_set(p[i], "$&+,/:;=@-._~!'()*[]%");
    if (valid) return str_new(p, n);
    static const char hx[] = "0123456789ABCDEF";
    u8 *b;
    Str *r = str_buf(3 * plain->len, &b);
    i64 k = 0;
    for (i64 i = 0; i < plain->len; i++) {
        u8 c = plain->p[i];
        if (alnum(c) || in_set(c, "$&+,/:;=@-._~")) b[k++] = c;
        else b[k++] = '%', b[k++] = (u8)hx[c >> 4], b[k++] = (u8)hx[c & 15];
    }
    r->len = k;
    return r;
}

static bool port_ok(const u8 *p, i64 n) { // "" or : and digits
    if (n == 0) return true;
    if (p[0] != ':') return false;
    for (i64 i = 1; i < n; i++)
        if (p[i] < '0' || p[i] > '9') return false;
    return true;
}

static i64 last_of(const u8 *p, i64 n, u8 c) {
    while (n > 0 && p[n - 1] != c) n--;
    return n - 1;
}

// parseHost: the host with its port, or 0
static Str *parse_host(const u8 *p, i64 n) {
    i64 open = last_of(p, n, '[');
    if (open > 0) return 0;
    if (open == 0) {
        i64 close = last_of(p, n, ']'), zone = 1;
        if (close < 0 || !port_ok(p + close + 1, n - close - 1)) return 0;
        while (zone < close && !(zone + 2 < close && p[zone] == '%' && p[zone + 1] == '2' && p[zone + 2] == '5')) zone++;
        Str *a = unescape(p + 1, zone - 1, IN_HOST), *z = unescape(p + zone, close - zone, IN_ZONE);
        if (!a || !z) return 0;
        Str *ip = rt_sprintf("%s%s", a, z);
        NetAddr addr;
        bool colon = false; // an IPv4 address does not belong into brackets, ::ffff:1.2.3.4 does
        for (i64 i = 0; i < ip->len; i++) colon = colon || ip->p[i] == ':';
        if (!colon || net_parse_ip(ip->p, ip->len, &addr) == 0) return 0;
        return rt_sprintf("[%s]%s", ip, part(p, close + 1, n));
    }
    i64 c = last_of(p, n, ':'); // more than one is let through (and fails as a name): urlstrictcolons=0 in Go builds
    if (c >= 0 && !port_ok(p + c, n - c)) return 0;
    return unescape(p, n, IN_HOST);
}

// url.Parse for an address with scheme and host; 0 if it is refused or has none.
static Address *address_parse(Str *s) {
    const u8 *p = s->p;
    i64 n = 0, i = 0;
    while (n < s->len && p[n] != '#') n++;
    if (n < s->len && !unescape(p + n + 1, s->len - n - 1, IN_FRAGMENT)) return 0;
    for (i64 k = 0; k < n; k++)
        if (p[k] < ' ' || p[k] == 0x7f) return 0;
    while (i < n && (alnum(p[i]) || in_set(p[i], "+-."))) i++;
    if (i == 0 || i == n || p[i] != ':' || !(low(p[0]) >= 'a' && low(p[0]) <= 'z')) return 0;
    Address *a = rt_alloc(sizeof(Address), SCAN);
    u8 *b;
    a->scheme = str_buf(i, &b);
    for (i64 k = 0; k < i; k++) b[k] = low(p[k]);
    if (i + 2 >= n || p[i + 1] != '/' || p[i + 2] != '/') return 0;
    i64 q = i + 3, from = i + 3;
    while (q < n && p[q] != '?') q++;
    i64 slash = from;
    while (slash < q && p[slash] != '/') slash++;
    i64 at = last_of(p + from, slash - from, '@') + from; // from - 1 without one
    a->host = parse_host(p + at + 1, slash - at - 1);
    if (!a->host || a->host->len == 0) return 0;
    if (at >= from) {
        i64 colon = from;
        while (colon < at && p[colon] != ':') colon++;
        for (i64 k = from; k < at; k++)
            if (!alnum(p[k]) && !in_set(p[k], "-._:~!$&'()*+,;=%@")) return 0;
        Str *name = unescape(p + from, colon - from, IN_USER), *pw = colon < at ? unescape(p + colon + 1, at - colon - 1, IN_USER) : S("");
        if (!name || !pw) return 0;
        a->user = rt_sprintf("%s:%s", name, pw);
    }
    Str *path = escaped_path(p + slash, q - slash);
    if (!path) return 0;
    a->path = path;
    if (q < n) { // Go sends a space in the query as it is, which breaks the line of the request: %20
        Buf o = {0};
        if (path->len > 0) buf_str(&o, path);
        if (path->len == 0) buf_c(&o, "/");
        for (i64 k = q; k < n; k++) {
            if (p[k] == ' ') buf_c(&o, "%20");
            else buf_add(&o, p + k, 1);
        }
        a->path = buf_done(&o);
    }
    i64 c = last_of(a->host->p, a->host->len, ':'), h = a->host->len;
    a->port = S("");
    if (c >= 0 && port_ok(a->host->p + c, h - c)) a->port = part(a->host->p, c + 1, h), h = c;
    bool br = h >= 2 && a->host->p[0] == '[' && a->host->p[h - 1] == ']';
    a->name = part(a->host->p, br, h - br);
    a->full = a->host;
    if (a->host->p[a->host->len - 1] == ':') a->host = part(a->host->p, 0, a->host->len - 1); // "host:" is "host"
    return a;
}

// --- a connection and the bytes that have come ---

enum { R_EOF = -200010, R_TOO_LONG = -200011, R_TEXT = -200012 };

#define WRITE_CHUNK (16 << 10) // send large bodies in 16 KB steps so read() runs between chunks

typedef struct Http {
    Wire w;
    Str *local, *remote; // of the connection, for messages
    i64 until;           // the end of the timeout
    const u8 *out[2];    // head and body of the request
    i64 outn[2], sent;   // sent: of out[seg]
    i64 seg;             // 0, 1, or 2 when all has been written
    i64 hold;            // Expect: 100-continue: deadline while seg == 1 waits; 0: no
    i64 werr;            // writing failed with this; the answer may have come before that
    i64 rerr;            // reading ended with this (R_EOF or < 0); never read or wait again
    u8 *in;
    i64 a, b, cap;       // in[a..b) has not been used yet
    i64 limit;           // bytes that may still be read
    bool any;            // something has come
    bool expects;        // Expect: 100-continue with a non-empty body
    bool stop_write;     // a final answer arrived that wants no more request bytes
    bool reused;         // the connection has served a request before
    bool keep;           // and can serve another one
    Str *why;            // the message of R_TEXT
} Http;

static i64 text_error(Http *h, Str *why) {
    h->why = why;
    return R_TEXT;
}

static void seg_advance(Http *h) {
    h->seg++, h->sent = 0;
    if (h->seg == 1) {
        if (h->outn[1] == 0) h->seg = 2;
        else if (h->expects) h->hold = rt_now() + SECOND;
    }
}

// Writes at most one bounded step of the request. Returns true when it made progress (or hit werr)
// so fill() immediately checks read() before writing any more.
static bool write_step(Http *h, i64 *want) {
    if (h->werr || h->stop_write) return false;
    bool progress = false;
    while (h->seg < 2 && !(h->seg == 1 && h->hold)) {
        if (h->sent == h->outn[h->seg]) {
            seg_advance(h);
            continue;
        }
        i64 left = h->outn[h->seg] - h->sent;
        if (left > WRITE_CHUNK) left = WRITE_CHUNK;
        i64 r = h->w.write(&h->w, h->out[h->seg] + h->sent, left);
        if (r > 0) {
            h->sent += r;
            progress = true;
            if (h->sent == h->outn[h->seg]) {
                seg_advance(h);
                if (h->seg == 1 && !h->hold && h->outn[1] <= WRITE_CHUNK) continue; // small body: send right after head
            }
            return true;
        }
        if (r == WIRE_WANT_WRITE || r == WIRE_WANT_READ) {
            *want |= r == WIRE_WANT_WRITE ? WAIT_WRITE : WAIT_READ;
            return progress;
        }
        if (r != -4) {
            h->werr = r ? r : -32; // EPIPE
            return true;           // check read() once more in case an early answer arrived first
        }
    }
    return progress;
}

// What an error of the connection says. Reading: the one of net.OpError.
static Str *wire_error(Http *h, i64 r, const char *op) {
    if (r == R_TEXT || r == WIRE_FAILED) return r == R_TEXT ? h->why : h->w.why;
    if (r == R_EOF) return S("EOF");
    if (r == WIRE_CUT) return S("unexpected EOF");
    return rt_sprintf("%c tcp %s->%s: %c: %s", op, h->local, h->remote, op, rt_errno_text(-r));
}

// Reads more, and writes what is left of the request meanwhile. The number of new bytes, 0 at the end of
// the connection, or what went wrong.
static i64 fill(Http *h) {
    if (h->rerr) return h->rerr == R_EOF ? 0 : h->rerr;
    if (h->limit <= 0) return R_TOO_LONG;
    if (h->b == h->cap) {
        if (h->a > h->cap / 2) {
            if (h->b > h->a) memmove(h->in, h->in + h->a, h->b - h->a);
        } else {
            u8 *n = rt_alloc(h->cap * 2, ATOMIC);
            if (h->b > h->a) memcpy(n, h->in + h->a, h->b - h->a);
            h->in = n, h->cap *= 2;
        }
        h->b -= h->a, h->a = 0;
    }
    i64 room = h->cap - h->b;
    if (room > h->limit) room = h->limit;
    for (;;) {
        i64 want = 0, r;
        if (h->seg == 0 && h->sent == 0 && !h->werr && !h->reused && write_step(h, &want)) continue;
        do r = h->w.read(&h->w, h->in + h->b, room);
        while (r == -4);
        if (r > 0) {
            h->b += r, h->limit -= r, h->any = true;
            return r;
        }
        if (r != WIRE_WANT_READ && r != WIRE_WANT_WRITE) return h->rerr = r ? r : R_EOF, r;
        want |= r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE;
        if ((h->seg > 0 || h->sent > 0 || h->reused) && write_step(h, &want)) continue;
        bool held = !h->werr && !h->stop_write && h->seg == 1 && h->hold;
        FdWait w = {h->w.fd, want, 0};
        r = net_wait(&w, 1, held && h->hold < h->until ? h->hold : h->until);
        if (r == NET_STOP) return h->rerr = r;
        i64 now = rt_now();
        if (now >= h->until) return h->rerr = NET_TIMEOUT;
        if (held && now >= h->hold) h->hold = 0; // a second without 100 Continue: the body goes out
    }
}

// bufio.ReadLine: the next line without its end. 1, or R_EOF when nothing is left, or an error. What
// stands before the end of the connection counts as a line.
static i64 read_line(Http *h, i64 *from, i64 *len) {
    for (i64 at = 0;;) {
        while (h->a + at < h->b && h->in[h->a + at] != '\n') at++;
        bool full = h->a + at < h->b;
        if (!full) {
            i64 r = fill(h);
            if (r > 0) continue;
            if (at == 0 || r == NET_TIMEOUT || r == NET_STOP) return r ? r : R_EOF;
        }
        *from = h->a, *len = at;
        h->a += at + full;
        if (full && *len && h->in[*from + *len - 1] == '\r') --*len;
        return 1;
    }
}

// --- the head of an answer ---

typedef struct Field {
    Str *key;
    Str *first;   // the first value
    Buf all;      // all of them, with ", " between (used only when there are several)
    List *more;   // of Str *: all of them, only for Transfer-Encoding and Content-Length
    bool has_all; // all holds the joined values
    bool gone;    // not shown to the program
} Field;

typedef struct Head {
    i64 status, major, minor;
    Field *f;
    i64 n, cap;
    void *index;                // {key: its place in f}; 0 when empty or skipped 1xx
    i64 length;                 // of the body: -1 not known
    bool chunked, unsized, raw; // raw: after 101, everything that comes
    bool close;                 // the server closes the connection after this answer
    bool skip;                  // 1xx answer to be discarded: only TE, CL and Trailer matter
} Head;

static Str *field_all(Field *f) { return f->has_all ? buf_done(&f->all) : f->first; }

static Field *field(Head *d, const char *key) {
    if (d->skip) {
        for (i64 i = 0; i < d->n; i++)
            if (!d->f[i].gone && is(d->f[i].key, key)) return &d->f[i];
        return 0;
    }
    if (!d->index) return 0;
    i64 n = 0;
    while (key[n]) n++;
    Str probe = {n, (const u8 *)key};
    u64 *i = map_find(d->index, (u64)&probe);
    Field *f = i ? &d->f[*i] : 0;
    return f && !f->gone ? f : 0;
}

static void drop(Head *d, const char *key) {
    Field *f = field(d, key);
    if (f) f->gone = true;
}

static i64 add_field(Http *h, Head *d, const u8 *kp, i64 kn, const u8 *vp, i64 vn) {
    bool need_more = is_mem(kp, kn, "Transfer-Encoding") || is_mem(kp, kn, "Content-Length");
    Field *f = 0;
    if (d->skip) {
        if (!need_more && !is_mem(kp, kn, "Trailer")) return 1;
        for (i64 i = 0; i < d->n; i++)
            if (d->f[i].key->len == kn && memcmp(d->f[i].key->p, kp, kn) == 0) {
                f = &d->f[i];
                break;
            }
    } else if (d->index) {
        Str probe = {kn, kp};
        u64 *i = map_find(d->index, (u64)&probe);
        if (i) f = &d->f[*i];
    }
    if (f) {
        if (!f->has_all) {
            f->has_all = true;
            if (f->first->len > 0) buf_str(&f->all, f->first);
        }
        buf_c(&f->all, ", ");
        if (vn > 0) buf_add(&f->all, vp, vn);
        if (need_more) {
            if (!f->more) f->more = list_new(0, 8, SCAN), list_push(f->more, (u64)f->first);
            Str *sv = vn == f->first->len && (vn == 0 || memcmp(vp, f->first->p, vn) == 0) ? f->first : (vn ? str_new(vp, vn) : S(""));
            list_push(f->more, (u64)sv);
        }
        return 1;
    }
    if (!d->skip) {
        if (d->n >= MAX_HEADERS) return text_error(h, S("too many response headers"));
        if (!d->index) d->cap = 16, d->f = rt_alloc(d->cap * (i64)sizeof(Field), SCAN), d->index = new_headers();
        else if (d->n == d->cap) {
            Field *n = rt_alloc(2 * d->cap * (i64)sizeof(Field), SCAN);
            memcpy(n, d->f, d->n * sizeof(Field));
            d->f = n, d->cap *= 2;
        }
    }
    Str *key = str_new(kp, kn), *val = vn ? str_new(vp, vn) : S("");
    if (!d->skip) map_set(d->index, (u64)key, (u64)d->n);
    f = &d->f[d->n++];
    f->key = key, f->first = val;
    return 1;
}

static i64 bad_line(Http *h, const char *what, const u8 *p, i64 n) { return text_error(h, quoted(what, p, n)); }

// textproto.readMIMEHeader: the fields up to the empty line. d may be 0 (trailers: checked, not kept).
static i64 read_fields(Http *h, Head *d, Buf *line) {
    i64 from, len, r;
    if (h->a == h->b && (r = fill(h)) <= 0) return r ? r : R_EOF;
    if (space(h->in[h->a])) {
        if ((r = read_line(h, &from, &len)) < 0) return r;
        if (len > 80) return text_error(h, S("message too large"));
        return bad_line(h, "malformed MIME header initial line:", h->in + from, len);
    }
    for (;;) {
        if ((r = read_line(h, &from, &len)) < 0) return r;
        if (len == 0) return 1;
        bool colon = false;
        for (i64 i = 0; i < len; i++) colon = colon || h->in[from + i] == ':';
        if (!colon) return bad_line(h, "malformed MIME header: missing colon:", h->in + from, len);
        u8 *lp;
        i64 ln;
        if (h->a < h->b && !space(h->in[h->a])) {
            lp = h->in + from, ln = len;
            while (ln && space(lp[ln - 1])) ln--;
            while (ln && space(*lp)) lp++, ln--;
        } else {
            line->n = 0;
            const u8 *p = h->in + from;
            while (len && space(p[len - 1])) len--;
            while (len && space(*p)) p++, len--;
            if (len > 0) buf_add(line, p, len);
            for (;;) {
                i64 skipped = 0;
                for (;;) {
                    if (h->a == h->b) {
                        r = fill(h);
                        if (r == NET_STOP || r == NET_TIMEOUT) return r;
                        if (r <= 0) break;
                    }
                    if (!space(h->in[h->a])) break;
                    h->a++, skipped++;
                }
                if (!skipped) break;
                if ((r = read_line(h, &from, &len)) < 0) return r;
                p = h->in + from;
                while (len && space(p[len - 1])) len--;
                while (len && space(*p)) p++, len--;
                buf_c(line, " ");
                if (len > 0) buf_add(line, p, len);
            }
            lp = line->p, ln = line->n;
        }
        if (ln == 0) return 1;
        i64 k = 0;
        bool ok = true;
        while (k < ln && lp[k] != ':') {
            ok = ok && (tchar(lp[k]) || lp[k] == ' ');
            k++;
        }
        ok = ok && k > 0 && k < ln;
        if (ok) canonical_in_place(lp, k); // the messages of Go show the name like that
        for (i64 i = k + 1; i < ln && ok; i++) ok = lp[i] >= 0x80 || lp[i] == '\t' || (lp[i] >= ' ' && lp[i] != 0x7f);
        if (!ok) return bad_line(h, "malformed MIME header line:", lp, ln);
        if (!d) continue;
        i64 v = k + 1;
        while (v < ln && space(lp[v])) v++;
        if ((r = add_field(h, d, lp, k, lp + v, ln - v)) < 0) return r;
    }
}

static i64 parse_length(Http *h, Str *v, i64 *out) {
    v = trimmed(v->p, v->len);
    if (v->len == 0) return bad_line(h, "invalid empty Content-Length", v->p, 0);
    u64 x = 0;
    for (i64 i = 0; i < v->len; i++) {
        u8 c = v->p[i];
        if (c < '0' || c > '9' || x > (((u64)1 << 63) - 1 - (c - '0')) / 10) return bad_line(h, "bad Content-Length", v->p, v->len);
        x = x * 10 + (c - '0');
    }
    *out = (i64)x;
    return 1;
}

static Str *quoted_list(List *l) { // %q of a []string
    Buf b = {0};
    for (i64 i = 0; i < l->len; i++) {
        Str *v = ((Str **)l->data)[i];
        buf_c(&b, i ? " " : "[");
        buf_quote(&b, v->p, v->len);
    }
    buf_c(&b, "]");
    return buf_done(&b);
}

// readTransfer: how long the body is
static i64 measure(Http *h, Head *d, bool head_method) {
    Field *f = field(d, "Transfer-Encoding");
    if (f) {
        f->gone = true;
        if (d->major > 1 || (d->major == 1 && d->minor >= 1)) { // ignored in HTTP/1.0
            if (f->more) return text_error(h, rt_sprintf("too many transfer encodings: %s", quoted_list(f->more)));
            if (!is_fold(f->first->p, f->first->len, "chunked")) return bad_line(h, "unsupported transfer encoding:", f->first->p, f->first->len);
            d->chunked = true;
        }
    }
    i64 length = -1, r;
    if ((f = field(d, "Content-Length"))) {
        Str *first = trimmed(f->first->p, f->first->len);
        if (f->more) { // several, if they say the same
            for (i64 i = 1; i < f->more->len; i++) {
                Str *v = ((Str **)f->more->data)[i];
                if (!strEq(first, trimmed(v->p, v->len))) return text_error(h, rt_sprintf("http: message cannot contain multiple Content-Length headers; got %s", quoted_list(f->more)));
            }
            f->first = first, f->has_all = false;
        }
        if ((r = parse_length(h, first, &length)) < 0) return r;
    }
    bool none = head_method || d->status / 100 == 1 || d->status == 204 || d->status == 304;
    if (none) length = 0;
    else if (d->chunked) drop(d, "Content-Length"), length = -1;
    if (d->chunked && (f = field(d, "Trailer"))) {
        f->gone = true;
        Str *t = field_all(f);
        for (i64 s = 0; s <= t->len;) {
            i64 e = s;
            while (e < t->len && t->p[e] != ',') e++;
            Str *key = trimmed(t->p + s, e - s);
            key = canonical(key->p, key->len);
            if (is(key, "Transfer-Encoding") || is(key, "Trailer") || is(key, "Content-Length")) return bad_line(h, "bad trailer key", key->p, key->len);
            s = e + 1;
        }
    }
    if (none) d->chunked = false;
    d->length = length;
    d->unsized = !none && !d->chunked && length < 0;
    return 1;
}

// http.ReadResponse: one answer up to its body
static i64 read_head(Http *h, Head *d, bool head_method, Buf *scratch) {
    memset(d, 0, sizeof *d);
    i64 from, len, r = read_line(h, &from, &len);
    if (r < 0) return r;
    const u8 *p = h->in + from;
    i64 sp = 0;
    while (sp < len && p[sp] != ' ') sp++;
    if (sp == len) return bad_line(h, "malformed HTTP response", p, len);
    i64 s = sp;
    while (s < len && p[s] == ' ') s++;
    i64 e = s;
    while (e < len && p[e] != ' ') e++;
    bool ok = e - s == 3;
    for (i64 i = s; i < e && ok; i++) {
        if (i == s && (p[i] == '+' || (p[i] == '-' && p[s + 1] == '0' && p[s + 2] == '0'))) continue; // strconv.Atoi
        ok = p[i] >= '0' && p[i] <= '9';
        d->status = d->status * 10 + (p[i] - '0');
    }
    if (!ok) return bad_line(h, "malformed HTTP status code", p + s, e - s);
    if (sp != 8 || memcmp(p, "HTTP/", 5) || p[6] != '.' || p[5] < '0' || p[5] > '9' || p[7] < '0' || p[7] > '9') return bad_line(h, "malformed HTTP version", p, sp);
    d->major = p[5] - '0', d->minor = p[7] - '0';
    Field skip_f[3];
    if (d->status / 100 == 1 && d->status != 101) {
        memset(skip_f, 0, sizeof skip_f);
        d->skip = true, d->f = skip_f, d->cap = 3;
    }
    if ((r = read_fields(h, d, scratch)) < 0) goto out;
    if (!d->skip) {
        Field *f = field(d, "Pragma");
        if (f && is(f->first, "no-cache") && !field(d, "Cache-Control"))
            if ((r = add_field(h, d, (const u8 *)"Cache-Control", 13, (const u8 *)"no-cache", 8)) < 0) return r;
        f = field(d, "Connection"); // shouldClose: "Connection: close" is not shown
        Str *c = f ? field_all(f) : 0;
        bool old = d->major < 1 || (d->major == 1 && d->minor == 0);
        d->close = d->major < 1 || has_token(c, "close") || (old && !has_token(c, "keep-alive"));
        if (f && d->close && !old) f->gone = true;
    }
    r = measure(h, d, head_method);
out:
    if (d->skip) d->f = 0, d->n = d->cap = 0;
    return r;
}

// The final answer: those with 1xx before it are skipped, but 101 is one.
static i64 read_answer(Http *h, Head *d, bool head_method) {
    i64 r;
    Buf scratch = {0};
    h->limit = HEAD_LIMIT;
    if ((r = fill(h)) <= 0) return r ? r : R_EOF; // before the first byte: its error is given as it is
    do {
        if ((r = read_head(h, d, head_method, &scratch)) < 0) {
            if (r == NET_TIMEOUT || r == NET_STOP) return r;
            if (h->limit <= 0) return text_error(h, S("net/http: HTTP/1.x transport connection broken: net/http: server response headers exceeded 10485760 bytes; aborted"));
            return text_error(h, rt_sprintf("net/http: HTTP/1.x transport connection broken: %s", r == R_EOF ? S("unexpected EOF") : wire_error(h, r, "read")));
        }
        if (d->status == 100 && h->hold) h->hold = 0; // go on with the body
    } while (d->status / 100 == 1 && d->status != 101);
    h->limit = (i64)1 << 62;
    if ((h->expects && (h->seg == 0 || h->hold)) || d->close || d->status >= 300) h->stop_write = true;
    else h->hold = 0;
    Field *f = field(d, "Upgrade"), *c = field(d, "Connection");
    if (d->status == 101 && f && f->first->len && c && has_token(field_all(c), "Upgrade")) d->raw = true;
    return 1;
}

// --- the body ---

// Takes up to n bytes of what comes into out; at most cap + 1 in all. The number, or an error; 0 at the end.
static i64 take(Http *h, Buf *out, i64 n, i64 cap) {
    if (h->a == h->b) {
        h->a = h->b = 0;
        if (h->cap < 1 << 16 && n > h->cap) h->in = rt_alloc(1 << 16, ATOMIC), h->cap = 1 << 16;
        i64 r = fill(h);
        if (r <= 0) return r;
    }
    i64 have = h->b - h->a, left = cap + 1 - out->n;
    if (n > have) n = have;
    if (n > left) n = left;
    if (n > 0) buf_add(out, h->in + h->a, n);
    h->a += n;
    return n;
}

// The next k bytes, without using them: their number if fewer are left (0 bytes at the end: R_EOF).
static i64 peek(Http *h, i64 k) {
    while (h->b - h->a < k) {
        i64 r = fill(h);
        if (r < 0) return r;
        if (r == 0) return h->b - h->a;
    }
    return k;
}

static i64 read_chunks(Http *h, Buf *out, i64 cap) {
    i64 excess = 0, r;
    for (;;) {
        i64 n = 0; // the line with the size: at most 4,096 bytes, ended by CR LF
        while (h->a + n >= h->b || h->in[h->a + n] != '\n') {
            if (h->a + n < h->b) {
                if (++n == 4096) return text_error(h, S("header line too long"));
                continue;
            }
            if ((r = fill(h)) <= 0) return r ? r : text_error(h, S("unexpected EOF"));
        }
        const u8 *p = h->in + h->a;
        i64 cr = 0;
        while (cr < n && p[cr] != '\r') cr++;
        if (cr == n) return text_error(h, S("chunked line ends with bare LF"));
        if (cr != n - 1) return text_error(h, S("invalid CR in chunked line"));
        h->a += n + 1;
        excess += cr + 2;
        i64 e = 0, end = cr;
        while (end > 0 && space(p[end - 1])) end--;
        while (e < end && p[e] != ';') e++;
        if (e == 0) return text_error(h, S("empty hex number for chunk length"));
        u64 size = 0;
        for (i64 i = 0; i < e; i++) {
            if (hexval(p[i]) < 0) return text_error(h, S("invalid byte in chunk length"));
            if (i == 16) return text_error(h, S("http chunk length too large"));
            size = size << 4 | (u64)hexval(p[i]);
        }
        if (size == 0) return 1;
        // the sizes may not cost much more than what they announce
        excess = (i64)((u64)excess - 16 - 2 * size); // sizes from 2^62 on wrap around, in Go too: refused here
        if (excess < 0) excess = 0;
        if (excess > 16 << 10) return text_error(h, S("chunked encoding contains too much non-data"));
        while (size > 0) {
            r = take(h, out, size > (u64)1 << 40 ? (i64)1 << 40 : (i64)size, cap);
            if (r < 0) return r;
            if (out->n > cap) return 1;
            if (r == 0) return text_error(h, S("unexpected EOF"));
            size -= (u64)r;
        }
        if ((r = peek(h, 2)) < 0) return r;
        if (r < 2) return text_error(h, S("unexpected EOF"));
        if (h->in[h->a] != '\r' || h->in[h->a + 1] != '\n') return text_error(h, S("malformed chunked encoding"));
        h->a += 2;
    }
}

// body.readTrailer: fields after the last chunk are read and thrown away
static i64 read_trailer(Http *h) {
    i64 r = peek(h, 2);
    if (r == NET_TIMEOUT || r == NET_STOP) return r;
    if (r < 2) return text_error(h, S("http: unexpected EOF reading trailer"));
    if (h->in[h->a] == '\r' && h->in[h->a + 1] == '\n') {
        h->a += 2;
        return 1;
    }
    for (i64 k = 4;; k++) { // it has to end within 4,096 bytes
        r = k > 4096 ? 0 : peek(h, k);
        if (r == NET_TIMEOUT || r == NET_STOP) return r;
        if (r < k) return text_error(h, S("http: suspiciously long trailer after chunked body"));
        if (memcmp(h->in + h->a + k - 4, "\r\n\r\n", 4) == 0) break;
    }
    Buf scratch = {0};
    r = read_fields(h, 0, &scratch);
    return r == R_EOF ? text_error(h, S("http: unexpected EOF reading trailer")) : r;
}

static i64 read_body(Http *h, Head *d, Buf *out, i64 cap) {
    i64 r;
    if (d->chunked) {
        if ((r = read_chunks(h, out, cap)) < 0) return r;
        return out->n > cap ? 1 : read_trailer(h);
    }
    if (d->unsized || d->raw) {
        while (out->n <= cap && (r = take(h, out, cap + 1, cap)) != 0)
            if (r < 0) return r;
        return 1;
    }
    for (i64 left = d->length; left > 0 && out->n <= cap; left -= r) {
        r = take(h, out, left, cap);
        if (r < 0) return r;
        if (r == 0) return text_error(h, S("unexpected EOF"));
    }
    return 1;
}

// --- gzip (compress/gzip and compress/flate) ---
// net/http asks every server for gzip and unpacks it, so this does too.

typedef struct Huff {
    u16 fast[512];        // by the next 9 bits: symbol << 4 | length, 0 if the code is longer or is none
    u16 count[16], sym[288];
    i64 min, max;
} Huff;

typedef struct Inflate {
    const u8 *p;
    i64 n, at, start; // start: of this deflate stream, for the place in messages
    u32 bits, nb;
    Buf *out;
    i64 from; // where this member begins in out
    Huff lit, dist, fixed; // fixed: the codes of blocks that bring none, made for the first of them
} Inflate;

// The codes for these lengths; false if they do not fill the space exactly (one code of one bit may stand alone).
static bool huff_make(Huff *h, const u8 *len, i64 n) {
    memset(h, 0, sizeof *h);
    i64 code = 0, first[16], offs[16];
    for (i64 i = 0; i < n; i++)
        if (len[i]) h->count[len[i]]++;
    for (i64 l = 15; l > 0; l--)
        if (h->count[l]) h->min = l, h->max = h->max ? h->max : l;
    if (!h->max) return true;
    i64 o = 0;
    for (i64 l = 1; l <= 15; l++) {
        code = (l > h->max ? code : code << 1);
        first[l] = code, offs[l] = o;
        code += h->count[l], o += h->count[l];
    }
    if (code != (i64)1 << h->max && !(code == 1 && h->max == 1)) return false;
    for (i64 i = 0; i < n; i++) {
        i64 l = len[i];
        if (!l) continue;
        h->sym[offs[l]++] = (u16)i;
        i64 c = first[l]++, rev = 0;
        if (l > 9) continue;
        for (i64 k = 0; k < l; k++) rev |= (c >> k & 1) << (l - 1 - k);
        for (; rev < 512; rev += (i64)1 << l) h->fast[rev] = (u16)(i << 4 | l);
    }
    return true;
}

enum { Z_END = -1, Z_BAD = -2 }; // the input has ended; it is damaged

static bool need(Inflate *z, u32 n) {
    while (z->nb < n) {
        if (z->at == z->n) return false;
        z->bits |= (u32)z->p[z->at++] << z->nb, z->nb += 8;
    }
    return true;
}

static i64 huff_read(Inflate *z, Huff *h) { // a byte is only taken when it is needed, as in Go, so that the place in messages agrees
    if (!h->max) return Z_BAD;
    if (!need(z, (u32)h->min)) return Z_END;
    for (;;) {
        u16 f = h->fast[z->bits & 511];
        u32 l = f & 15;
        if (f && l <= z->nb) {
            z->bits >>= l, z->nb -= l;
            return f >> 4;
        }
        if (!f && (z->nb >= 9 || h->max <= (i64)z->nb)) break;
        if (!need(z, z->nb + 1)) return Z_END;
    }
    i64 code = 0, first = 0, index = 0;
    for (i64 l = 1; l <= h->max; l++) {
        if (!need(z, (u32)l)) return Z_END;
        code |= z->bits >> (l - 1) & 1;
        i64 c = h->count[l];
        if (code - c < first) {
            z->bits >>= l, z->nb -= (u32)l;
            return h->sym[index + (code - first)];
        }
        index += c, first = (first + c) << 1, code <<= 1;
    }
    return Z_BAD;
}

static i64 take_bits(Inflate *z, u32 n) {
    if (!need(z, n)) return Z_END;
    i64 v = z->bits & (((u32)1 << n) - 1);
    z->bits >>= n, z->nb -= n;
    return v;
}

static i64 read_codes(Inflate *z) {
    static const u8 order[19] = {16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15};
    if (!need(z, 14)) return Z_END;
    i64 nl = take_bits(z, 5) + 257;
    if (nl > 286) return Z_BAD;
    i64 nd = take_bits(z, 5) + 1;
    if (nd > 30) return Z_BAD;
    i64 nc = take_bits(z, 4) + 4, v;
    u8 len[320];
    memset(len, 0, sizeof len);
    for (i64 i = 0; i < nc; i++) {
        if ((v = take_bits(z, 3)) < 0) return v;
        len[order[i]] = (u8)v;
    }
    if (!huff_make(&z->lit, len, 19)) return Z_BAD;
    memset(len, 0, sizeof len);
    for (i64 i = 0; i < nl + nd;) {
        if ((v = huff_read(z, &z->lit)) < 0) return v;
        if (v < 16) {
            len[i++] = (u8)v;
            continue;
        }
        if (v == 16 && i == 0) return Z_BAD;
        u8 b = v == 16 ? len[i - 1] : 0;
        i64 rep = take_bits(z, v == 16 ? 2 : v == 17 ? 3 : 7);
        if (rep < 0) return rep;
        rep += v == 18 ? 11 : 3;
        if (i + rep > nl + nd) return Z_BAD;
        while (rep--) len[i++] = b;
    }
    if (!huff_make(&z->lit, len, nl) || !huff_make(&z->dist, len + nl, nd)) return Z_BAD;
    if (z->lit.min < len[256]) z->lit.min = len[256];
    return 0;
}

// One deflate stream. 0 at its end; stops when the output passes LIMIT.
static i64 inflate(Inflate *z) {
    z->bits = z->nb = 0, z->start = z->at, z->from = z->out->n;
    for (bool last = false; !last;) {
        if (!need(z, 3)) return Z_END;
        last = take_bits(z, 1);
        i64 type = take_bits(z, 2), v;
        if (type == 3) return Z_BAD;
        if (type == 0) {
            z->bits = z->nb = 0; // to the next whole byte
            if (z->n - z->at < 4) return z->at = z->n, Z_END;
            const u8 *p = z->p + z->at;
            i64 n = p[0] | p[1] << 8;
            z->at += 4;
            if ((n ^ 0xffff) != (p[2] | p[3] << 8)) return Z_BAD;
            i64 have = z->n - z->at < n ? z->n - z->at : n;
            if (have > 0) buf_add(z->out, z->p + z->at, have);
            z->at += have;
            if (z->out->n > LIMIT) return 0;
            if (have < n) return Z_END;
            continue;
        }
        bool fixed = type == 1;
        Huff *lit = fixed ? &z->fixed : &z->lit;
        if (fixed) {
            u8 len[288];
            for (i64 i = 0; i < 288 && !lit->max; i++) len[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
            if (!lit->max) huff_make(lit, len, 288); // once: a block may have only ten bits
        } else if ((v = read_codes(z)) < 0) {
            return v;
        }
        while ((v = huff_read(z, lit)) != 256) {
            if (v < 0) return v;
            if (v < 256) {
                u8 c = (u8)v;
                buf_add(z->out, &c, 1);
                if (z->out->n > LIMIT) return 0;
                continue;
            }
            if (v > 285) return Z_BAD;
            i64 len, dist, x;
            if (v < 265) len = v - 254;
            else if (v == 285) len = 258;
            else {
                i64 k = (v - 261) >> 2;
                if ((x = take_bits(z, (u32)k)) < 0) return x;
                len = 3 + ((4 + ((v - 265) & 3)) << k) + x;
            }
            if (fixed) {
                if ((x = take_bits(z, 5)) < 0) return x;
                dist = (x & 1) << 4 | (x & 2) << 2 | (x & 4) | (x & 8) >> 2 | (x & 16) >> 4;
            } else if ((dist = huff_read(z, &z->dist)) < 0) {
                return dist;
            }
            if (dist > 29) return Z_BAD;
            if (dist >= 4) {
                i64 k = (dist - 2) >> 1;
                if ((x = take_bits(z, (u32)k)) < 0) return x;
                dist = ((2 + (dist & 1)) << k) + x;
            }
            dist++;
            if (dist > z->out->n - z->from) return Z_BAD;
            while (len > 0) { // the piece may overlap itself
                i64 k = dist < len ? dist : len;
                u8 t[258];
                memcpy(t, z->out->p + z->out->n - dist, k);
                buf_add(z->out, t, k);
                len -= k;
            }
            if (z->out->n > LIMIT) return 0;
        }
    }
    return 0;
}

static u32 crc_table[256];

static u32 crc32(u32 c, const u8 *p, i64 n) {
    if (!crc_table[1])
        for (u32 i = 0; i < 256; i++) {
            u32 x = i;
            for (int k = 0; k < 8; k++) x = x & 1 ? 0xedb88320 ^ x >> 1 : x >> 1;
            crc_table[i] = x;
        }
    c = ~c;
    for (i64 i = 0; i < n; i++) c = crc_table[(c ^ p[i]) & 255] ^ c >> 8;
    return ~c;
}

static u32 le32(const u8 *p) { return p[0] | p[1] << 8 | p[2] << 16 | (u32)p[3] << 24; }

// Unpacks in into out. 0; R_EOF if the input ends too early (then the error of the connection counts, if
// there was one), or R_TEXT.
static i64 gunzip(Http *h, Buf *in, Buf *out) {
    const u8 *p = in->p;
    i64 n = in->n, at = 0;
    Inflate *z = rt_alloc(sizeof(Inflate), SCAN);
    z->p = p, z->n = n, z->out = out;
    while (at < n) { // one member after the other
        i64 s = at;
        if (n - at < 10) return R_EOF;
        if (p[at] != 31 || p[at + 1] != 139 || p[at + 2] != 8) return text_error(h, S("gzip: invalid header"));
        u8 flags = p[at + 3];
        at += 10;
        if (flags & 4) {
            if (n - at < 2) return R_EOF;
            at += 2 + (p[at] | p[at + 1] << 8);
            if (at > n) return R_EOF;
        }
        for (int f = 8; f <= 16; f *= 2) { // a name, a comment: up to a zero byte, at most 511 before it
            if (!(flags & f)) continue;
            i64 k = 0;
            while (at + k < n && k < 512 && p[at + k]) k++;
            if (k == 512) return text_error(h, S("gzip: invalid header"));
            if (at + k == n) return R_EOF;
            at += k + 1;
        }
        if (flags & 2) {
            if (n - at < 2) return R_EOF;
            if ((crc32(0, p + s, at - s) & 0xffff) != (u32)(p[at] | p[at + 1] << 8)) return text_error(h, S("gzip: invalid header"));
            at += 2;
        }
        z->at = at;
        i64 from = out->n, r = inflate(z);
        if (out->n > LIMIT) return 0;
        if (r == Z_END) return R_EOF;
        if (r == Z_BAD) return text_error(h, rt_sprintf("flate: corrupt input before offset %d", z->at - z->start));
        at = z->at;
        if (n - at < 8) return R_EOF;
        u32 crc = out->n > from ? crc32(0, out->p + from, out->n - from) : 0;
        if (le32(p + at) != crc || le32(p + at + 4) != (u32)(out->n - from)) return text_error(h, S("gzip: invalid checksum"));
        at += 8;
    }
    return 0;
}

// --- plain TCP under the client ---

static i64 tcp_start(Wire *w) {
    (void)w;
    return 0;
}

static i64 tcp_read(Wire *w, u8 *p, i64 n) {
    i64 r = sys_read(w->fd, p, n);
    return net_would_block(r) ? WIRE_WANT_READ : r;
}

static i64 tcp_write(Wire *w, const u8 *p, i64 n) {
    i64 r = net_send(w->fd, p, n);
    return net_would_block(r) ? WIRE_WANT_WRITE : r;
}

static void tcp_close(Wire *w) { net_close(w->fd); }

// https:// goes through TLS (tls.c) or fails; it never falls back to http. Asked before any connection is made
// (w->fd is -1 then).
static void wire_choose(Wire *w, bool https) {
    if (https) {
        tls_wire(w);
        return;
    }
    w->start = tcp_start, w->read = tcp_read, w->write = tcp_write, w->close = tcp_close;
}

// --- the connection ---

typedef struct Racer { // tries addresses one after the other
    NetAddr *a[DNS_MAX];
    i64 n, i, fd, until;
    bool on;
    Str *err; // of the first address: it says most
} Racer;

static void racer_failed(Racer *r, const char *call, i64 e, i64 port) {
    if (r->fd >= 0) net_close(r->fd);
    r->fd = -1;
    Str *to = net_show(r->a[r->i], port);
    if (!r->err) r->err = e ? rt_sprintf("dial tcp %s: %c: %s", to, call, rt_errno_text(-e)) : rt_sprintf("dial tcp %s: i/o timeout", to);
    r->i++;
}

// --- connections that are kept ---
//
// A connection whose answer has come to its end stays open for a while. Without that a service that asks
// another one more than a few hundred times a second runs out of ports. A server may close an idle
// connection at any time, so:
//   - it is used again only if nothing has come on it meanwhile, neither data nor its end;
//   - if it fails before the first byte of an answer, a request that may be repeated (GET, HEAD, OPTIONS,
//     TRACE) is sent again on a new one; any other only if none of its bytes went out;
//   - other methods take only one that was busy less than a second ago, and that has either served two
//     requests or stayed open for a quarter of a second: some servers close after every answer without saying
//     so, and under load their close can come many milliseconds later. (Go takes any, and fails with
//     "http: server closed idle connection" or a reset when it is closed at that moment.)
// One thread: what is taken is out of the pool until it is put back.

enum { POOL = 100, POOL_HOST = 16 };
#define IDLE (90 * SECOND)
#define IDLE_OTHERS SECOND
#define PROOF (SECOND / 4)

typedef struct Idle {
    Wire w;
    Str *key, *local, *remote;
    i64 since;
    bool proven; // has served two requests
} Idle;

static Idle *pool[POOL]; // the one used last at the end
static i64 pooled;

static void pool_remove(i64 i, bool close) {
    Idle *c = pool[i];
    if (close) c->w.close(&c->w);
    for (pooled--; i < pooled; i++) pool[i] = pool[i + 1];
    pool[pooled] = 0;
}

static bool pool_take(Http *h, Str *key, bool repeatable) {
    for (i64 i = pooled - 1; i >= 0; i--) {
        Idle *c = pool[i];
        i64 age = rt_now() - c->since;
        if (!strEq(c->key, key) || (!repeatable && (age > IDLE_OTHERS || (!c->proven && age < PROOF)))) continue;
        u8 b;
        i64 r = age < IDLE ? c->w.read(&c->w, &b, 1) : 0;
        pool_remove(i, r != WIRE_WANT_READ);
        if (r != WIRE_WANT_READ) continue;
        h->w = c->w, h->local = c->local, h->remote = c->remote, h->reused = true;
        return true;
    }
    return false;
}

static void pool_put(Http *h, Str *key) {
    i64 now = rt_now(), same = 0;
    for (i64 i = pooled - 1; i >= 0; i--) {
        if (now - pool[i]->since >= IDLE) pool_remove(i, true);
        else same += strEq(pool[i]->key, key);
    }
    if (same >= POOL_HOST) { // not instead of an older one: those would never get old enough for a POST
        h->w.close(&h->w);
        return;
    }
    if (pooled == POOL) pool_remove(0, true);
    bool arena = rt_arena_on;
    rt_arena_on = false; // it outlives the request
    Idle *c = rt_alloc(sizeof(Idle), SCAN);
    c->w = h->w, c->w.host = str_new(h->w.host->p, h->w.host->len), c->w.why = 0, c->since = now, c->proven = h->reused;
    c->key = str_new(key->p, key->len), c->local = str_new(h->local->p, h->local->len), c->remote = str_new(h->remote->p, h->remote->len);
    pool[pooled++] = c;
    rt_arena_on = arena;
}

// --- a new connection ---

enum { FALLBACK = 300, LEAST = 2000 }; // milliseconds

// Connects to the first address that answers (net.Dialer.dialParallel): those of the family of the first
// one in turn, each with its share of the time, and after FALLBACK milliseconds those of the other family
// at the same time. The descriptor, or 0 - 1 and *err, NET_TIMEOUT or NET_STOP.
static i64 net_dial(NetAddr *as, i64 n, i64 port, i64 until, Str **err) {
    Racer *rs = rt_alloc(2 * sizeof(Racer), SCAN);
    rs[0].fd = rs[1].fd = -1, rs[0].on = true;
    for (i64 i = 0; i < n; i++) {
        Racer *r = &rs[as[i].v6 != as[0].v6];
        r->a[r->n++] = &as[i];
    }
    i64 second = rt_now() + FALLBACK * 1000000, won = -1, res = 0;
    while (won < 0 && res == 0) {
        FdWait w[2];
        Racer *of[2];
        i64 k = 0, first = until, now = rt_now();
        if (now >= until) res = NET_TIMEOUT;
        for (int i = 0; i < 2 && won < 0 && res == 0; i++) {
            Racer *r = &rs[i];
            if (i == 1 && !r->on && r->n) {
                if (now < second && rs[0].i < rs[0].n) {
                    if (second < first) first = second;
                    continue;
                }
                r->on = true;
            }
            while (r->on && r->fd < 0 && r->i < r->n && won < 0) {
                NetAddr *a = r->a[r->i];
                i64 share = (until - now) / (r->n - r->i);
                if (share < (i64)LEAST * 1000000) share = (i64)LEAST * 1000000;
                r->until = now + share;
                r->fd = net_socket(a->v6, false);
                if (r->fd < 0) {
                    racer_failed(r, "socket", r->fd, port);
                    continue;
                }
                i64 c = net_connect(r->fd, a, port);
                if (c == 0) won = r->fd;
                else if (!net_pending(c)) racer_failed(r, "connect", c, port);
            }
            if (won >= 0 || r->fd < 0) continue;
            w[k].fd = r->fd, w[k].want = WAIT_WRITE, of[k++] = r;
            if (r->until < first) first = r->until;
        }
        if (won >= 0 || res) break;
        if (k == 0) {
            if (rs[1].n && !rs[1].on) continue; // the first family has failed: the second one now
            *err = rs[0].err;
            return -1;
        }
        if (net_wait(w, k, first) == NET_STOP) {
            res = NET_STOP;
            break;
        }
        now = rt_now();
        for (i64 i = 0; i < k && won < 0; i++) {
            i64 c = w[i].ready ? net_connected(of[i]->fd) : 0;
            if (c == 1) won = of[i]->fd;
            else if (c < 0) racer_failed(of[i], "connect", c, port);
            else if (now >= of[i]->until && now < until) racer_failed(of[i], 0, 0, port);
        }
    }
    for (int i = 0; i < 2; i++)
        if (rs[i].fd >= 0 && rs[i].fd != won) net_close(rs[i].fd);
    return won >= 0 ? won : res;
}

// --- a call ---

static bool sized_method(Str *m) { return is(m, "POST") || is(m, "PUT") || is(m, "PATCH"); }

// The headers of the program as http.Header.Set keeps them, sorted by name. *why: what net/http refuses.
static void *request_headers(void *headers, Str *body, Str **keys, i64 *nkeys, Str **why) {
    void *m = new_headers();
    i64 n = 0;
    bool typed = false;
    for (i64 i = map_next(headers, 0, map_len(headers)); i >= 0; i = map_next(headers, i + 1, map_len(headers))) {
        Str *k = (Str *)map_key(headers, i);
        k = canonical(k->p, k->len);
        typed = typed || is(k, "Content-Type");
        if (!map_find(m, (u64)k)) keys[n++] = k;
        map_set(m, (u64)k, map_val(headers, i));
    }
    if (body->len && !typed) {
        keys[n++] = S("Content-Type");
        map_set(m, (u64)keys[n - 1], (u64)S("application/json"));
    }
    for (i64 i = 1; i < n; i++) {
        Str *k = keys[i];
        i64 j = i;
        for (; j > 0 && strCmp(k, keys[j - 1]) < 0; j--) keys[j] = keys[j - 1];
        keys[j] = k;
    }
    for (i64 i = 0; i < n && !*why; i++) {
        Str *v = (Str *)*map_find(m, (u64)keys[i]);
        if (!is_token(keys[i])) *why = quoted("net/http: invalid header field name", keys[i]->p, keys[i]->len);
        for (i64 j = 0; j < v->len && !*why; j++) // a line end would begin a header of its own
            if ((v->p[j] < ' ' && v->p[j] != '\t') || v->p[j] == 0x7f) *why = quoted("net/http: invalid header field value for", keys[i]->p, keys[i]->len);
    }
    *nkeys = n;
    return m;
}

static Str *get(void *m, const char *key) { // "" if it is not there
    u64 *v = map_find(m, (u64)str_c(key));
    return v ? (Str *)*v : S("");
}

// Request.write: the lines in the order of net/http
static Str *build_request(Address *a, Str *method, Str *body, void *m, Str **keys, i64 n, bool *gzip) {
    Buf b = {0};
    Str *host = a->host;
    for (i64 i = 0; i < host->len; i++)
        if (!alnum(host->p[i]) && !in_set(host->p[i], "!$%&()*+,-.:;=[]'_~")) host = S(""); // ValidHostHeader
    i64 close = last_of(host->p, host->len, ']'), zone = last_of(host->p, close < 0 ? 0 : close, '%');
    if (host->len && host->p[0] == '[' && zone >= 0) host = rt_sprintf("%s%s", part(host->p, 0, zone), part(host->p, close, host->len));
    buf_str(&b, method);
    buf_c(&b, " ");
    if (a->path->len) buf_str(&b, a->path);
    else if (is(method, "CONNECT")) buf_str(&b, host);
    else buf_c(&b, "/");
    buf_c(&b, " HTTP/1.1\r\nHost: ");
    buf_str(&b, host);
    buf_c(&b, "\r\n");
    Str *agent = map_find(m, (u64)S("User-Agent")) ? get(m, "User-Agent") : S("Go-http-client/1.1");
    if (agent->len) buf_str(&b, rt_sprintf("User-Agent: %s\r\n", trimmed(agent->p, agent->len)));
    if (body->len || sized_method(method)) buf_str(&b, rt_sprintf("Content-Length: %d\r\n", body->len));
    for (i64 i = 0; i < n; i++) {
        Str *k = keys[i];
        if (is(k, "Host") || is(k, "User-Agent") || is(k, "Content-Length") || is(k, "Transfer-Encoding") || is(k, "Trailer")) continue; // these are not the program's to say
        Str *v = (Str *)*map_find(m, (u64)k);
        buf_str(&b, rt_sprintf("%s: %s\r\n", k, trimmed(v->p, v->len)));
    }
    *gzip = !get(m, "Accept-Encoding")->len && !get(m, "Range")->len && !is(method, "HEAD");
    if (*gzip) buf_c(&b, "Accept-Encoding: gzip\r\n");
    buf_c(&b, "\r\n");
    return buf_done(&b);
}

// Replaces any password in scheme://user:password@authority with xxxxx so errors never leak secrets.
static Str *safe_url(Str *url) {
    const u8 *p = url->p;
    i64 n = url->len, from = -1;
    for (i64 i = 0; i < n; i++) {
        if (p[i] == '/' || p[i] == '?' || p[i] == '#') {
            if (p[i] == '/' && i + 1 < n && p[i + 1] == '/' && (i == 0 || p[i - 1] == ':')) from = i + 2;
            break;
        }
    }
    if (from < 0) return url;
    i64 end = from;
    while (end < n && p[end] != '/' && p[end] != '?' && p[end] != '#') end++;
    i64 at = last_of(p + from, end - from, '@') + from;
    if (at < from) return url;
    i64 colon = from;
    while (colon < at && p[colon] != ':') colon++;
    if (colon >= at) return url;
    Buf b = {0};
    buf_add(&b, p, colon + 1);
    buf_c(&b, "xxxxx");
    buf_add(&b, p + at, n - at);
    return buf_done(&b);
}

static _Noreturn void fetch_fail(Str *url, f64 timeout, i64 r, Str *why) {
    url = safe_url(url);
    if (r == NET_TIMEOUT) failf("fetch %s: no answer within %s seconds", url, float_g(timeout));
    if (r == NET_STOP) failf("fetch %s: %s", url, rt_wait_why ? rt_wait_why : S("the service stops"));
    failf("fetch %s: %s", url, why);
}

static Response *answer_of(Head *d, Str *body) {
    Response *a = rt_alloc(sizeof(Response), SCAN);
    Field *type = field(d, "Content-Type");
    a->status = d->status, a->body = body, a->type = type ? type->first : S("");
    a->headers = new_headers();
    for (i64 i = 0; i < d->n; i++)
        if (!d->f[i].gone) map_set(a->headers, (u64)d->f[i].key, (u64)field_all(&d->f[i]));
    return a;
}

// Everything on an open connection: 1 and *a, or an error with *why.
static i64 converse(Http *h, Str *head, Str *body, bool head_method, bool expects, bool gzip, Response **a, Str **why) {
    Head *d = rt_alloc(sizeof(Head), SCAN);
    h->out[0] = head->p, h->outn[0] = head->len, h->out[1] = body->p, h->outn[1] = body->len;
    h->expects = expects && body->len;
    h->cap = 4096, h->in = rt_alloc(h->cap, ATOMIC);
    i64 r;
    while (!h->reused && (r = h->w.start(&h->w)) < 0) {
        if (r == WIRE_WANT_READ || r == WIRE_WANT_WRITE) {
            FdWait w = {h->w.fd, r == WIRE_WANT_READ ? WAIT_READ : WAIT_WRITE, 0};
            r = net_wait(&w, 1, h->until);
            if (r == NET_STOP) return r;
            if (rt_now() >= h->until) return NET_TIMEOUT;
        } else if (r != -4) {
            *why = wire_error(h, r, "read");
            return r;
        }
    }
    r = read_answer(h, d, head_method);
    if ((r == R_EOF || r == WIRE_CUT) && !h->any && h->werr) {
        *why = wire_error(h, h->werr, "write"); // nothing has come: the first error is the one of writing
        return r;
    }
    Buf raw = {0}, *out = &raw;
    if (r == 1) {
        Field *f = field(d, "Content-Encoding");
        bool has = d->chunked || d->unsized || d->length > 0;
        bool unpack = gzip && has && !d->raw && f && is_fold(f->first->p, f->first->len, "gzip");
        i64 cap = unpack ? LIMIT + (128 << 10) : LIMIT;
        r = read_body(h, d, &raw, cap);
        if (unpack && r != NET_TIMEOUT && r != NET_STOP) {
            f->gone = true;
            drop(d, "Content-Length");
            Buf *plain = rt_alloc(sizeof(Buf), SCAN);
            Str *kept = h->why;
            i64 g = gunzip(h, &raw, plain);
            if (g == R_TEXT || plain->n > LIMIT) r = g == 0 ? 1 : g;
            else if (raw.n > cap) r = text_error(h, S("the answer is larger than 10 MB"));
            else if (g == R_EOF && r == 1) r = text_error(h, S("unexpected EOF"));
            else if (r == R_TEXT) h->why = kept;
            out = plain;
        }
    }
    if (r == 1) {
        if (out->n > LIMIT) {
            *why = S("the answer is larger than 10 MB");
            return R_TEXT;
        }
        *a = answer_of(d, buf_done(out));
        bool written = h->seg == 2 || (h->seg == 1 && h->sent == h->outn[1]);
        h->keep = written && !h->werr && h->a == h->b && !d->close && !d->unsized && !d->raw && d->status > 199;
        return 1;
    }
    if (r != NET_TIMEOUT && r != NET_STOP) *why = wire_error(h, r, "read");
    return r;
}

// --- addresses that fetch does not ask ---

// The IPv4 address that a refers to: itself, or the one inside an IPv6 address that some gateway or system takes for it
// (::1.2.3.4, ::ffff:1.2.3.4, NAT64 64:ff9b::1.2.3.4, 6to4 2002:102:304::). 0 without one.
static const u8 *inner_v4(NetAddr *a) {
    static const u8 nat64[12] = {0, 0x64, 0xff, 0x9b}, zero[12], mapped[12] = {[10] = 0xff, 0xff};
    const u8 *p = a->ip;
    if (!a->v6) return p;
    if (memcmp(p, nat64, 12) == 0 || memcmp(p, mapped, 12) == 0) return p + 12;
    if (memcmp(p, zero, 12) == 0 && (p[12] || p[13] || p[14] || p[15] > 1)) return p + 12;
    return p[0] == 0x20 && p[1] == 2 ? p + 2 : 0;
}

// Where clouds give a machine its keys: no program asks there with fetch, but a caller who can choose an address would.
static bool gives_keys(NetAddr *a) {
    static const u8 four[][4] = {
        {169, 254, 169, 254},                       // AWS, Google, Azure, Oracle, DigitalOcean, Hetzner, OpenStack
        {169, 254, 170, 2}, {169, 254, 170, 23},    // AWS: containers
        {168, 63, 129, 16}, {100, 100, 100, 200},   // Azure, Alibaba
        {169, 254, 42, 42}, {169, 254, 0, 23},      // Scaleway, Tencent
        {192, 0, 0, 192},                           // Oracle
    };
    static const u8 six[][16] = {
        {0xfd, 0, 0x0e, 0xc2, [14] = 2, 0x54}, {0xfd, 0, 0x0e, 0xc2, [15] = 0x23}, // AWS: fd00:ec2::254, fd00:ec2::23
        {0xfd, 0x20, 0, 0xce, [14] = 2, 0x54},                                     // Google: fd20:ce::254
        {0xfd, 0, 0, 0x42, [15] = 0x42},                                           // Scaleway: fd00:42::42
        {0xfe, 0x80, [12] = 0xa9, 0xfe, 0xa9, 0xfe},                               // OpenStack, Akamai: fe80::a9fe:a9fe
        {0xfd, 0, 0xa9, 0xfe, 0xa9, 0xfe, [15] = 1},                               // Akamai: fd00:a9fe:a9fe::1
        {0xfd, 0, 0, 0xc1, [12] = 0xa9, 0xfe, 0xa9, 0xfe},                         // Oracle: fd00:c1::a9fe:a9fe
    };
    const u8 *v4 = inner_v4(a);
    for (u64 i = 0; v4 && i < sizeof four / 4; i++)
        if (memcmp(v4, four[i], 4) == 0) return true;
    for (u64 i = 0; a->v6 && i < sizeof six / 16; i++)
        if (memcmp(a->ip, six[i], 16) == 0) return true;
    return false;
}

// Is a on the public internet? Not: this computer, private and shared networks, link-local, multicast, reserved, examples.
static bool is_public(NetAddr *a) {
    const u8 *p = inner_v4(a);
    if (a->none) return false;
    if (p) {
        u8 x = p[0], y = p[1], z = p[2];
        return !(x == 0 || x == 10 || x == 127 || x >= 224 || (x == 100 && y >> 6 == 1) || (x == 169 && y == 254) || (x == 172 && y >> 4 == 1) ||
                 (x == 192 && ((y == 0 && (z == 0 || z == 2)) || (y == 88 && z == 99) || y == 168)) || (x == 198 && (y >> 1 == 9 || (y == 51 && z == 100))) ||
                 (x == 203 && y == 0 && z == 113));
    }
    p = a->ip;
    if (p[0] >> 5 != 1) return false;                                              // public ones are 2000::/3
    if (p[0] == 0x20 && p[1] == 1 && (p[2] < 2 || (p[2] == 0x0d && p[3] == 0xb8))) return false; // 2001::/23, 2001:db8::/32
    return !(p[0] == 0x3f && p[1] == 0xff && p[2] < 0x10);                         // 3fff::/20
}

// Why fetch does not connect to a, or 0.
const char *net_refused(NetAddr *a, bool public) {
    if (!a->none && gives_keys(a)) return "gives out the keys of this machine in a cloud: `fetch` does not ask it";
    return public && !is_public(a) ? "is not a public address, and `public=true` asks only those" : 0;
}

// Takes out of the n addresses of a name those that are not to be asked. Fails if none is left.
static i64 allowed(NetAddr *as, i64 n, bool public, Str *shown) {
    i64 k = 0;
    const char *why = 0;
    NetAddr first = {0};
    for (i64 i = 0; i < n; i++) {
        const char *no = net_refused(&as[i], public);
        if (!no) as[k++] = as[i];
        else if (!why) why = no, first = as[i];
    }
    if (k == 0) {
        Str *s = net_show(&first, 0); // "10.0.0.5:0", "[::1]:0"
        failf("fetch %s: %s %c", shown, first.none ? S("this computer") : str_new(s->p, s->len - 2), why);
    }
    return k;
}

static void connect_to(Http *h, Str *url, Str *name, i64 port, f64 timeout, bool public) {
    NetAddr *as = rt_alloc(DNS_MAX * sizeof(NetAddr), ATOMIC);
    Str *why = 0, *shown = safe_url(url);
    i64 n = 1, r;
    as->none = !name->len;
    if (name->len) {
        r = net_parse_ip(name->p, name->len, as);
        if (r < 0) failf("fetch %s: native: the name of an interface in an address is not supported yet: write its number", shown);
        if (r == 0) {
            n = dns_lookup(name, h->until, as, &why);
            if (n < 0) fetch_fail(shown, timeout, n, 0);
            if (n == 0) failf("fetch %s: dial tcp: %s", shown, why);
        }
    }
    n = allowed(as, n, public, shown); // these very addresses are connected to: the name is not asked for again
    r = net_dial(as, n, port, h->until, &why);
    if (r < 0) fetch_fail(shown, timeout, r, why);
    h->w.fd = r;
    i64 one = 1;
    sys_call(208, 105, r, 6, 1, (i64)&one, 4, 0); // TCP_NODELAY, as Go sets it
    h->local = net_local(r), h->remote = net_remote(r);
}

Response *fetch_now(Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public) {
    Str *shown = safe_url(url);
    Address *a = address_parse(url);
    if (!a || (!is(a->scheme, "http") && !is(a->scheme, "https"))) failf("fetch %s: the address must start with http:// or https://", shown);
    if (method->len == 0) method = S("GET");
    if (!is_token(method)) failf("fetch %s: `%s` is not a method", shown, method);
    Str *why = 0;
    i64 nkeys = 0;
    Str **keys = rt_alloc((map_len(headers) + 2) * 8, SCAN); // and Content-Type, Authorization
    void *m = request_headers(headers, body, keys, &nkeys, &why);
    if (why) failf("fetch %s: %s", shown, why);
    if (a->user && get(m, "Authorization")->len == 0) {
        if (!map_find(m, (u64)S("Authorization"))) {
            i64 j = nkeys++;
            Str *k = S("Authorization");
            for (; j > 0 && strCmp(k, keys[j - 1]) < 0; j--) keys[j] = keys[j - 1];
            keys[j] = k;
        }
        map_set(m, (u64)S("Authorization"), (u64)rt_sprintf("Basic %s", base64(a->user)));
    }
    bool https = is(a->scheme, "https"), gzip;
    Wire wire = {0};
    wire.fd = -1, wire.host = a->name;
    wire_choose(&wire, https);
    for (i64 i = 0; i < a->name->len; i++)
        if (a->name->p[i] >= 0x80) failf("fetch %s: native: a name with letters outside a-z is not supported yet: write it as the browser sends it, with xn--", shown);
    Str *head = build_request(a, method, body, m, keys, nkeys, &gzip);
    i64 port = a->port->len ? 0 : https ? 443 : 80;
    for (i64 i = 0; i < a->port->len; i++) port = port > 65535 ? port : port * 10 + (a->port->p[i] - '0');
    if (port > 65535) failf("fetch %s: dial tcp: address %s: invalid port", shown, a->port);
    bool repeatable = is(method, "GET") || is(method, "HEAD") || is(method, "OPTIONS") || is(method, "TRACE");
    bool last = is(method, "CONNECT") || has_token(get(m, "Connection"), "close"), expects = has_token(get(m, "Expect"), "100-continue");
    Str *key = rt_sprintf("%c%s://%s:%d", public ? "public " : "", a->scheme, a->name, port); // a kept connection has passed the same test
    if (rt_fetch_stored && !rt_fetch_stored()) fetch_fail(shown, timeout, NET_STOP, 0);
    i64 until = rt_now() + (i64)((timeout < 1e6 ? timeout : 1e6) * 1e9);
    for (bool again = false;; again = true) {
        Http *h = rt_alloc(sizeof(Http), SCAN);
        Response *res = 0;
        h->until = until;
        if (last || again || !pool_take(h, key, repeatable)) {
            h->w = wire;
            connect_to(h, shown, a->name, port, timeout, public);
        }
        i64 r = converse(h, head, body, is(method, "HEAD"), expects, gzip, &res, &why);
        if (r == 1 && h->keep && !last) pool_put(h, key);
        else h->w.close(&h->w);
        if (r == 1) return res;
        bool untouched = !h->any && r != NET_TIMEOUT && r != NET_STOP;
        if (h->reused && untouched && (repeatable || (h->seg == 0 && h->sent == 0))) continue;
        if (h->reused && untouched && r == R_EOF) why = S("http: server closed idle connection");
        fetch_fail(shown, timeout, r, why);
    }
}

// --- tests: fake_fetch ---

typedef struct Fake {
    struct Fake *next;
    Str *prefix;
    Response a;
} Fake;

static Fake *fakes;
static bool in_test;

void rt_fetch_test(void) { in_test = true, fakes = 0; }

static Str *kept(Str *s) { return str_new(s->p, s->len); }

void fake_fetch_(Str *prefix, Str *body, i64 status, Str *type, void *headers) {
    if (!in_test) failc("fake_fetch works only in `zepto test`");
    bool arena = rt_arena_on;
    rt_arena_on = false; // it outlives the route that calls it
    Fake *f = fakes;
    while (f && !strEq(f->prefix, prefix)) f = f->next;
    if (!f) {
        f = rt_alloc(sizeof(Fake), SCAN);
        f->prefix = kept(prefix), f->next = fakes, fakes = f;
    }
    f->a.body = kept(body), f->a.status = status, f->a.type = kept(type), f->a.headers = new_headers();
    for (i64 i = map_next(headers, 0, map_len(headers)); i >= 0; i = map_next(headers, i + 1, map_len(headers))) {
        Str *k = (Str *)map_key(headers, i);
        map_set(f->a.headers, (u64)canonical(k->p, k->len), (u64)kept((Str *)map_val(headers, i)));
    }
    rt_arena_on = arena;
}

static Response *fake_answer(Str *url) {
    Fake *best = 0;
    for (Fake *f = fakes; f; f = f->next)
        if (url->len >= f->prefix->len && memcmp(url->p, f->prefix->p, f->prefix->len) == 0 && (!best || f->prefix->len > best->prefix->len)) best = f;
    if (!best) {
        Str *shown = safe_url(url);
        Address *a = address_parse(url);
        Str *base = a ? rt_sprintf("%s://%s/", a->scheme, a->full) : shown;
        Buf q = {0};
        buf_quote(&q, base->p, base->len);
        failf("fetch in a test: no fake_fetch for %s\n    help: add `fake_fetch(%s, Response(...))` to the test", shown, buf_done(&q));
    }
    Response *r = rt_alloc(sizeof(Response), SCAN);
    *r = best->a;
    r->headers = map_copy(r->headers);
    return r;
}

Response *fetch_(Str *url, Str *method, Str *body, void *headers, f64 timeout, i64 public) {
    if (rt_fetch_changed && rt_fetch_changed()) failc("fetch must come before the first change to a table: call fetch first, then change rows");
    if (!(timeout > 0)) failc("fetch: the timeout must be more than 0 seconds");
    rt_seen = true; // the other side sees it, even if its answer comes before this route has to wait
    i64 held = rt_tables_wait ? rt_tables_wait() : 0;
    Response *r = in_test ? 0 : rec_run ? rec_fetch(url, method, body, headers, timeout, public) : fetch_now(url, method, body, headers, timeout, public);
    if (rt_tables_go_on) rt_tables_go_on(held);
    if (r && rec_on != REC_PLAY) return r;
    Address *a = address_parse(url); // a test needs no fake answer to see that an address is refused, and a playback does not ask for it
    NetAddr to;
    if (a && net_parse_ip(a->name->p, a->name->len, &to) == 1) allowed(&to, 1, public, safe_url(url));
    return r ? r : fake_answer(url);
}
