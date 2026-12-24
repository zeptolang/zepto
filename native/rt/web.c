// The web server of serve(): HTTP/1.1 as Go's net/http server answers it, and the running of the
// routes. One thread, one loop of events (epoll on Linux, kqueue on macOS); a
// request is read whole before its route runs, and routes run one after the other, as the Go build
// runs those that change something. Responses are written as net/http writes them: the headers of
// the route sorted, then Date, Content-Length or chunks of 2,048 bytes, Connection.
#include "desc.h"
#include "fetch.h"
#include "limit.h"
#include "map.h"
#include "password.h"
#include "record.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"
#include "view.h"
#include "table.h"
#include "wait.h"
#include "jproc.h"
#include "workers.h"

#if defined(__SANITIZE_ADDRESS__)
#define RT_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define RT_ASAN 1
#endif
#endif
#ifdef RT_ASAN
void __sanitizer_start_switch_fiber(void **fake_stack_save, const void *bottom, size_t size);
void __sanitizer_finish_switch_fiber(void *fake_stack_save, const void **bottom_old, size_t *size_old);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
void __asan_handle_no_return(void);
#endif

void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 *map_find(void *m, u64 k);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);
i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
Str *showInt(i64 v);
Str *showFloat(f64 f);
Str *formatFloat(f64 f, i64 fmt, i64 prec);
Str *rt_http_date(void);
Str *rt_errno_text(i64 e);
void flushOut(void);
void rt_write_all(i64 fd, const u8 *p, i64 n);
void rt_gc(void);

// --- try, for the routes ---

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);

// Runs step(x) and returns 0, or the error that it ended with. A function of its own, so that no variable of the caller changes
// between the two returns of rt_try_enter.
static __attribute__((noinline)) Str *tried(void (*step)(void *), void *x) {
    TryFrame f;
    Str *msg = rt_try_enter(&f);
    if (!msg) step(x), rt_try_leave(&f);
    return msg;
}

_Noreturn void rt_unwind(TryFrame *f, Str *msg);
extern TryFrame *rt_try_top, *rt_route_frame; // core.c: fail() keeps the trace of an error that ends a route
extern Str *rt_route_trace;
extern u64 *rt_trace_stop;
extern i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;

// --- table / journal hooks (table.h; zero by default when tables are not linked) ---

void (*rt_data_open)(Str *dir);
void (*rt_data_close)(void);
i64 (*rt_tx_commit)(void);
void (*rt_tx_undo)(void);
bool (*rt_tx_changed)(void);
i64 (*rt_data_sync)(void);
bool (*rt_data_lost)(i64 no);
bool (*rt_data_in_doubt)(void);
i64 (*rt_data_losses)(void);
i64 (*rt_data_fd)(void);
bool (*rt_data_rest)(void);
void (*rt_data_news)(void), (*rt_data_settle)(void);
void (*rt_data_not_mine)(void);
i64 (*rt_tables_wait)(void);
void (*rt_tables_go_on)(i64 held);

// --- system calls ---

#define L (rt_os == 0)
enum { EAGAIN_L = 11, EAGAIN_D = 35, EINTR_ = 4 };
// Every other error of a write ends the connection, ENOBUFS too (macOS has no memory for what is to be sent): there a write
// goes out in parts of 64 KB, and one that fails after the first part does not say so. Trying again could send bytes twice.
static bool again(i64 r) { return r == -(L ? EAGAIN_L : EAGAIN_D); }

static i64 sc(i64 ln, i64 dn, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return sys_call(ln, dn, a, b, c, d, e, f); }
static void sclose(i64 fd) { sc(57, 6, fd, 0, 0, 0, 0, 0); }
static void nonblock(i64 fd) { L ? sc(25, 0, fd, 4, 0x800, 0, 0, 0) : sc(0, 92, fd, 4, 4, 0, 0, 0); }

// --- the routes and everys the compiler gives ---

enum { ROUTE_READS = 1, ROUTE_EVENTS = 2 };

typedef struct Req Req;
typedef struct Answer {
    i64 status;
    Str *kind, *body;
    void *headers; // {str: str} or 0
    i64 wait;      // journal line from tx_commit
    Buf wire;      // for a large body: the memory for head and body as they are sent (attempt)
} Answer;
typedef Answer *(*Bind)(Req *);

// {n, n * {method, path, bind, reads}}: the routes in the order of the program
typedef struct RouteDef {
    Str *method, *path;
    Bind bind;
    i64 reads; // ROUTE_READS: uses request arena; ROUTE_EVENTS: `-> Events`
} RouteDef;
typedef struct Routes {
    i64 n;
    RouteDef r[];
} Routes;

typedef struct EveryDef {
    Str *at;
    f64 (*period)(void);
    void (*run)(void);
} EveryDef;
typedef struct Everys {
    i64 n;
    EveryDef e[];
} Everys;

typedef struct Route {
    RouteDef *d;
    List *parts; // of Str *
    i64 left, skipped, here; // webwork.h: how often a reader could not answer it, one after the other
    i64 lacked, large;        // when a reader had no memory for it; until this moment none is tried
} Route;

static Route *routes;
static i64 nroutes;

static void had_no_room(Route *r) { // webwork.h: too_large. Once can be bad luck, and main would stand still if it had to run all of them
    i64 now = rt_now(), second = 1000000000;
    if (r->lacked && now - r->lacked < second) r->large = now + second;
    r->lacked = now;
}

// --- a request ---

typedef struct Header {
    Str *key, *value; // the key as Go canonicalizes it
} Header;

struct Req {
    Str *method, *uri, *path, *rawpath, *rawquery, *frag;
    i64 major, minor;
    Header *h;
    i64 nh;
    Str *host;
    Str *body;
    bool big, bodyerr, inside, no_query, is_call, force_query;
    List *vars;    // names and values of the {parts} of the path
    List *qkeys, *qvals; // the query string: every key once, with its first value
    void *node;    // the JSON or form body, read once (json.c)
    List *fnames, *files; // of a multipart form: names and the first Upload of each
    u64 req;       // the Request of the program, made once
};

// These compare with a text in quotes: its length is known when they are compiled, and mostly the lengths differ.
#define LIT(text) "" text, sizeof(text) - 1
#define eq_c(a, text) eq_n(a, LIT(text))
#define header(q, key) header_n(q, LIT(key))
#define header_count(q, key) header_count_n(q, LIT(key))
#define header_del(q, key) header_del_n(q, LIT(key))
static inline bool eq_n(Str *a, const char *b, i64 n) { return a->len == n && memcmp(a->p, b, (size_t)n) == 0; }

static Str *header_n(Req *q, const char *key, i64 n) {
    for (i64 i = 0; i < q->nh; i++)
        if (eq_n(q->h[i].key, key, n)) return q->h[i].value;
    return 0;
}

static i64 header_count_n(Req *q, const char *key, i64 n) {
    i64 found = 0;
    for (i64 i = 0; i < q->nh; i++) found += eq_n(q->h[i].key, key, n);
    return found;
}

static void header_del_n(Req *q, const char *key, i64 n) {
    i64 w = 0;
    for (i64 i = 0; i < q->nh; i++)
        if (!eq_n(q->h[i].key, key, n)) q->h[w++] = q->h[i];
    q->nh = w;
}

static bool has_token(Str *v, const char *tok);
static bool go_has(Str *v, const char *tok);

// httpguts.HeaderValuesContainsToken over every Connection line
static bool conn_token(Req *q, const char *tok) {
    for (i64 i = 0; i < q->nh; i++)
        if (eq_c(q->h[i].key, "Connection") && has_token(q->h[i].value, tok)) return true;
    return false;
}

// shouldClose of Go's net/http (r.Close / body.closing)
static bool req_close(Req *q) {
    return q->major < 1 || conn_token(q, "close") || (q->major == 1 && q->minor == 0 && !conn_token(q, "keep-alive"));
}

// Request.wantsClose: Close of readTransfer (every line), or hasToken of the first line
static bool wants_close(Req *q) {
    return req_close(q) || go_has(header(q, "Connection"), "close");
}

// --- text helpers ---

static u8 lower(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

static bool eqfold_mem(const u8 *p, i64 an, const char *b) {
    i64 n = 0;
    while (b[n]) n++;
    if (an != n) return false;
    for (i64 i = 0; i < n; i++)
        if (lower(p[i]) != lower((u8)b[i])) return false;
    return true;
}

#define eqfold(a, text) eqfold_n(a, LIT(text))
static inline bool eqfold_n(Str *a, const char *b, i64 n) { return a->len == n && eqfold_mem(a->p, n, b); }

// httpguts.headerValueContainsToken for a comma-separated list
static bool has_token(Str *v, const char *tok) {
    if (!v) return false;
    i64 i = 0;
    while (i <= v->len) {
        i64 j = i;
        while (j < v->len && v->p[j] != ',') j++;
        i64 a = i, b = j;
        while (a < b && (v->p[a] == ' ' || v->p[a] == '\t')) a++;
        while (b > a && (v->p[b - 1] == ' ' || v->p[b - 1] == '\t')) b--;
        if (eqfold_mem(v->p + a, b - a, tok)) return true;
        i = j + 1;
    }
    return false;
}

// hasToken of net/http: token with space, comma or tab boundaries, ASCII case-insensitive
static bool go_has(Str *v, const char *tok) {
    if (!v) return false;
    i64 n = 0;
    while (tok[n]) n++;
    for (i64 sp = 0; sp + n <= v->len; sp++) {
        if (sp > 0 && v->p[sp - 1] != ' ' && v->p[sp - 1] != ',' && v->p[sp - 1] != '\t') continue;
        if (sp + n != v->len && v->p[sp + n] != ' ' && v->p[sp + n] != ',' && v->p[sp + n] != '\t') continue;
        bool eq = true;
        for (i64 i = 0; i < n && eq; i++) eq = lower(v->p[sp + i]) == lower((u8)tok[i]);
        if (eq) return true;
    }
    return false;
}

// The characters of a token: of a method and of the name of a header.
enum { T_OTHER = 1, T_SMALL = 2, T_CAPITAL = 4 };
static const u8 tchar[256] = {
    ['a' ... 'z'] = T_SMALL, ['A' ... 'Z'] = T_CAPITAL, ['0' ... '9'] = T_OTHER, ['!'] = T_OTHER, ['#' ... '\''] = T_OTHER, ['*'] = T_OTHER,
    ['+'] = T_OTHER, ['-'] = T_OTHER, ['.'] = T_OTHER, ['^' ... '`'] = T_OTHER, ['|'] = T_OTHER, ['~'] = T_OTHER,
};
static bool is_tchar(u8 c) { return tchar[c]; }

// The place of the first line feed in p[i, n), or n: eight bytes at a time.
static i64 line_end(const u8 *p, i64 i, i64 n) {
    for (; i + 8 <= n; i += 8) {
        u64 w;
        __builtin_memcpy(&w, p + i, 8);
        w ^= 0x0A0A0A0A0A0A0A0AULL;
        w = (w - 0x0101010101010101ULL) & ~w & 0x8080808080808080ULL;
        if (w) return i + (__builtin_ctzll(w) >> 3);
    }
    while (i < n && p[i] != '\n') i++;
    return i;
}

static bool token(Str *s) {
    if (s->len == 0) return false;
    for (i64 i = 0; i < s->len; i++)
        if (!is_tchar(s->p[i])) return false;
    return true;
}

// textproto.CanonicalMIMEHeaderKey
static Str *titled(const u8 *p, i64 n) {
    u8 *b;
    Str *r = str_buf(n, &b);
    bool up = true;
    for (i64 i = 0; i < n; i++) {
        u8 c = p[i];
        if (up && c >= 'a' && c <= 'z') c -= 32;
        else if (!up && c >= 'A' && c <= 'Z') c += 32;
        b[i] = c;
        up = c == '-';
    }
    return r;
}

static Str *canonical(Str *k) {
    bool same = true, up = true;
    for (i64 i = 0; i < k->len; i++) {
        u8 t = tchar[k->p[i]];
        if (!t) return k;
        if (t & (up ? T_SMALL : T_CAPITAL)) same = false;
        up = k->p[i] == '-';
    }
    return same ? k : titled(k->p, k->len);
}

static i64 hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    c = lower(c);
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

// url.PathUnescape (plus: false) or url.QueryUnescape (plus: true); 0 on a bad escape
static Str *unescape(Str *s, bool plus) {
    bool plain = true;
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c == '%' || (plus && c == '+')) { plain = false; break; }
    }
    if (plain) return s;
    u8 *b;
    Str *r = str_buf(s->len, &b);
    i64 n = 0;
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c == '%') {
            if (i + 2 >= s->len || hexval(s->p[i + 1]) < 0 || hexval(s->p[i + 2]) < 0) return 0;
            c = (u8)(hexval(s->p[i + 1]) * 16 + hexval(s->p[i + 2]));
            i += 2;
        } else if (c == '+' && plus) {
            c = ' ';
        }
        b[n++] = c;
    }
    r->len = n;
    return r;
}

static bool valid_utf8(Str *s) {
    for (i64 i = 0; i < s->len;) {
        u8 c = s->p[i];
        if (c < 0x80) {
            i++;
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        if (!need || i + need > s->len) return false;
        u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
        if (s->p[i + 1] < lo || s->p[i + 1] > hi) return false;
        for (i64 k = 2; k < need; k++)
            if (s->p[i + k] < 0x80 || s->p[i + k] > 0xBF) return false;
        i += need;
    }
    return true;
}

static List *split(Str *s, u8 sep) {
    List *l = list_new(0, 8, SCAN);
    i64 a = 0;
    for (i64 i = 0; i <= s->len; i++)
        if (i == s->len || s->p[i] == sep) {
            list_push(l, (u64)str_new(s->p + a, i - a));
            a = i + 1;
        }
    return l;
}

static Str *item(List *l, i64 i) { return ((Str **)l->data)[i]; }

// The place of key among the n that were numbered so far, or -1 if it is new and gets the number n. The first few are
// compared, then a map finds them.
typedef struct Keys {
    List *l;
    void *at;
} Keys;

static i64 key_place(Keys *ks, Str *key) {
    static const Desc sd = {K_STR, 0};
    List *l = ks->l;
    if (l->len < 16) {
        for (i64 j = 0; j < l->len; j++)
            if (strEq(item(l, j), key)) return j;
    } else {
        if (!ks->at) {
            ks->at = map_new((Desc *)&sd, SCAN, ATOMIC);
            for (i64 j = 0; j < l->len; j++) map_set(ks->at, (u64)item(l, j), (u64)j);
        }
        u64 *f = map_find(ks->at, (u64)key);
        if (f) return (i64)*f;
        map_set(ks->at, (u64)key, (u64)l->len);
    }
    list_push(l, (u64)key);
    return -1;
}

static bool too_many_params(Str *s) { // net/url reads at most 10,000
    i64 n = 1;
    for (i64 i = 0; i < s->len; i++) n += s->p[i] == '&';
    return n > 10000;
}

// url.ParseQuery: false on an error (a bad escape or a semicolon in a key)
static bool parse_query(Req *q) {
    if (q->rawquery->len == 0) {
        q->qkeys = 0, q->qvals = 0;
        return true;
    }
    q->qkeys = list_new(0, 8, SCAN), q->qvals = list_new(0, 8, SCAN);
    if (too_many_params(q->rawquery)) return false;
    bool ok = true;
    Keys ks = {q->qkeys, 0};
    List *parts = split(q->rawquery, '&');
    for (i64 i = 0; i < parts->len; i++) {
        Str *kv = item(parts, i);
        if (kv->len == 0) continue;
        i64 eq = 0;
        while (eq < kv->len && kv->p[eq] != '=') eq++;
        Str *k = str_new(kv->p, eq), *v = eq < kv->len ? str_new(kv->p + eq + 1, kv->len - eq - 1) : S("");
        bool semi = false; // url.ParseQuery refuses a semicolon anywhere in key=value
        for (i64 j = 0; j < kv->len; j++) semi = semi || kv->p[j] == ';';
        if (semi) {
            ok = false;
            continue;
        }
        Str *ku = unescape(k, true), *vu = unescape(v, true);
        if (!ku || !vu) {
            ok = false;
            continue;
        }
        if (key_place(&ks, ku) < 0) list_push(q->qvals, (u64)vu);
    }
    return ok;
}

// --- failing with a status ---

_Noreturn void failStatus(i64 status, Str *msg) {
    rt_fail_status = status, rt_fail_has = 1;
    fail(msg);
}

static Str *quote_json(Str *s) {
    Str *json_write(Desc *d, u64 v, i64 indent);
    static const Desc sd = {K_STR, 0};
    return json_write((Desc *)&sd, (u64)s, 0);
}

static Answer *json_error(i64 status, Str *msg) {
    Answer *a = rt_alloc(sizeof(Answer), SCAN);
    a->status = status, a->kind = S("application/json");
    a->body = rt_cat(rt_cat(S("{\"error\": "), quote_json(msg)), S("}"));
    return a;
}

Answer *web_answer(i64 status, Str *kind, Str *body, void *headers) {
    Answer *a = rt_alloc(sizeof(Answer), SCAN);
    a->status = status, a->kind = kind, a->body = body, a->headers = headers;
    return a;
}

static Str *escaped_path(Str *raw, Str *path);

// --- what the code of a route asks (the bind functions of the compiler) ---

void web_check_size(Req *q) {
    if (q->big) failStatus(413, S("the body is too large"));
}

void web_check_query(Req *q) {
    if (q->no_query) failStatus(400, S("bad query string"));
}

Str *web_body(Req *q) {
    web_check_size(q);
    return q->body;
}

void web_inside(Req *q, i64 on) { q->inside = on != 0; }

static Str *var(Req *q, Str *name) {
    if (q->vars)
        for (i64 i = 0; i < q->vars->len; i += 2)
            if (strEq(item(q->vars, i), name)) return item(q->vars, i + 1);
    return S("");
}

Str *web_path_str(Req *q, Str *name) { return var(q, name); }

#define MAX_SAFE (((i64)1 << 53) - 1)

static bool atoi64(Str *s, i64 *out) { // strconv.Atoi
    i64 i = 0;
    bool neg = false;
    if (s->len && (s->p[0] == '+' || s->p[0] == '-')) neg = s->p[0] == '-', i = 1;
    if (i == s->len) return false;
    u64 v = 0;
    for (; i < s->len; i++) {
        u8 c = s->p[i];
        if (c < '0' || c > '9' || v > ((u64)1 << 63) / 10) return false;
        v = v * 10 + (c - '0');
        if (v > ((u64)1 << 63)) return false;
    }
    if (!neg && v == ((u64)1 << 63)) return false;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return true;
}

i64 web_path_int(Req *q, Str *name) {
    Str *s = var(q, name);
    i64 n;
    if (!atoi64(s, &n) || !strEq(showInt(n), s) || n > MAX_SAFE || n < -MAX_SAFE) failStatus(404, S("not found"));
    return n;
}

// q.param: the first value of a query parameter, or 0
Str *web_param(Req *q, Str *name) {
    web_check_query(q);
    if (q->qkeys)
        for (i64 i = 0; i < q->qkeys->len; i++)
            if (strEq(item(q->qkeys, i), name)) {
                Str *v = item(q->qvals, i);
                if (!valid_utf8(v)) failStatus(400, rt_cat(name, S(" is not valid text")));
                return v;
            }
    return 0;
}

i64 web_query_int(Str *name, Str *s) {
    i64 n;
    if (!atoi64(s, &n) || (s->len && s->p[0] == '+') || n > MAX_SAFE || n < -MAX_SAFE) failStatus(400, rt_cat(name, S(" must be an int")));
    return n;
}

u64 web_query_float(Str *name, Str *s) {
    f64 f;
    Str *t = str_strip(s);
    bool bad = rt_parse_float(t->p, t->len, &f) == 2 || t->len != s->len;
    for (i64 i = 0; i < t->len; i++)
        if (t->p[i] == '_' || t->p[i] == 'x' || t->p[i] == 'X' || t->p[i] == 'p' || t->p[i] == 'P') bad = true;
    if (bad || f != f || f - f != f - f) failStatus(400, rt_cat(name, S(" must be a number")));
    return float_bits(f);
}

i64 web_query_bool(Str *name, Str *s) {
    if (s->len == 4 && memcmp(s->p, "true", 4) == 0) return 1;
    if (s->len == 5 && memcmp(s->p, "false", 5) == 0) return 0;
    failStatus(400, rt_cat(name, S(" must be true or false")));
}

_Noreturn void web_missing_param(Str *name) { failStatus(400, rt_cat(name, S(" is missing"))); }
_Noreturn void web_bad_param(Str *name, Str *m) { failStatus(400, rt_cat(rt_cat(name, S(" ")), m)); }

Str *media_type_of(Str *v, Str **boundary); // form.c
bool multipart_form(Str *body, Str *boundary, i64 maxMemory, List *keys, List *vals, List *fnames, List *files);

// mime.ParseMediaType of the Content-Type: the media type, or "" when there is none or it is broken
static Str *media_type(Req *q, Str **boundary) {
    Str *ct = header(q, "Content-Type"), *b;
    Str *mt = media_type_of(ct ? ct : S(""), &b);
    if (boundary) *boundary = b;
    return mt;
}

bool valid_utf8_str(Str *s) { return valid_utf8(s); }

// json.c
void *json_request(Str *body, bool form, List *keys, List *values);
void *json_object(void *n);
void *json_field(void *n, Str *name);

// a field of the form that is not a file, other than an empty text (a file field left empty is sent
// so); the first two words of a JNode of json.c are its kind and its text
static bool json_field_is_value(void *n, Str *name) {
    struct {
        i64 kind;
        Str *text;
    } *c = json_field(n, name);
    return c && !(c->kind == '"' && c->text->len == 0);
}

// q.form for application/x-www-form-urlencoded: keys in the order they were sent, with all their values
static void *form(Req *q) {
    Str *boundary;
    Str *mt = media_type(q, &boundary);
    if (strEq(mt, S("multipart/form-data"))) { // values by sorted key, and the first file of each name
        List *keys = list_new(0, 8, SCAN), *vals = list_new(0, 8, SCAN);
        q->fnames = list_new(0, 8, SCAN), q->files = list_new(0, 8, SCAN);
        if (!multipart_form(q->body, boundary, q->body->len + (1 << 20), keys, vals, q->fnames, q->files)) failStatus(400, S("the form could not be read"));
        for (i64 j = 0; j < keys->len; j++) {
            List *vs = ((List **)vals->data)[j];
            for (i64 i = 0; i < vs->len; i++)
                if (!valid_utf8(item(vs, i))) failStatus(400, rt_cat(item(keys, j), S(" is not valid text")));
        }
        return json_request(0, true, keys, vals);
    }
    if (!strEq(mt, S("application/x-www-form-urlencoded"))) return 0;
    if (!valid_utf8(q->body)) failStatus(400, S("the body is not valid UTF-8"));
    List *keys = list_new(0, 8, SCAN), *vals = list_new(0, 8, SCAN); // vals: a list of values per key
    if (too_many_params(q->body)) failStatus(400, S("the form could not be read"));
    List *parts = split(q->body, '&');
    bool bad = false;
    Keys ks = {keys, 0};
    for (i64 i = 0; i < parts->len; i++) {
        Str *kv = item(parts, i);
        if (kv->len == 0) continue;
        i64 eq = 0;
        while (eq < kv->len && kv->p[eq] != '=') eq++;
        Str *k = str_new(kv->p, eq), *v = eq < kv->len ? str_new(kv->p + eq + 1, kv->len - eq - 1) : S("");
        for (i64 j = 0; j < kv->len; j++) bad = bad || kv->p[j] == ';';
        Str *ku = unescape(k, true), *vu = unescape(v, true);
        if (!ku || !vu) {
            bad = true;
            continue;
        }
        if (ku->len == 0) continue;
        i64 j = key_place(&ks, ku);
        if (j < 0) j = vals->len, list_push(vals, (u64)list_new(0, 8, SCAN));
        list_push(((List **)vals->data)[j], (u64)vu);
    }
    if (bad) failStatus(400, S("the form could not be read"));
    for (i64 j = 0; j < keys->len; j++) {
        List *vs = ((List **)vals->data)[j];
        for (i64 i = 0; i < vs->len; i++)
            if (!valid_utf8(item(vs, i))) failStatus(400, rt_cat(item(keys, j), S(" is not valid text")));
    }
    return json_request(0, true, keys, vals);
}

void *web_json(Req *q) {
    web_check_size(q);
    if (!q->node) {
        void *f = form(q);
        if (f) return q->node = f;
        Str *t = str_strip(q->body);
        if (t->len == 0) return q->node = json_request(0, false, 0, 0);
        if (!valid_utf8(q->body)) failStatus(400, S("the body is not valid UTF-8"));
        q->node = json_request(q->body, false, 0, 0);
    }
    return q->node;
}

void *web_object(Req *q) { return json_object(web_json(q)); }

// q.upload(name, optional): the Upload {filename, type, data} of a file of a multipart form, or 0
u64 web_upload(Req *q, Str *name, i64 optional) {
    web_check_size(q);
    if (!strEq(media_type(q, 0), S("multipart/form-data"))) {
        if (optional) return 0;
        failStatus(400, rt_cat(name, S(" must be sent as multipart/form-data")));
    }
    void *n = web_json(q);
    for (i64 i = 0; i < q->fnames->len; i++)
        if (strEq(item(q->fnames, i), name)) return ((u64 *)q->files->data)[i];
    if (json_field_is_value(n, name)) failStatus(400, rt_cat(name, S(" must be a file")));
    if (!optional) failStatus(400, rt_cat(name, S(" is missing")));
    return 0;
}

_Noreturn void web_missing_form_param(Str *name) {
    failStatus(400, rt_cat(name, rt_cat(S(" is missing in the query string (a field of the form is read with `"), rt_cat(name, S(": T = body`)")))));
}

// q.request(): the Request of the program {method, path, url, headers, query, body}
u64 web_request(Req *q, Desc *sd) {
    if (!q->req) {
        void *h = map_new(sd, SCAN, SCAN), *v = map_new(sd, SCAN, SCAN);
        for (i64 i = 0; i < q->nh; i++) {
            Str *k = q->h[i].key;
            if (eqfold(k, "host")) continue;
            u8 *p;
            Str *lk = str_buf(k->len, &p);
            for (i64 j = 0; j < k->len; j++) p[j] = lower(k->p[j]);
            u64 *old = map_find(h, (u64)lk);
            map_set(h, (u64)lk, (u64)(old ? rt_cat(rt_cat((Str *)*old, S(", ")), q->h[i].value) : q->h[i].value));
        }
        map_set(h, (u64)S("host"), (u64)q->host);
        if (q->qkeys)
            for (i64 i = 0; i < q->qkeys->len; i++) map_set(v, (u64)item(q->qkeys, i), (u64)item(q->qvals, i));
        u64 *r = rt_alloc(6 * 8, SCAN);
        Str *url = escaped_path(q->rawpath, q->path);
        if (q->is_call) url = rt_cat(S("http://localhost"), url);
        if (q->force_query || q->rawquery->len) url = rt_cat(rt_cat(url, S("?")), q->rawquery);
        if (q->frag) url = rt_cat(rt_cat(url, S("#")), q->frag);
        r[0] = (u64)q->method, r[1] = (u64)q->path, r[2] = (u64)url, r[3] = (u64)h, r[4] = (u64)v, r[5] = (u64)q->body;
        q->req = (u64)r;
    }
    return q->req;
}

// --- finding the route ---

static Answer *plain_500; // made at the start, for when there is no memory for another answer

static void prepare_routes(Routes *rs) {
    if (!plain_500) plain_500 = json_error(500, S("internal error"));
    nroutes = rs->n;
    routes = rt_alloc(sizeof(Route) * (nroutes + 1), SCAN);
    for (i64 i = 0; i < nroutes; i++) {
        Str *p = rs->r[i].path;
        routes[i].d = &rs->r[i];
        routes[i].parts = split(p->len && p->p[0] == '/' ? str_new(p->p + 1, p->len - 1) : p, '/');
    }
}

// May a program use the value of a path parameter as the name of a file? Not with a part `..`, a `\\`, a NUL or a `/` at the
// start: such a path belongs to no route. Other slashes may stand in it, as in /wiki/AC%2FDC.
static bool path_value_ok(Str *u) {
    for (i64 i = 0, part = 0; i <= u->len; i++) {
        if (i < u->len && u->p[i] != '/') {
            if (u->p[i] == '\\' || u->p[i] == 0) return false;
            continue;
        }
        if (i - part == 2 && u->p[part] == '.' && u->p[part + 1] == '.') return false;
        if (i == 0) return false;
        part = i + 1;
    }
    return true;
}

static bool is_param(Route *r, i64 j) {
    Str *pat = item(r->parts, j);
    return pat->len && pat->p[0] == '{';
}

// Do the parts of the path fit the route? A part that is no valid escaping is 0.
static bool fits(Route *r, List *parts) {
    if (r->parts->len != parts->len) return false;
    for (i64 j = 0; j < parts->len; j++) {
        Str *u = item(parts, j);
        if (!u) return false;
        if (is_param(r, j) ? u->len == 0 || !valid_utf8(u) || !path_value_ok(u) : !strEq(u, item(r->parts, j))) return false;
    }
    return true;
}

// The route for the path and the method; of two the one with a fixed part where the other has a {name}, from the left. Without
// one: the methods that the path does have, or 0.
static Route *find_route(Req *q, List **allow) {
    Str *p = q->rawpath;
    List *parts = split(p->len && p->p[0] == '/' ? str_new(p->p + 1, p->len - 1) : p, '/');
    i64 np = parts->len;
    for (i64 j = 0; j < np; j++) ((Str **)parts->data)[j] = unescape(item(parts, j), false);
    Route *best = 0;
    *allow = 0;
    bool q_is_head = eq_c(q->method, "HEAD");
    for (i64 i = 0; i < nroutes; i++) {
        Route *r = &routes[i];
        if (!fits(r, parts) || !(strEq(r->d->method, q->method) || (q_is_head && eqfold(r->d->method, "GET")))) continue;
        bool better = !best;
        for (i64 j = 0; j < np && !better; j++) {
            bool a = is_param(r, j), b = is_param(best, j);
            if (a && !b) break;
            better = b && !a;
        }
        if (better) best = r;
    }
    if (best) {
        for (i64 j = 0; j < np; j++) {
            if (!is_param(best, j)) continue;
            Str *pat = item(best->parts, j);
            if (!q->vars) q->vars = list_new(0, 8, SCAN);
            list_push(q->vars, (u64)str_new(pat->p + 1, pat->len - 2));
            list_push(q->vars, (u64)item(parts, j));
        }
        return best;
    }
    for (i64 i = 0; i < nroutes; i++) {
        Str *m = routes[i].d->method;
        if (!fits(&routes[i], parts)) continue;
        if (!*allow) *allow = list_new(0, 8, SCAN);
        bool have = false;
        for (i64 k = 0; k < (*allow)->len; k++) have = have || strEq(item(*allow, k), m);
        if (have) continue;
        list_push(*allow, (u64)m);
        if (eqfold(m, "GET")) list_push(*allow, (u64)S("HEAD"));
    }
    return 0;
}

// --- connections, response queue, coroutines, every, events ---

typedef struct Coro Coro;
typedef struct RespQ RespQ;
typedef struct EveryState EveryState;

enum { MAX_HEADER = (1 << 20) + 4096, MAX_LINES = 500, CHUNK_OUT = 2048 }; // MAX_LINES: MaxHeaderValueCount of net/http
enum { OUT_MAX = 1 << 20 }; // with more than this to be written, a connection is not read
enum { CORO_STACK_SIZE = 4 << 20, CORO_GUARD = 1 << 16, CORO_RESERVE = 1 << 20, CORO_KEEP = 64 << 10, CORO_POOL_MAX = 64 };
enum { CORO_COUNTS = 16 << 10 }; // what a stack counts for in the limit for memory: a route that waits has touched so much of it
static i64 stacks; // that there are
enum { TAG_LISTEN = 1, TAG_WAIT = 2, TAG_SIG = 3, TAG_DATA = 5, TAG_PEER = 7, TAG_BELL = 9 };
enum { CORO_ROUTE = 0, CORO_EVERY = 1 };

struct RespQ {
    RespQ *next;
    bool is_raw;
    Answer *a;
    i64 wait;
    i64 arena;
    bool head, http10, keep10;
    Str *raw;
    i64 size; // bytes, for Conn.queued
    bool close, waitclose, waits;
    struct Conn *conn; // respond_queued
    i64 rec;           // record.c: the run that gave the answer
};

typedef struct Conn {
    i64 fd;
    i64 idx;     // index in conns[] (-1 when closed)
    u64 gen;     // monotonic connection generation ID
    bool closed; // true after conn_close_ptr
    bool poll_r, poll_w;
    Buf in;      // bytes read and not yet used
    i64 at;      // where the next request starts in in
    Buf out;     // to be written
    i64 sent;    // of out
    bool closing;   // close once out is written (and qhead is empty)
    bool stop_read; // a queued response will close: parse/read no more requests
    bool eof;    // the client will send nothing more
    i64 deadline; // seconds: of the request that is being read, or of idleness
    bool reading; // a request has begun
    bool cont;   // 100 Continue was sent for the request being read
    i64 served;  // requests answered
    i64 rec;     // record.c: the run whose answer is given next (respond_flags, queue_answer), or 0
    i64 t0;      // when the request being read began (0: none yet), for net/http's read timeouts
    i64 idle_at; // when the last answer was made
    i64 due;     // when the client has to have taken what is written, or 0 if it does not have to be waited for
    i64 paid;    // bytes that it took and that have not moved due yet
    bool body_wait; // the head has come, the body not yet
    bool isch_wait; // body_wait for a chunked body
    i64 body_need; // bytes remaining for the current body (CL: exact, chunked: hint)
    i64 scanned, nl_from, hl, hj; // how far the head of the request being read has been looked at
    bool line_seen; // and its first line was good
    struct Body *body; // the chunked body that is being read; what has come of it is not in in any more
    i64 body_at, body_limit; // the length of its head, how many bytes of it are kept
    bool last_post; // the last request was a POST (net/http's lastMethod)
    i64 drain;   // bytes of a body still to be read away before the connection is closed
    bool chd;    // a chunked body is read away
    i64 hold_at; // where the answer that waits for it begins in out
    i64 ch_excess; // Body.excess of a chunked body read away
    i64 ch_left, ch_budget; // a chunked body read away: bytes left of its chunk (-1, -2 as Body.left), of the 100 MB
    bool hold;   // the answer waits until they are
    bool waitclose; // closeWriteAndWait of net/http: the writing side is shut, the socket closed 500 ms later
    i64 linger;  // the time in ms to close it, while it waits so (unread, out of the loop of events)
    bool pending_work; // deferred pipelined work to kick on next loop turn
    Coro *active; // active/suspended route coroutine for this connection, or 0
    RespQ *qhead, *qtail; // per-connection FIFO response queue for data_sync
    i64 queued; // bytes in it
    i64 kept, *kept_in; // count_in: the memory of what it has sent, and where that is counted
    i64 whole;          // the body of the request whose route waits
    i64 pass;           // the next request is for another process, from 1 on (webwork.h)
    bool must;          // it is for main and nobody else
    bool no_room;       // because a reader had no memory for the route
} Conn;

typedef struct WaitSlot {
    Coro *coro;
    i64 fd;
    i64 added; // Linux: 0/1; macOS: WAIT_READ | WAIT_WRITE bitmask
    bool active;
} WaitSlot;

struct EveryState {
    EveryDef *d;
    i64 period_ns;
    i64 next_ns;
    i64 started_ns;
    Coro *active;
};

struct Coro {
    Coro *prev, *next;
    u8 *stack;
    u64 made; // bytes of the blocks that it made itself
    RtStack gc_stack;
#ifdef RT_ASAN
    void *asan_fake;
#endif
    // Per-route saved runtime globals (per wait.h contract):
    TryFrame *try_top;
    TryFrame *route_frame;
    Str *route_trace;
    u64 *trace_stop;
    i64 fail_status, fail_has, caught_status, caught_has;
    u64 stack_limit;
    u8 *stack_lo, *stack_hi;
    i64 arena;
    bool arena_on;
    bool in_route;
    int who; // for rt_gc_for; 0 is RT_PROGRAM, as an `every` is
    // Target:
    i64 kind; // CORO_ROUTE or CORO_EVERY
    bool done;
    bool suspended; // true if this coroutine ever yielded
    bool stack_dirty; // true if stack overflowed or yielded below CORO_KEEP
    // Route fields:
    Conn *conn;
    u64 conn_gen;
    Route *route;
    Req *req;
    bool req_close, req_waits;
    bool req_head, req_http10, req_keep10;
    bool is_events;
    bool stream_begun;
    bool stream_ended;
    bool stream_500;
    bool write_err;
    bool client_gone;
    bool in_call;
    Buf call_stream;
    i64 call_steps;
    // Every fields:
    EveryState *every;
    // Wait state:
    bool waiting;
    bool wait_sync;
    bool wait_write;
    bool wake_now;
    bool cancel_now;
    Str *cancel_why;
    i64 wait_res;
    FdWait *wait_w;
    i64 wait_n, wait_nu;
    i64 until_ns;
    i64 sync_seq;
    bool sync_lost;
    PwRun run, *pw_run; // what the runs of the route have hashed (password.h)
    bool left;          // the run has been thrown away for a hash
    bool not_here;      // or because only main can do it
    bool no_room;       // or because there was no memory for it here
    bool seen;          // rt_seen
    Coro *hash_next;    // in the queue of those that wait for a hash
    i64 losses; // rt_data_losses() when the run began: data_gone
    bool sync_fetch; // waits in fetch: for the disk alone, not until its connection has sent the earlier answers
    WaitSlot slots[WAIT_MAX];
    i64 rec, rec_now; // record.c: the number of the run; rec_run when it goes on
};

typedef struct LoopSaved {
    TryFrame *try_top, *route_frame;
    Str *route_trace;
    u64 *trace_stop;
    i64 fail_status, fail_has, caught_status, caught_has;
    u64 stack_limit;
    u8 *stack_lo, *stack_hi;
    i64 arena;
    bool arena_on, in_route, seen;
    PwRun *pw_run;
} LoopSaved;

bool rt_in_route; // true while a route runs (checked by files.c)

static Conn **conns;
static i64 nconns, capconns;
static u64 conn_gen_seq;
static i64 listen_fd = -1, poll_fd = -1, sig_fd = -1;
static i64 max_body;
static bool shutting, stop_expired;
static i64 last_synced;
static EveryState *everys_st;
static i64 neverys;
typedef struct PoolStack {
    u8 *base;
    bool clean; // true if [base + CORO_GUARD, base + CORO_STACK_SIZE - CORO_KEEP) is MADV_DONTNEED'd
} PoolStack;

static PoolStack stack_pool[CORO_POOL_MAX];
static i64 pool_n;
static u64 stack_give_n;
static RtStack main_gc_stack;
static LoopSaved loop_saved;
static Coro *coro_all, *coro_cur;
static i64 ncoros;
#ifdef RT_ASAN
static const void *main_asan_bottom;
static size_t main_asan_size;
static void *main_asan_fake;
#endif

// The clock of the time limits: it goes on when somebody sets the time of day. Never 0, which means "none" in a Conn.
static i64 now_s(void) { return rt_now() / 1000000000 + 1; }
static i64 now_ms(void) { return rt_now() / 1000000; }

// Some connection may have an answer that waits (qhead), work for the next turn (pending_work) or a time to close (linger).
// Only then the loop looks through all connections; without it every request would pay for each client that is idle.
// Whoever sets one of the three sets this too; web_serve takes it back when it finds none.
static bool conns_wait;

static bool conn_alive(Conn *c, u64 gen) { return c && !c->closed && c->gen == gen; }

// a struct kevent of macOS: ident, filter | flags << 16, data, udata
static void kev_u(i64 *e, i64 fd, i64 filter, i64 flags, u64 udata) {
    e[0] = fd, e[1] = (i64)((u64)(u16)filter | (u64)flags << 16), e[2] = 0, e[3] = (i64)udata;
}

static void kev(i64 *e, i64 fd, i64 filter, i64 flags) { kev_u(e, fd, filter, flags, 0); }

// Watches a connection for reading and/or writing.
static void unpoll(Conn *c) {
    if (L) sc(21, 0, poll_fd, 2, c->fd, 0, 0, 0); // EPOLL_CTL_DEL
    else {
        i64 e[8];
        kev(e, c->fd, -1, 2), kev(e + 4, c->fd, -2, 2); // EV_DELETE
        sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
    }
}

static void poll_conn(Conn *c, bool read, bool write, bool add) {
    if (c->closed || c->fd < 0) return;
    if (!add && c->poll_r == read && c->poll_w == write) return;
    c->poll_r = read, c->poll_w = write;
    if (L) {
        EpollEvent ev = {(u32)((read ? (1 | 0x2000) : 0) | (write ? 4 : 0)), (u64)c};
        sc(21, 0, poll_fd, add ? 1 : 3, c->fd, (i64)&ev, 0, 0);
    } else {
        i64 e[8];
        kev_u(e, c->fd, -1, read ? (1 | 4) : (1 | 8), (u64)c);      // EVFILT_READ, EV_ADD + ENABLE/DISABLE
        kev_u(e + 4, c->fd, -2, write ? (1 | 4) : (1 | 8), (u64)c); // EVFILT_WRITE, EV_ADD + ENABLE/DISABLE
        sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
    }
}

// Out of the loop of events. Linux reports a connection that is gone for good again and again, whatever poll_conn asks for.
static void unpoll(Conn *c);
static void poll_none(Conn *c) {
    if (L) unpoll(c), c->poll_r = c->poll_w = false;
    else poll_conn(c, false, false, false);
}

static void count_in(Conn *c);
static void work(Conn *c);

static void conn_close_ptr(Conn *c) {
    if (!c || c->closed) return;
    c->closed = true;
    for (RespQ *q = c->qhead; q; q = q->next)
        if (!q->is_raw && q->arena >= 0) rt_arena_end(q->arena);
    c->qhead = c->qtail = 0, c->queued = 0;
    if (c->active) {
        if (c->active->is_events) c->active->write_err = true, c->active->client_gone = true, c->active->wake_now = true;
        c->active = 0;
    }
    if (c->fd >= 0) {
        sclose(c->fd);
        c->fd = -1;
    }
    c->in = (Buf){0}, c->at = 0, c->body = 0;
    count_in(c);
    c->out = (Buf){0}, c->sent = 0;
    i64 i = c->idx;
    if (i >= 0 && i < nconns && conns[i] == c) {
        conns[i] = conns[--nconns];
        if (i < nconns) conns[i]->idx = i;
    }
    c->idx = -1;
}

// A client may send many requests without a wait for the answers. When a turn of the loop has lasted so long, each connection gets
// one request served in it and no more, or everybody else would wait until all of them are done.
enum { TURN = 10000000 };
static i64 turn; // when this one began, or when its changes were on the disk, in nanoseconds
static bool turn_over(void) { return rt_now() - turn > TURN; }

// The client leaves too much unread: until it has taken that, it is not read and gets no more answers.
static bool full(Conn *c) { return c->out.n - c->sent + c->queued > OUT_MAX; }

// There is something to do for work: the next request, or the rest or the early end of a body that is read away.
static bool ready(Conn *c) {
    if (c->closed || c->active || c->qhead) return false;
    return c->drain ? c->eof || c->in.n > c->at : c->in.n > c->at && !c->closing && !c->stop_read;
}

static void out_add(Conn *c, Str *s) { buf_add(&c->out, s->p, s->len); }

static void queue_raw(Conn *c, Str *s, bool close, bool waitclose) {
    if (!c->qhead) {
        bool was = rt_arena_on;
        rt_arena_on = false;
        out_add(c, s);
        rt_arena_on = was;
        if (waitclose) c->waitclose = true;
        if (close) c->closing = true;
        return;
    }
    bool was = rt_arena_on;
    rt_arena_on = false;
    RespQ *item = rt_alloc(sizeof(RespQ), SCAN);
    item->is_raw = true;
    item->raw = s;
    item->size = s->len, c->queued += s->len;
    item->arena = -1;
    item->close = close;
    item->waitclose = waitclose;
    if (c->qtail) c->qtail->next = item;
    else c->qhead = item, conns_wait = true;
    c->qtail = item;
    if (close) c->stop_read = true;
    rt_arena_on = was;
}

static void queue_answer(Conn *c, Answer *a, i64 wait, i64 arena, bool head, bool http10, bool keep10, bool close, bool waitclose, bool waits) {
    bool was = rt_arena_on;
    rt_arena_on = false;
    RespQ *item = rt_alloc(sizeof(RespQ), SCAN);
    item->is_raw = false;
    item->a = a;
    item->rec = c->rec, c->rec = 0;
    item->size = a->body->len + 512, c->queued += item->size;
    item->wait = wait;
    item->arena = arena;
    item->head = head;
    item->http10 = http10;
    item->keep10 = keep10;
    item->close = close;
    item->waitclose = waitclose;
    item->waits = waits;
    if (c->qtail) c->qtail->next = item;
    else c->qhead = item, conns_wait = true;
    c->qtail = item;
    if (close || (http10 && !keep10)) c->stop_read = true;
    rt_arena_on = was;
}

static void stack_trim(u8 *s) {
    sc(233, 75, (i64)(s + CORO_GUARD), (i64)(CORO_STACK_SIZE - CORO_GUARD - CORO_KEEP), 4, 0, 0, 0); // MADV_DONTNEED
}

static void stack_pool_trim_idle(void) {
    for (i64 i = 0; i < pool_n; i++)
        if (!stack_pool[i].clean) stack_trim(stack_pool[i].base), stack_pool[i].clean = true;
}

static u8 *stack_take(void) {
    if (pool_n > 0) {
        u8 *old = stack_pool[--pool_n].base;
        stack_pool[pool_n].base = 0; // when this one goes, a large block may get its place, and the address would keep it
        return old;
    }
    u8 *s = sys_mmap(CORO_STACK_SIZE);
    if (!s) failc("out of memory");
    sc(226, 74, (i64)s, CORO_GUARD, 0, 0, 0, 0); // mprotect(PROT_NONE) guard
    rt_held += CORO_COUNTS, stacks++;
    return s;
}

static void stack_unmap(u8 *s) {
#ifdef ZEPTO_RUNTIME_TESTS
    for (i64 i = 0; i < CORO_POOL_MAX; i++)
        if (stack_pool[i].base == s) failc("the pool still has the address of a stack that goes");
#endif
    sys_munmap(s, CORO_STACK_SIZE);
    rt_held -= CORO_COUNTS, stacks--;
}

static void stack_give(u8 *s, bool dirty, bool much) {
    if (!s) return;
#ifdef RT_ASAN
    __asan_unpoison_memory_region(s + CORO_GUARD, CORO_STACK_SIZE - CORO_GUARD);
#endif
    // The words that a route has left there would count for the next one: what they point to would live on, and as its own.
    if (pool_n < CORO_POOL_MAX && !much) {
        bool clean = false;
        if (dirty) {
            stack_trim(s);
            clean = true;
        } else if ((++stack_give_n & 63) == 0) {
            stack_trim(s);
            clean = true;
            stack_pool_trim_idle();
        }
        stack_pool[pool_n].base = s;
        stack_pool[pool_n].clean = clean;
        pool_n++;
    } else {
        stack_unmap(s);
    }
}

// What earlier calls have left on the stack of the loop, below this one, would live on too.
static __attribute__((noinline)) void stack_clear(void) {
    u8 old[CORO_KEEP];
    memset(old, 0, sizeof old);
    __asm__ volatile("" : : "r"(old) : "memory");
}

#ifdef ZEPTO_RUNTIME_TESTS
// ZEPTO_TEST_POS: each answer says its place in the order of all runs (header X-Pos), and `every` on stderr. If the routes ran one after
// another in this order, every answer would be the same. A run that made a version stands at its beginning, others by the clock behind it.
static i64 pos_from;    // the clock of the start, the same in all processes; -1: nobody asks
static u64 pos_version; // before the run went on for the last time
static void pos_look(void) {
    if (!pos_from) pos_from = test_switch(S("ZEPTO_TEST_POS")) ? rt_now() / 1000 : -1;
    if (pos_from > 0 && view_on) pos_version = view_version();
}
static i64 pos_now(void) {
    u64 v = view_version();
    return (i64)(v << 40) + (v == pos_version ? ((worker_me && clock_at ? clock_at : rt_now()) / 1000 - pos_from + 1) * 16 + worker_me : 0);
}
static __attribute__((noinline)) void say_pos(Answer *a) {
    if (!a || pos_from < 0 || !view_on) return;
    static const Desc sd = {K_STR, 0};
    void *m = map_new((Desc *)&sd, SCAN, SCAN);
    for (i64 i = 0, j; a->headers && (j = map_next(a->headers, i, *(i64 *)a->headers)) >= 0; i = j + 1) map_set(m, map_key(a->headers, j), map_val(a->headers, j));
    map_set(m, (u64)S("X-Pos"), (u64)rt_sprintf("%d", pos_now()));
    map_set(m, (u64)S("X-Who"), (u64)rt_sprintf("%d", worker_me));
    a->headers = m;
}
#endif

static void err_log(Str *s) {
    if (rt_err_log_hook) rt_err_log_hook(s->p, s->len);
    else rt_write_all(2, s->p, s->len);
}

// data_gone: since the route began, the disk has refused a change and the tables were read again. What the route has read may be
// one that is gone: it must not answer with it, store it or tell another service of it, also if it has caught the error of its fetch.
static bool data_gone(Coro *co) { return rt_data_losses && rt_data_losses() != co->losses; }
#define DATA_GONE "the data was read again from the disk while the route waited"

enum { LARGE = 1 << 16 }; // a body from this size on is copied only once
static i64 wire_size(Str *body) { return body->len + (body->len / CHUNK_OUT + 1) * 16 + 4096; } // with a head and the marks of the chunks

// What a route that has failed answers.
static Answer *failed(Coro *co, Req *q, Str *msg) {
    if (co->stream_ended) {
        if (!co->stream_begun && co->stream_500) return json_error(500, S("internal error"));
        return co->in_call ? web_answer(200, S("text/event-stream"), buf_done(&co->call_stream), 0) : 0;
    }
    if (co->stream_begun) {
        Str *line = rt_sprintf("%s %s: %s\n", q->method, q->path, msg);
        if (rec_run) rec_failed(msg);
        err_log(line);
        if (rt_route_trace) err_log(rt_route_trace);
        return co->in_call ? web_answer(200, S("text/event-stream"), buf_done(&co->call_stream), 0) : 0;
    }
    Answer *err;
    bool gone = data_gone(co); // no text of the program: it may tell of what is gone
    if (rt_caught_has && !gone) {
        err = json_error(rt_caught_status, msg);
    } else if (!q->inside && !gone && !rt_is_no_memory(msg)) { // a parameter could not be read
        if (msg->len >= 6 && memcmp(msg->p, "JSON: ", 6) == 0) msg = str_new(msg->p + 6, msg->len - 6);
        if (msg->len >= 1 && msg->p[0] == '.') msg = str_new(msg->p + 1, msg->len - 1);
        err = json_error(400, msg);
    } else {
        Str *line = rt_sprintf("%s %s: %s\n", q->method, q->path, msg);
        if (rec_run) rec_failed(msg);
        err_log(line);
        if (rt_route_trace) err_log(rt_route_trace);
        err = json_error(500, S("internal error"));
    }
    if (rec_run) rec_room();
    if (rt_tx_commit) err->wait = rt_tx_commit();
    return err;
}

// The answer to a route that has failed, and a line in the log.
static Answer *failed_as(Coro *co, Req *q, Str *msg) {
    rt_reserve(msg->len < LARGE);
    TryFrame g;
    Answer *err;
    if (!rt_try_enter(&g)) err = failed(co, q, msg), rt_try_leave(&g);
    else err = co->stream_begun ? 0 : plain_500;
    rt_reserve(false);
    return err;
}

// What a route in a reader writes with eprint: kept until its run has ended, because main may have to run it again and would write it a second time.
static struct {
    i64 n;
    u8 p[4096]; // who writes more leaves the route to main at once
} said;

static bool say_later(const u8 *p, i64 n) {
    if (!rt_not_here) return false;
    if (said.n + n > (i64)sizeof said.p) only_in_main();
    memcpy(said.p + said.n, p, (size_t)n);
    said.n += n;
    return true;
}

static void run_ended(void) { // from here on it is not thrown away
    rt_not_here = 0;
    if (said.n) rt_write_all(2, said.p, said.n), said.n = 0;
}

static Answer *attempt_once(Coro *co, Route *r, Req *q) {
    volatile Answer *a = 0;
    TryFrame f;
    TryFrame *saved = rt_route_frame;
    u64 *saved_stop = rt_trace_stop;
    rt_route_frame = &f;
    if (!co->in_call) rt_trace_stop = __builtin_frame_address(0);
    rt_route_trace = 0;
    rt_fail_status = 0;
    Str *msg = rt_try_enter(&f);
    if (!msg) {
        Answer *got = r->d->bind(q);
        if (co->in_call && co->is_events && !strEq(q->method, S("HEAD"))) got->body = buf_done(&co->call_stream);
        if (!co->stream_begun && (got->status < 200 || got->status > 599)) {
            q->inside = true;
            failf("the status of an answer must be from 200 to 599, not %d", got->status);
        }
        if (data_gone(co)) {
            q->inside = true;
            failc(DATA_GONE);
        }
        if (!co->in_call && got->body->len > LARGE) { // the copy for the connection: if there is no room for it, the changes are undone
            q->inside = true;
            bool was = rt_arena_on;
            rt_arena_on = rt_in_route = false; // the route has ended: the copy is the server's
            got->wire.cap = wire_size(got->body);
            if (conn_alive(co->conn, co->conn_gen)) got->wire.cap += co->conn->out.n + co->conn->queued; // what goes out before it
            got->wire.p = rt_alloc((u64)got->wire.cap, ATOMIC);
            rt_arena_on = was;
        }
        if (rec_run) rec_room();
        if (rt_tx_commit) got->wait = rt_tx_commit();
        run_ended();
        a = got;
        rt_try_leave(&f);
        rt_route_frame = saved;
        rt_trace_stop = saved_stop;
        return (Answer *)a;
    }
    rt_route_frame = saved;
    rt_trace_stop = saved_stop;
    if (rt_tx_undo) rt_tx_undo();
    if (co->left) return 0;
    run_ended();
    return failed_as(co, q, msg);
}

// --- passwords are hashed beside other requests (password.h) ---

// More than this many do not wait: at 30 ms each the last one would have to for 8 s.
enum { HASH_MAX = 256, HASH_SLICE = 1000000, HASH_ROUNDS = 2048 }; // a slice is 1 to 30 ms, and the clock is read after so many rounds
static Coro *hash_first, *hash_last;
static i64 hashed_at; // the end of the last slice
static i64 hashing;

static void coro_enter(Coro *co);
static void coro_yield(Coro *co);
static void finish_coro(Coro *co, bool run_next);

static bool web_may_leave(void) { return coro_cur && !rt_seen; }

// Goes back to attempt_once, which knows why from co. Nothing may be allocated here: there may be no memory, and without the
// frame of the route nothing would catch that, so it would end the service.
static _Noreturn void leave_route(void) {
    TryFrame *f = rt_route_frame;
    rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
    rt_try_top = f->prev;
#ifdef RT_ASAN
    __asan_handle_no_return();
#endif
    static Str left; // not initialized here: the image has no relocations
    left = (Str){4, (const u8 *)"left"};
    rt_unwind(f, &left);
}

static _Noreturn void web_leave(void) {
    coro_cur->left = true;
    leave_route();
}

// The frame of the route is gone, or not there yet: this answer needs one of its own.
static Answer *hashes_wait(void) {
    TryFrame f;
    if (rt_try_enter(&f)) return plain_500;
    if (rec_run) rec_room(); // played back: whether there was no memory for it
#ifdef ZEPTO_RUNTIME_TESTS
    if (rec_on != REC_PLAY && test_switch(S("ZEPTO_TEST_FULL"))) fail(S("out of memory")); // the tests: there is none for this answer
#endif
    Answer *a = json_error(503, S("too many passwords wait to be checked at the moment"));
    rt_try_leave(&f);
    return a;
}

// Runs the route, again and again while a password has to be hashed first.
static Answer *attempt(Coro *co, Route *r, Req *q) {
    if (!co->in_call) pw_run = rec_on == REC_PLAY ? 0 : &co->run; // a playback has the results, or hashes in place
    if (rec_on == REC_PLAY && rec_run) { // the runs that were thrown away do not count: it begins where the last one began
        if (!play_again()) return hashes_wait();
        co->losses = rt_data_losses ? rt_data_losses() : 0;
    }
    for (;;) {
        rt_seen = false, pw_again(&co->run);
        Answer *a = attempt_once(co, r, q);
        if (!co->left) return a;
        co->left = false;
        if (co->not_here) return 0;
        if (rec_run) rec_left(hashing >= HASH_MAX);
        if (hashing >= HASH_MAX) return hashes_wait();
        hashing++, co->hash_next = 0;
        if (hash_first) hash_last->hash_next = co;
        else hash_first = co, hashed_at = rt_now();
        hash_last = co;
        do coro_yield(co);
        while (co->run.job && !co->cancel_now); // a client that goes away wakes it too, but the route runs to its end
        if (co->cancel_now) return 0;           // the service stops
        if (rec_run) rec_again();
        co->losses = rt_data_losses ? rt_data_losses() : 0; // the next run reads the tables as they are then
        q->inside = false, q->node = 0, q->fnames = q->files = 0, q->req = 0; // the route may have changed what it was given
    }
}

// A slice of the hash that has waited longest. Between two slices the loop serves everybody else; when that takes long, the
// slice is a quarter of it, so that logins come to their end on a busy service too. More than 30 ms it never is: where a round
// of the loop takes longer than 120 ms, logins get less than a fifth.
static void hash_slice(void) {
    if (!hash_first) return;
    i64 now = rt_now(), slice = (now - hashed_at) / 4;
    if (slice < HASH_SLICE) slice = HASH_SLICE;
    if (slice > 30 * HASH_SLICE) slice = 30 * HASH_SLICE;
    i64 end = now + slice;
    while (hash_first) {
        Coro *co = hash_first;
        if (pw_step(co->run.job, HASH_ROUNDS)) {
            hash_first = co->hash_next, hashing--;
#ifdef ZEPTO_RUNTIME_TESTS
            rt_in_route = true, pw_finish(&co->run), rt_in_route = false; // it allocates nothing: rt_alloc would end the service here
#else
            pw_finish(&co->run);
#endif
            coro_enter(co);
            if (co->done) finish_coro(co, true);
        }
        if (rt_now() >= end) break;
    }
    hashed_at = rt_now();
}

static void coro_enter(Coro *co) {
    if (workers_n) workers_run(true);
    loop_saved.seen = rt_seen;
    loop_saved.pw_run = pw_run;
    loop_saved.try_top = rt_try_top;
    loop_saved.route_frame = rt_route_frame;
    loop_saved.route_trace = rt_route_trace;
    loop_saved.trace_stop = rt_trace_stop;
    loop_saved.fail_status = rt_fail_status;
    loop_saved.fail_has = rt_fail_has;
    loop_saved.caught_status = rt_caught_status;
    loop_saved.caught_has = rt_caught_has;
    loop_saved.stack_limit = rt_stack_limit;
    loop_saved.stack_lo = rt_stack_lo;
    loop_saved.stack_hi = rt_stack_hi;
    loop_saved.arena = rt_arena_cur;
    loop_saved.arena_on = rt_arena_on;
    loop_saved.in_route = rt_in_route;

    rt_try_top = co->try_top;
    rt_route_frame = co->route_frame;
    rt_route_trace = co->route_trace;
    rt_trace_stop = co->trace_stop;
    rt_fail_status = co->fail_status;
    rt_fail_has = co->fail_has;
    rt_caught_status = co->caught_status;
    rt_caught_has = co->caught_has;
    rt_stack_limit = co->stack_limit;
    rt_stack_lo = co->stack_lo;
    rt_stack_hi = co->stack_hi;
    rt_arena_cur = co->arena;
    rt_arena_on = co->arena_on;
    rt_in_route = co->in_route;
    rt_gc_for(co->who);
    rt_seen = co->seen;
    pw_run = co->pw_run;

    coro_cur = co;
    i64 ov = rt_stack_overflows;
    if (co->rec) rec_enter(co->rec_now);
    void *to_sp = co->gc_stack.saved_sp;
    co->gc_stack.saved_sp = 0;
    rt_gc_set_stack(co->gc_stack.hi);
#ifdef RT_ASAN
    __sanitizer_start_switch_fiber(&main_asan_fake, co->stack + CORO_GUARD, CORO_STACK_SIZE - CORO_GUARD);
#endif
#ifdef ZEPTO_RUNTIME_TESTS
    pos_look();
#endif
    u64 made = rt_made();
    rt_coro_switch(&main_gc_stack.saved_sp, to_sp);
    if (workers_n && !worker_me) clock_done();
    co->made += rt_made() - made;
#ifdef RT_ASAN
    __sanitizer_finish_switch_fiber(main_asan_fake, 0, 0);
#endif
    if (rt_stack_overflows != ov) co->stack_dirty = true;

    coro_cur = 0;
    if (co->rec) rec_leave();
    main_gc_stack.saved_sp = 0;
    rt_gc_set_stack(main_gc_stack.hi);

    rt_try_top = loop_saved.try_top;
    rt_route_frame = loop_saved.route_frame;
    rt_route_trace = loop_saved.route_trace;
    rt_trace_stop = loop_saved.trace_stop;
    rt_fail_status = loop_saved.fail_status;
    rt_fail_has = loop_saved.fail_has;
    rt_caught_status = loop_saved.caught_status;
    rt_caught_has = loop_saved.caught_has;
    rt_stack_limit = loop_saved.stack_limit;
    rt_stack_lo = loop_saved.stack_lo;
    rt_stack_hi = loop_saved.stack_hi;
    rt_arena_cur = loop_saved.arena;
    rt_arena_on = loop_saved.arena_on;
    rt_in_route = loop_saved.in_route;
    if (workers_n) workers_run(false);
    rt_gc_for(RT_SERVER);
    rt_seen = loop_saved.seen;
    pw_run = loop_saved.pw_run;
}

static void coro_yield(Coro *co) {
    u8 sp_probe;
    if ((u64)(co->stack_hi - &sp_probe) > CORO_KEEP) co->stack_dirty = true;
    co->suspended = true;
    co->rec_now = rec_run;
    co->try_top = rt_try_top;
    co->route_frame = rt_route_frame;
    co->route_trace = rt_route_trace;
    co->trace_stop = rt_trace_stop;
    co->fail_status = rt_fail_status;
    co->fail_has = rt_fail_has;
    co->caught_status = rt_caught_status;
    co->caught_has = rt_caught_has;
    co->stack_limit = rt_stack_limit;
    co->stack_lo = rt_stack_lo;
    co->stack_hi = rt_stack_hi;
    co->arena = rt_arena_cur;
    co->arena_on = rt_arena_on;
    co->in_route = rt_in_route;
    co->seen = rt_seen;
    co->pw_run = pw_run;

    void *to_sp = main_gc_stack.saved_sp;
    main_gc_stack.saved_sp = 0;
    rt_gc_set_stack(main_gc_stack.hi);
#ifdef RT_ASAN
    __sanitizer_start_switch_fiber(&co->asan_fake, main_asan_bottom, main_asan_size);
#endif
    rt_coro_switch(&co->gc_stack.saved_sp, to_sp);
#ifdef RT_ASAN
    __sanitizer_finish_switch_fiber(co->asan_fake, 0, 0);
#endif
}

static void coro_reap(Coro *co) {
    if (co->prev) co->prev->next = co->next;
    else if (coro_all == co) coro_all = co->next;
    if (co->next) co->next->prev = co->prev;
    co->prev = co->next = 0;
    ncoros--;
    stack_give(co->stack, co->stack_dirty, co->made > 1 << 20);
    co->stack = 0;
    if (co->kind == CORO_ROUTE) {
        if (conn_alive(co->conn, co->conn_gen) && co->conn->active == co) co->conn->active = 0;
    } else if (co->kind == CORO_EVERY && co->every) {
        co->every->active = 0;
        co->every->next_ns = co->every->started_ns + co->every->period_ns;
    }
}

// --- rt_wait_loop (wait.h) ---

static i64 wait_reg(WaitSlot *ws, i64 fd, i64 want) {
    ws->fd = fd;
    ws->added = 0;
    ws->active = false;
    if (L) {
        EpollEvent ev = {(u32)((want & WAIT_READ ? 1 : 0) | (want & WAIT_WRITE ? 4 : 0)), (u64)ws | TAG_WAIT};
        i64 r = sc(21, 0, poll_fd, 1, fd, (i64)&ev, 0, 0); // EPOLL_CTL_ADD
        if (r < 0) return r;
        ws->added = 1;
        ws->active = true;
        return 0;
    }
    i64 e[4];
    if (want & WAIT_READ) {
        kev_u(e, fd, -1, 1, (u64)ws | TAG_WAIT);
        i64 r = sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
        if (r < 0) return r;
        ws->added |= WAIT_READ;
    }
    if (want & WAIT_WRITE) {
        kev_u(e, fd, -2, 1, (u64)ws | TAG_WAIT);
        i64 r = sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
        if (r < 0) {
            if (ws->added & WAIT_READ) {
                kev(e, fd, -1, 2);
                sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
                ws->added = 0;
            }
            return r;
        }
        ws->added |= WAIT_WRITE;
    }
    if (ws->added) ws->active = true;
    return 0;
}

static void wait_unreg(WaitSlot *ws) {
    if (!ws->added) {
        ws->active = false;
        return;
    }
    if (L) {
        sc(21, 0, poll_fd, 2, ws->fd, 0, 0, 0); // EPOLL_CTL_DEL
    } else {
        i64 e[8], m = 0;
        if (ws->added & WAIT_READ) kev(e + 4 * m, ws->fd, -1, 2), m++;
        if (ws->added & WAIT_WRITE) kev(e + 4 * m, ws->fd, -2, 2), m++;
        if (m > 0) sc(0, 363, poll_fd, (i64)e, m, 0, 0, 0);
    }
    ws->added = 0;
    ws->active = false;
}

static i64 web_fetch_changed(void) { return coro_cur != 0 && rt_tx_changed && rt_tx_changed(); }

// Another service must not hear of a change that is not on the disk yet, like the client of a route (fetch.h).
static bool web_fetch_stored(void) {
    Coro *co = coro_cur;
    i64 seq = co && rt_data_sync && rt_tx_commit ? rt_tx_commit() : 0; // it has changed nothing itself: the last line of all
    if (seq > last_synced) {
        if (co->cancel_now) return rt_wait_why = co->cancel_why ? co->cancel_why : S("the service stops"), false;
        co->wait_sync = co->sync_fetch = true, co->sync_seq = seq;
        coro_yield(co);
        co->wait_sync = co->sync_fetch = false;
        if (co->cancel_now) return false; // the loop has said why
    }
    if (!co || !data_gone(co)) return true;
    rt_wait_why = S(DATA_GONE);
    return false;
}

static i64 web_wait(FdWait *w, i64 n, i64 ms) {
    Coro *co = coro_cur;
    if (!co) return rt_wait_poll(w, n, ms);
    if (n < 0) n = 0;
    if (n > WAIT_MAX) n = WAIT_MAX;
    if (ms < 0) ms = 0;
    if (ms > 1000000000) ms = 1000000000;
    if (co->cancel_now) {
        rt_wait_why = co->cancel_why ? co->cancel_why : S("the service stops");
        return -1;
    }
    rt_seen = true; // others see what fetch has asked, and this route what they change now
    i64 ufd[WAIT_MAX], uwant[WAIT_MAX], nu = 0;
    for (i64 i = 0; i < n; i++) {
        w[i].ready = 0;
        if (w[i].fd < 0 || !w[i].want) continue;
        i64 j = 0;
        while (j < nu && ufd[j] != w[i].fd) j++;
        if (j == nu) ufd[nu] = w[i].fd, uwant[nu] = w[i].want, nu++;
        else uwant[j] |= w[i].want;
    }
    i64 imm = 0;
    for (i64 i = 0; i < nu; i++) {
        co->slots[i].coro = co;
        i64 r = wait_reg(&co->slots[i], ufd[i], uwant[i]);
        if (r < 0) {
            // Regular file (EPERM) or closed/bad fd (EBADF): immediately ready (like poll)
            for (i64 j = 0; j < n; j++)
                if (w[j].fd == ufd[i] && w[j].want) w[j].ready = w[j].want;
            imm++;
        }
    }
    if (imm > 0) {
        for (i64 i = 0; i < nu; i++) wait_unreg(&co->slots[i]);
        i64 k = 0;
        for (i64 i = 0; i < n; i++) k += w[i].ready != 0;
        return k;
    }
    co->wait_w = w;
    co->wait_n = n;
    co->wait_nu = nu;
    co->wait_res = 0;
    co->until_ns = rt_now() + ms * 1000000LL;
    co->waiting = true;
    co->wake_now = false;
    i64 held = rt_tables_wait ? rt_tables_wait() : 0;
    coro_yield(co);
    if (rt_tables_go_on) rt_tables_go_on(held);
    co->waiting = false;
    for (i64 i = 0; i < nu; i++) wait_unreg(&co->slots[i]);
    co->wait_w = 0;
    co->wait_n = 0;
    co->wait_nu = 0;
    if (co->wait_res < 0) {
        rt_wait_why = co->cancel_why ? co->cancel_why : S("the service stops");
        return -1;
    }
    i64 k = 0;
    for (i64 i = 0; i < n; i++) k += w[i].ready != 0;
    return k;
}

// --- `-> Events`, send(), sleep() ---

i64 web_events_begin(Req *q) {
    if (coro_cur) coro_cur->is_events = true;
    return strEq(q->method, S("HEAD")) ? 1 : 0;
}

_Noreturn static void stream_end(Coro *co) {
    if (rec_run) rec_step(1 | co->stream_begun << 1 | co->stream_500 << 2);
    co->stream_ended = true;
    leave_route();
}

static bool stream_alive(Coro *co) {
    return !shutting && !co->client_gone && conn_alive(co->conn, co->conn_gen) && !co->conn->eof;
}

static bool stream_flush_nb(Conn *c) {
    while (c->sent < c->out.n) {
        i64 w = L ? sc(206, 0, c->fd, (i64)(c->out.p + c->sent), c->out.n - c->sent, 0x4000, 0, 0) : sys_write(c->fd, c->out.p + c->sent, c->out.n - c->sent);
        if (w == -EINTR_) continue;
        if (again(w)) return true;
        if (w <= 0) return false;
        c->sent += w;
    }
    c->out.n = 0, c->sent = 0;
    if (c->out.cap > (1 << 16)) {
        bool was = rt_arena_on;
        rt_arena_on = false;
        c->out = (Buf){0};
        rt_arena_on = was;
    }
    return true;
}

static bool stream_flush(Coro *co) {
    if (!stream_alive(co)) return false;
    Conn *c = co->conn;
    for (;;) {
        if (!stream_flush_nb(c)) {
            c->eof = true, co->write_err = true, co->client_gone = true;
            if (c->poll_w) poll_conn(c, c->poll_r, false, false);
            return false;
        }
        if (c->sent == c->out.n) {
            if (c->poll_w) poll_conn(c, c->poll_r, false, false);
            return true;
        }
        poll_conn(c, c->poll_r, true, false);
        co->wait_write = true;
        co->wait_res = 0;
        co->until_ns = rt_now() + 30000000000LL; // 30 s for a client that does not read
        co->wake_now = false;
        coro_yield(co);
        co->wait_write = false;
        if (co->wait_res < 0 || !stream_alive(co)) {
            co->write_err = true;
            co->client_gone = true;
            if (conn_alive(co->conn, co->conn_gen)) {
                Conn *cc = co->conn;
                cc->out.n = 0, cc->sent = 0;
                cc->closing = true;
                if (cc->poll_w) poll_conn(cc, cc->poll_r, false, false);
            }
            return false;
        }
    }
}

static bool stream_begin(Coro *co) {
    if (co->stream_begun) return true;
    if (shutting || co->write_err || !conn_alive(co->conn, co->conn_gen)) return false;
    Conn *c = co->conn;
    bool was = rt_arena_on;
    rt_arena_on = false;
    Buf b = {0};
    buf_c(&b, co->req_http10 ? "HTTP/1.0 200 OK\r\n" : "HTTP/1.1 200 OK\r\n");
    buf_c(&b, "Cache-Control: no-store\r\n");
    buf_c(&b, "Content-Type: text/event-stream\r\n");
    buf_c(&b, "X-Accel-Buffering: no\r\n");
    buf_c(&b, "X-Content-Type-Options: nosniff\r\n");
    buf_c(&b, "Date: ");
    buf_str(&b, rt_http_date());
    buf_c(&b, "\r\n");
    if (!co->req_http10) {
        if (co->req_close) buf_c(&b, "Connection: close\r\n");
        buf_c(&b, "Transfer-Encoding: chunked\r\n");
    }
    buf_c(&b, "\r\n");
    out_add(c, buf_done(&b));
    co->stream_begun = true;
    c->hold_at = (i64)1 << 62; // a stream does not wait for the rest of the body
    rt_arena_on = was;
    return stream_flush(co);
}

// Room for so many bytes more, or an error that leaves b as it is.
static void buf_room(Buf *b, i64 more) {
    i64 cap = b->n + more;
    if (cap <= b->cap) return;
    if (cap < 2 * b->cap) cap = 2 * b->cap;
    u8 *p = rt_alloc((u64)cap, ATOMIC);
    if (b->n) memcpy(p, b->p, (u64)b->n);
    b->p = p, b->cap = cap;
}

static bool stream_write_chunk(Coro *co, const u8 *p, i64 n) {
    if (!stream_alive(co)) return false;
    if (n == 0) return true;
    Conn *c = co->conn;
    bool was = rt_arena_on;
    rt_arena_on = false;
    buf_room(&c->out, n + 24); // the length alone would break the stream
    if (!co->req_http10) {
        static const char hx[] = "0123456789abcdef";
        char h[20];
        i64 k = 0;
        for (i64 v = n; v; v >>= 4) h[k++] = hx[v & 15];
        while (k) buf_add(&c->out, (const u8 *)&h[--k], 1);
        buf_c(&c->out, "\r\n");
        buf_add(&c->out, p, n);
        buf_c(&c->out, "\r\n");
    } else {
        buf_add(&c->out, p, n);
    }
    rt_arena_on = was;
    return stream_flush(co);
}

static void one_step(Coro *co, Str *payload, i64 sleep_ns) {
    if (co->in_call) {
        if (rt_tx_commit) rt_tx_commit();
        co->stream_begun = true;
        if (++co->call_steps > 100) stream_end(co);
        if (payload) buf_str(&co->call_stream, payload);
        return;
    }
    if (data_gone(co)) { // before it stores or sends anything
        if (!co->stream_begun) co->stream_500 = true;
        if (rec_run && rec_on == REC_PLAY) play_step(0); // that it ended here is in the recording
        stream_end(co);
    }
    if (rec_run) rec_room();
    i64 seq = rt_tx_commit ? rt_tx_commit() : 0;
    if (rec_run && rec_on == REC_PLAY) {
        i64 r = play_step(payload);
        co->stream_begun |= r >> 1 & 1, co->stream_500 |= r >> 2 & 1;
        if (r & 1) stream_end(co);
        return;
    }
    if (rec_run && payload) rec_sent(payload);
    if ((rt_data_sync && seq > last_synced) || (conn_alive(co->conn, co->conn_gen) && co->conn->qhead)) {
        co->wait_sync = true;
        co->sync_seq = seq;
        co->sync_lost = false;
        coro_yield(co);
        co->wait_sync = false;
        if (co->sync_lost) {
            if (!co->stream_begun) co->stream_500 = true;
            stream_end(co);
        }
        if (!payload && data_gone(co)) {
            if (!co->stream_begun) co->stream_500 = true;
            stream_end(co);
        }
    }
    if (!stream_begin(co)) stream_end(co);
    if (payload) {
        if (!stream_write_chunk(co, payload->p, payload->len)) stream_end(co);
        if (data_gone(co)) stream_end(co);
        if (rt_wait(0, 0, 0) < 0 || !stream_alive(co)) stream_end(co);
    } else {
        i64 now = rt_now();
        i64 end_ns = now + sleep_ns;
        i64 hb_ns = now + 15000000000LL; // 15 s heartbeat
        if (sleep_ns <= 0) {
            if (rt_wait(0, 0, 0) < 0 || !stream_alive(co)) stream_end(co);
        } else {
            for (;;) {
                if (!stream_alive(co)) stream_end(co);
                now = rt_now();
                if (now >= end_ns) break;
                if (now >= hb_ns) {
                    if (!stream_write_chunk(co, (const u8 *)":\n\n", 3)) stream_end(co);
                    hb_ns += 15000000000LL;
                    continue;
                }
                i64 target = hb_ns < end_ns ? hb_ns : end_ns;
                i64 rem = target - now;
                i64 ms = (rem + 999999) / 1000000;
                if (ms < 1) ms = 1;
                if (ms > 1000000000) ms = 1000000000;
                if (rt_wait(0, 0, ms) < 0 || !stream_alive(co)) stream_end(co);
            }
        }
    }
    if (data_gone(co)) stream_end(co);
    if (rec_run) rec_step(co->stream_begun << 1);
}

static void stream_step(Coro *co, const char *what, Str *payload, i64 sleep_ns) {
    rt_seen = true;
    i64 held = rt_tables_wait ? rt_tables_wait() : 0;
    if (held < 0) failf("`%c` cannot run in the middle of a change to a row: compute the value first", what);
    one_step(co, payload, sleep_ns);
    if (rt_tables_go_on) rt_tables_go_on(held);
}

void send_(Str *data, Str *event) {
    if (!coro_cur || !coro_cur->is_events)
        failc("`send` works only in a route with the result `Events`");
    for (i64 i = 0; i < event->len; i++)
        if (event->p[i] == '\r' || event->p[i] == '\n')
            failc("the name of an event must be one line");
    Buf b = {0};
    if (event->len > 0) {
        buf_c(&b, "event: ");
        buf_str(&b, event);
        buf_c(&b, "\n");
    }
    buf_c(&b, "data: ");
    for (i64 i = 0; i < data->len; i++) {
        u8 c = data->p[i];
        if (c == '\r') {
            if (i + 1 < data->len && data->p[i + 1] == '\n') i++;
            buf_c(&b, "\ndata: ");
        } else if (c == '\n') {
            buf_c(&b, "\ndata: ");
        } else {
            buf_add(&b, &c, 1);
        }
    }
    buf_c(&b, "\n\n");
    stream_step(coro_cur, "send", buf_done(&b), 0);
}

void sleep_(f64 seconds) {
    if (!(seconds >= 0.0) || seconds > 1e9)
        failf("sleep: the seconds must be 0 or more, not %s", showFloat(seconds));
    i64 dur_ns = (i64)(seconds * 1e9);
    if (coro_cur && coro_cur->is_events) {
        stream_step(coro_cur, "sleep", 0, dur_ns);
        return;
    }
    if (rt_in_route || coro_cur)
        failc("`sleep` would hold up all other requests: it works only in a route with the result `Events`, and outside of services");
    if (rt_in_test) return;
    if (dur_ns <= 0) return;
    i64 end = rt_now() + dur_ns;
    for (;;) {
        i64 rem = end - rt_now();
        if (rem <= 0) break;
        i64 ms = (rem + 999999) / 1000000;
        if (ms < 1) ms = 1;
        if (ms > 1000000000) ms = 1000000000;
        if (rt_wait(0, 0, ms) < 0) fail(rt_wait_why ? rt_wait_why : S("the service stops"));
    }
}

// Go's statusText
static const char *status_text(i64 code) {
    switch (code) {
    case 100: return "Continue";
    case 200: return "OK";
    case 201: return "Created";
    case 202: return "Accepted";
    case 203: return "Non-Authoritative Information";
    case 204: return "No Content";
    case 205: return "Reset Content";
    case 206: return "Partial Content";
    case 207: return "Multi-Status";
    case 208: return "Already Reported";
    case 226: return "IM Used";
    case 300: return "Multiple Choices";
    case 301: return "Moved Permanently";
    case 302: return "Found";
    case 303: return "See Other";
    case 304: return "Not Modified";
    case 305: return "Use Proxy";
    case 307: return "Temporary Redirect";
    case 308: return "Permanent Redirect";
    case 400: return "Bad Request";
    case 401: return "Unauthorized";
    case 402: return "Payment Required";
    case 403: return "Forbidden";
    case 404: return "Not Found";
    case 405: return "Method Not Allowed";
    case 406: return "Not Acceptable";
    case 407: return "Proxy Authentication Required";
    case 408: return "Request Timeout";
    case 409: return "Conflict";
    case 410: return "Gone";
    case 411: return "Length Required";
    case 412: return "Precondition Failed";
    case 413: return "Request Entity Too Large";
    case 414: return "Request URI Too Long";
    case 415: return "Unsupported Media Type";
    case 416: return "Requested Range Not Satisfiable";
    case 417: return "Expectation Failed";
    case 418: return "I'm a teapot";
    case 421: return "Misdirected Request";
    case 422: return "Unprocessable Entity";
    case 423: return "Locked";
    case 424: return "Failed Dependency";
    case 425: return "Too Early";
    case 426: return "Upgrade Required";
    case 428: return "Precondition Required";
    case 429: return "Too Many Requests";
    case 431: return "Request Header Fields Too Large";
    case 451: return "Unavailable For Legal Reasons";
    case 500: return "Internal Server Error";
    case 501: return "Not Implemented";
    case 502: return "Bad Gateway";
    case 503: return "Service Unavailable";
    case 504: return "Gateway Timeout";
    case 505: return "HTTP Version Not Supported";
    case 506: return "Variant Also Negotiates";
    case 507: return "Insufficient Storage";
    case 508: return "Loop Detected";
    case 510: return "Not Extended";
    case 511: return "Network Authentication Required";
    }
    return 0;
}

// After an answer that closes the connection: closeWriteAndWait when net/http waits for the client
// to see a response after an unread large body.
static void unread(Conn *c, bool waits) {
    if (c->drain) return; // decided when the body has been read away (work)
    if (c->closing && waits) c->waitclose = true;
}

// The text of an answer to a request that could not be read, and the connection is closed.
// An error of http.ReadRequest is 431 if net/http has read 1 MB + 4 KB of the request by then
// (hitReadLimit: its 4,096-byte buffer reads ahead).
static bool read_limit(Conn *c) {
    return c->in.n - c->at >= MAX_HEADER;
}

static void bad_request(Conn *c, i64 code, const char *why) {
    if (code == 400 && !why && read_limit(c)) code = 431;
    Str *pub = why ? rt_sprintf("%d %c: %c", code, status_text(code), why) : rt_sprintf("%d %c", code, status_text(code));
    Str *msg = rt_sprintf("HTTP/1.1 %s\r\nContent-Type: text/plain; charset=utf-8\r\nConnection: close\r\n\r\n%s", pub, pub);
    queue_raw(c, msg, true, code == 431);
}

static bool valid_field_value(Str *v) { // httpguts.ValidHeaderFieldValue
    i64 i = 0;
    for (; i + 8 <= v->len; i += 8) { // eight at a time, up to the first that is not simply good (it may be a tab)
        u64 w, del;
        __builtin_memcpy(&w, v->p + i, 8);
        del = w ^ 0x7F7F7F7F7F7F7F7FULL;
        if ((((w - 0x2020202020202020ULL) & ~w) | ((del - 0x0101010101010101ULL) & ~del)) & 0x8080808080808080ULL) break;
    }
    for (; i < v->len; i++) {
        u8 b = v->p[i];
        if ((b < ' ' && b != '\t') || b == 0x7f) return false;
    }
    return true;
}

// httpguts.ValidHostHeader
static bool valid_host(Str *h) {
    for (i64 i = 0; i < h->len; i++) {
        u8 c = h->p[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) continue;
        const char *ok = "!$%&'()*+,-.:;=[]_~";
        bool found = false;
        for (const char *t = ok; *t; t++) found = found || *t == c;
        if (!found) return false;
    }
    return true;
}

// url.URL's EscapedPath for a request: the path as it came if it is a valid escaping of the path,
// else the path escaped (encodePath of net/url)
static Str *escaped_path(Str *raw, Str *path) {
    bool valid = true;
    for (i64 i = 0; i < raw->len && valid; i++) {
        u8 c = raw->p[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) continue;
        const char *ok = "-_.~$&+,/:;=@%!'()*";
        bool f = false;
        for (const char *t = ok; *t; t++) f = f || *t == c;
        valid = f;
    }
    if (valid) return raw;
    static const char hx[] = "0123456789ABCDEF";
    Buf b = {0};
    for (i64 i = 0; i < path->len; i++) {
        u8 c = path->p[i];
        bool keep = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
        for (const char *t = "-_.~$&+,/:;=@"; *t && !keep; t++) keep = *t == c;
        if (keep) {
            buf_add(&b, &c, 1);
        } else {
            u8 e[3] = {'%', (u8)hx[c >> 4], (u8)hx[c & 15]};
            buf_add(&b, e, 3);
        }
    }
    return buf_done(&b);
}

// A chunked body. It is read as it comes, and what was read is not looked at again.
enum { AT_SIZE = -1, AT_TRAILER = -2, BROKEN = -3, AT_END = -4 };

typedef struct Body {
    Buf b;      // the body, up to its limit
    i64 total;  // bytes of the body read in all
    i64 raw;    // and with the lines between them
    i64 excess; // of these lines, as net/http counts what is no data
    i64 left;   // bytes left of a chunk, or what comes next: AT_SIZE (its size line), AT_END (CR LF after it), AT_TRAILER
    bool done, err;
} Body;

// What the clients have sent of requests that have not come whole is kept in memory, and nobody has to log in for that. All
// of it together may take an eighth of the memory of the program (limit.h), counted as the buffers it lies in: whoever goes
// past that gets a 503. The last quarter of it is for requests of up to 16 KB, so that large ones do not keep the small
// ones out; one that comes in one piece passes always. If the program allows larger requests than fit in there, the largest
// one that is on its way comes on top.
enum { SMALL_REQUEST = 16 << 10, IN_KEEP = 4096 }; // IN_KEEP: the largest buffer that an idle client keeps
static i64 unfinished;
static i64 little; // the same of requests up to SMALL_REQUEST
static i64 behind; // what has come while the route of the request before it waits: past an eighth the reading pauses
static i64 bodies; // of the requests whose routes wait

static bool small(Conn *c) { // as far as its size is known
    return c->in.n - c->at + c->body_need + (c->body ? c->body->b.n : 0) <= SMALL_REQUEST;
}
static void count_in(Conn *c) { // a small buffer, which idle clients have too, counts with what lies in it
    if (c->kept_in) *c->kept_in -= c->kept, bodies -= c->whole;
    i64 rest = c->in.n - c->at;
    c->kept = (rest && c->in.cap > IN_KEEP ? c->in.cap : rest) + (c->body ? c->body->b.cap : 0), c->kept_in = c->active ? &behind : small(c) ? &little : &unfinished;
    *c->kept_in += c->kept;
    c->whole = c->active ? c->active->req->body->len : 0, bodies += c->whole;
}

static i64 eighth(void) { return rt_limit_look(), (i64)(rt_limit / 8); }


static bool crowded(Conn *c) {
    i64 all = eighth(), room = small(c) ? all : all - all / 4, largest = 0;
    if (unfinished + little <= room) return false;
    if (max_body > all / 4) // else no single one matters
        for (i64 i = 0; i < nconns; i++)
            if (conns[i]->kept_in == &unfinished && conns[i]->kept > largest) largest = conns[i]->kept;
    return unfinished + little - largest > room;
}

// Does the program have so much memory left? If not, a collection may find some, but with much alive in the heap it takes
// long: at most a twentieth of the time goes into it, or a fifth while it finds much. Else many small requests that are refused
// could keep the program busy.
static bool memory_left(i64 more) {
    static i64 not_before;
    rt_limit_look();
    if (rt_held + (u64)more <= rt_limit) return true;
    if (rt_others) rt_others(0); // other processes have given something back since they were counted
    if (rt_held + (u64)more <= rt_limit) return true;
    i64 now = rt_now();
    if (now < not_before) return false;
    i64 held = rt_held;
    bool found = rt_room((u64)more + rt_limit / 8); // it counts an eighth above the limit, which is for the server itself
    i64 end = rt_now();
    not_before = end + (held - (i64)rt_held > eighth() / 8 ? 4 : 20) * (end - now); // one that finds much may come again sooner
    if (rt_others && found) not_before = 0; // the others have given only as much as was asked for, and the next piece of the same body needs more
    return found;
}

// The end of the trailer that begins at p: 0 if more has to come, -1 if it is none. As in net/http it ends with
// CR LF CR LF within 4,096 bytes.
static i64 trailer(const u8 *p, i64 n) {
    if (n < 2) return 0;
    if (p[0] == '\r' && p[1] == '\n') return 2;
    i64 e = 4;
    while (e <= n && e <= 4096 && memcmp(p + e - 4, "\r\n\r\n", 4)) e++;
    if (e > 4096) return -1;
    if (e > n) return 0;
    for (i64 i = 0; i < e - 2;) { // header lines: name, colon, value; a line that begins with white space goes on with the value
        i64 k = i;
        if (!i || (p[i] != ' ' && p[i] != '\t')) {
            if (!is_tchar(p[i])) return -1;
            while (is_tchar(p[k]) || p[k] == ' ') k++;
            if (p[k++] != ':') return -1;
        }
        for (; p[k] != '\n'; k++)
            if ((p[k] < ' ' && p[k] != '\t' && !(p[k] == '\r' && p[k + 1] == '\n')) || p[k] == 0x7f) return -1;
        i = k + 1;
    }
    return e;
}

// Reads on in p[0, n) and returns how many bytes were used; at most limit bytes of the body are kept. It stops when
// the body is complete (done), broken (err), or when more bytes are needed.
static i64 chunks(Body *y, const u8 *p, i64 n, i64 limit) {
    i64 i = 0;
    while (!y->done && !y->err) {
        if (y->left > 0) {
            i64 k = n - i < y->left ? n - i : y->left, keep = limit - y->b.n;
            if (k == 0) break;
            if (keep > k) keep = k;
            if (keep > 0) buf_add(&y->b, p + i, keep);
            y->total += k, i += k, y->left -= k;
            if (y->left == 0) y->left = AT_END;
        } else if (y->left == AT_END) {
            if (n - i < 2) break;
            if (p[i] != '\r' || p[i + 1] != '\n') y->err = true;
            else i += 2, y->left = AT_SIZE;
        } else if (y->left == AT_TRAILER) {
            i64 e = trailer(p + i, n - i);
            if (e == 0) break;
            if (e < 0) y->err = true;
            else i += e, y->done = true;
        } else {
            i64 j = i, e, k = i;
            while (j < n && j - i < 4096 && p[j] != '\n') j++;
            if (j - i == 4096) y->err = true; // too long
            if (j == n || y->err) break;
            e = j - 1; // the line ends with CR LF, and there is no other CR
            while (k < j && p[k] != '\r') k++;
            y->excess += j - i + 1;
            i64 s = i;
            if (k != e) y->err = true;
            while (e > s && (p[e - 1] == ' ' || p[e - 1] == '\t')) e--;
            for (k = s; k < e && p[k] != ';';) k++; // an extension is not looked at
            u64 size = 0;
            if (k == s || k - s > 16) y->err = true;
            for (i64 x = s; x < k && !y->err; x++) {
                i64 h = hexval(p[x]);
                if (h < 0) y->err = true;
                size = size * 16 + (u64)h;
            }
            if (y->err || size > (u64)1 << 62) {
                y->err = true;
                break;
            }
            i = j + 1;
            y->excess -= 16 + 2 * (i64)(size < 1 << 30 ? size : 1 << 30);
            if (y->excess < 0) y->excess = 0;
            if (y->excess > 16 << 10) y->err = true; // more lines than data
            y->left = size ? (i64)size : AT_TRAILER;
        }
    }
    y->raw += i;
    return i;
}

// Takes what has come of the chunked body of c out of its bytes. True when serve_one can go on: the body is complete,
// broken, or larger than what is read for a route.
static bool chunked_on(Conn *c) {
    Body *y = c->body;
    u8 *p = c->in.p + c->at + c->body_at;
    i64 n = c->in.n - c->at - c->body_at, k = chunks(y, p, n, c->body_limit);
    if (k) memmove(p, p + k, (size_t)(n - k)), c->in.n -= k;
    return y->done || y->err || c->eof || (y->b.n > max_body && y->raw + n - k > max_body + (1 << 20));
}

// http.DetectContentType of the first 512 bytes of a body
static const char *sniff(Str *body) {
    const u8 *d = body->p;
    i64 n = body->len < 512 ? body->len : 512, w = 0;
    while (w < n && (d[w] == '\t' || d[w] == '\n' || d[w] == 0x0c || d[w] == '\r' || d[w] == ' ')) w++;
    static const char html[] = "<!DOCTYPE HTML\0<HTML\0<HEAD\0<SCRIPT\0<IFRAME\0<H1\0<DIV\0<FONT\0<TABLE\0<A\0<STYLE\0<TITLE\0<B\0<BODY\0<BR\0<P\0<!--\0";
    for (const char *h = html; *h;) {
        i64 k = 0;
        while (h[k]) k++;
        const char *next = h + k + 1;
        if (n - w < k + 1) {
            h = next;
            continue;
        }
        bool ok = true;
        for (i64 i = 0; i < k && ok; i++) {
            u8 db = d[w + i], hb = (u8)h[i];
            if (hb >= 'A' && hb <= 'Z') db &= 0xDF;
            ok = db == hb;
        }
        if (ok && (d[w + k] == ' ' || d[w + k] == '>')) return "text/html; charset=utf-8";
        h = next;
    }
#define PFX(s) (n >= (i64)sizeof(s) - 1 && memcmp(d, s, sizeof(s) - 1) == 0)
    if (n - w >= 5 && memcmp(d + w, "<?xml", 5) == 0) return "text/xml; charset=utf-8";
    if (PFX("%PDF-")) return "application/pdf";
    if (PFX("%!PS-Adobe-")) return "application/postscript";
    if (n >= 4 && d[0] == 0xFE && d[1] == 0xFF) return "text/plain; charset=utf-16be";
    if (n >= 4 && d[0] == 0xFF && d[1] == 0xFE) return "text/plain; charset=utf-16le";
    if (n >= 4 && d[0] == 0xEF && d[1] == 0xBB && d[2] == 0xBF) return "text/plain; charset=utf-8";
    if (PFX("\x00\x00\x01\x00") || PFX("\x00\x00\x02\x00")) return "image/x-icon";
    if (PFX("BM")) return "image/bmp";
    if (PFX("GIF87a") || PFX("GIF89a")) return "image/gif";
    if (n >= 14 && memcmp(d, "RIFF", 4) == 0 && memcmp(d + 8, "WEBPVP", 6) == 0) return "image/webp";
    if (PFX("\x89PNG\x0D\x0A\x1A\x0A")) return "image/png";
    if (PFX("\xFF\xD8\xFF")) return "image/jpeg";
    if (n >= 12 && memcmp(d, "FORM", 4) == 0 && memcmp(d + 8, "AIFF", 4) == 0) return "audio/aiff";
    if (PFX("ID3")) return "audio/mpeg";
    if (n >= 5 && memcmp(d, "OggS\x00", 5) == 0) return "application/ogg";
    if (n >= 8 && memcmp(d, "MThd\x00\x00\x00\x06", 8) == 0) return "audio/midi";
    if (n >= 12 && memcmp(d, "RIFF", 4) == 0 && memcmp(d + 8, "AVI ", 4) == 0) return "video/avi";
    if (n >= 12 && memcmp(d, "RIFF", 4) == 0 && memcmp(d + 8, "WAVE", 4) == 0) return "audio/wave";
    if (n >= 12) { // mp4
        i64 box = (i64)d[0] << 24 | (i64)d[1] << 16 | (i64)d[2] << 8 | d[3];
        if (n >= box && box % 4 == 0 && memcmp(d + 4, "ftyp", 4) == 0)
            for (i64 st = 8; st < box; st += 4)
                if (st != 12 && memcmp(d + st, "mp4", 3) == 0) return "video/mp4";
    }
    if (PFX("\x1A\x45\xDF\xA3")) return "video/webm";
    if (n >= 36 && d[34] == 'L' && d[35] == 'P') return "application/vnd.ms-fontobject";
    if (PFX("\x00\x01\x00\x00")) return "font/ttf";
    if (PFX("OTTO")) return "font/otf";
    if (PFX("ttcf")) return "font/collection";
    if (PFX("wOFF")) return "font/woff";
    if (PFX("wOF2")) return "font/woff2";
    if (PFX("\x1F\x8B\x08")) return "application/x-gzip";
    if (PFX("PK\x03\x04")) return "application/zip";
    if (PFX("Rar!\x1A\x07\x00") || PFX("Rar!\x1A\x07\x01\x00")) return "application/x-rar-compressed";
    if (PFX("\x00\x61\x73\x6D")) return "application/wasm";
#undef PFX
    for (i64 i = w; i < n; i++) {
        u8 c = d[i];
        if (c <= 0x08 || c == 0x0B || (c >= 0x0E && c <= 0x1A) || (c >= 0x1C && c <= 0x1F)) return "application/octet-stream";
    }
    return "text/plain; charset=utf-8";
}

// strconv.ParseInt(s, 10, 64) for non-negative response Content-Length
static i64 parse_resp_cl(Str *s) {
    if (!s || s->len == 0) return -1;
    i64 i = s->p[0] == '+' ? 1 : 0;
    if (i >= s->len) return -1;
    u64 v = 0;
    for (; i < s->len; i++) {
        u8 d = s->p[i];
        if (d < '0' || d > '9' || v > (((u64)1 << 63) - 1 - (u64)(d - '0')) / 10) return -1;
        v = v * 10 + (u64)(d - '0');
    }
    return (i64)v;
}

static u8 *put(u8 *w, const void *p, i64 n) {
    memcpy(w, p, (size_t)n);
    return w + n;
}
#define PUT(w, text) put(w, text, sizeof(text) - 1)
static u8 *put_decimal(u8 *w, u64 v) {
    u8 t[20];
    i64 n = 0;
    do t[n++] = (u8)('0' + v % 10), v /= 10;
    while (v);
    while (n) *w++ = t[--n];
    return w;
}

// Most answers: HTTP/1.1, no headers of the program, and the connection stays. The same bytes as respond_flags makes, but written once,
// to where they are sent from. False: it is another answer, and nothing is written.
static bool respond_plain(Conn *c, Answer *a) {
    Str *kind = a->kind, *body = a->body;
    const char *text = status_text(a->status);
    if (a->headers || !text || a->status < 200 || a->status == 204 || a->status == 304 || !kind || !kind->len || body->len > LARGE) return false;
    if (kind->p[0] <= ' ' || kind->p[kind->len - 1] <= ' ') return false;
    for (i64 i = 0; i < kind->len; i++)
        if (kind->p[i] == '\r' || kind->p[i] == '\n') return false;
    Str *date = rt_http_date();
    bool chunk = body->len > CHUNK_OUT;
    i64 need = c->out.n + kind->len + date->len + body->len + (body->len / CHUNK_OUT + 1) * 8 + 256; // the fixed parts have less than 200
    if (need > c->out.cap) {
        i64 cap = c->out.cap ? c->out.cap * 2 : 512;
        while (cap < need) cap *= 2;
        bool was = rt_arena_on;
        rt_arena_on = false; // the buffer of the connection outlives the request
        u8 *q = rt_alloc((u64)cap, ATOMIC);
        rt_arena_on = was;
        c->out.p = put(q, c->out.p, c->out.n) - c->out.n, c->out.cap = cap;
    }
    u8 *w = c->out.p + c->out.n;
    i64 tn = 0;
    while (text[tn]) tn++;
    w = put_decimal(PUT(w, "HTTP/1.1 "), (u64)a->status), *w++ = ' ', w = put(w, text, tn);
    w = put(PUT(w, "\r\nContent-Type: "), kind->p, kind->len);
    w = put(PUT(w, "\r\nX-Content-Type-Options: nosniff\r\nDate: "), date->p, date->len);
    if (!chunk) {
        w = PUT(put_decimal(PUT(w, "\r\nContent-Length: "), (u64)body->len), "\r\n\r\n");
        w = put(w, body->p, body->len);
    } else {
        w = PUT(w, "\r\nTransfer-Encoding: chunked\r\n\r\n");
        for (i64 at = 0, n; at < body->len; at += n) {
            n = body->len - at < CHUNK_OUT ? body->len - at : CHUNK_OUT;
            for (i64 k = n > 0xFF ? 8 : n > 15 ? 4 : 0; k >= 0; k -= 4) *w++ = (u8)"0123456789abcdef"[n >> k & 15];
            w = PUT(put(PUT(w, "\r\n"), body->p + at, n), "\r\n");
        }
        w = PUT(w, "0\r\n\r\n");
    }
    c->out.n = w - c->out.p;
    return true;
}

// The answer to a request, as net/http writes it after the handler.
static void respond_flags(Conn *c, bool head, bool http10, bool keep10, Answer *a, bool close) {
    i64 rec = c->rec;
    c->rec = 0;
    if (rec) rec_answering(rec);
    if (a->status < 200 || a->status > 599) a = json_error(500, S("internal error"));
    i64 begin = c->out.n;
    if (!head && !http10 && !close && respond_plain(c, a)) {
        if (rec) rec_answer(rec, a->status, &(Str){c->out.n - begin, c->out.p + begin});
        return;
    }
    // the headers of the handler: canonical keys, sorted
    Str *kbuf[16], *vbuf[16];
    Str **keys = kbuf, **vals = vbuf;
    i64 nk = 0, capk = 16;
#define SET(k, v, add)                                                                                \
    do {                                                                                              \
        Str *ck = canonical(k);                                                                       \
        i64 _i = 0;                                                                                   \
        if (!(add))                                                                                   \
            for (; _i < nk; _i++)                                                                     \
                if (strEq(keys[_i], ck)) break;                                                       \
        if ((add) || _i == nk) {                                                                      \
            if (nk == capk) {                                                                         \
                Str **nk2 = rt_alloc(16 * capk, SCAN), **nv2 = rt_alloc(16 * capk, SCAN);             \
                memcpy(nk2, keys, 8 * nk), memcpy(nv2, vals, 8 * nk);                                 \
                keys = nk2, vals = nv2, capk *= 2;                                                    \
            }                                                                                         \
            keys[nk] = ck, vals[nk] = (v), nk++;                                                      \
        } else {                                                                                      \
            vals[_i] = (v);                                                                           \
            for (i64 _j = _i + 1; _j < nk; _j++)                                                      \
                if (strEq(keys[_j], ck)) keys[_j] = 0;                                                \
        }                                                                                             \
    } while (0)
    if (a->kind && a->kind->len) SET(S("Content-Type"), a->kind, false);
    SET(S("X-Content-Type-Options"), S("nosniff"), false);
    if (a->headers) {
        i64 n = map_len(a->headers);
        for (i64 i = 0, j; (j = map_next(a->headers, i, n)) >= 0; i = j + 1) {
            Str *k = (Str *)map_key(a->headers, j), *v = (Str *)map_val(a->headers, j);
            if (eqfold(k, "Set-Cookie")) {
                for (i64 x = 0; x < nk; x++)
                    if (keys[x] && eqfold(keys[x], "Set-Cookie")) keys[x] = 0;
                List *lines = split(v, '\n');
                for (i64 x = 0; x < lines->len; x++) SET(S("Set-Cookie"), item(lines, x), true);
            } else {
                SET(k, v, false);
            }
        }
    }
    // sort by key, stable
    for (i64 i = 1; i < nk; i++)
        for (i64 j = i; j > 0; j--) {
            Str *x = keys[j - 1], *y = keys[j];
            if (!x || !y || strCmp(x, y) <= 0) break;
            keys[j - 1] = y, keys[j] = x;
            Str *t = vals[j - 1];
            vals[j - 1] = vals[j], vals[j] = t;
        }
    bool body_ok = a->status != 204 && a->status != 304;
    i64 cl_i = -1, te_i = -1, conn_i = -1;
    bool has_date = false, has_trailer = false, typed = false, encoded = false;
    for (i64 i = 0; i < nk; i++) {
        if (!keys[i]) continue;
        if (eqfold(keys[i], "Content-Length")) cl_i = i;
        else if (eqfold(keys[i], "Transfer-Encoding")) te_i = i;
        else if (eqfold(keys[i], "Connection")) conn_i = i;
        else if (eqfold(keys[i], "Date")) has_date = true;
        else if (eqfold(keys[i], "Trailer") || (keys[i]->len >= 8 && memcmp(keys[i]->p, "Trailer:", 8) == 0)) has_trailer = true;
        else if (eqfold(keys[i], "Content-Type")) typed = true;
        else if (eqfold(keys[i], "Content-Encoding")) encoded = encoded || vals[i]->len > 0;
    }
    // WriteHeader + response.write + chunkWriter.writeHeader of net/http
    i64 cl_val = cl_i >= 0 && vals[cl_i]->len > 0 ? parse_resp_cl(vals[cl_i]) : -1;
    Str *body = body_ok && !head ? a->body : S("");
    i64 written = body->len;
    if (cl_val >= 0 && body->len > cl_val) body = S(""); // ErrContentLength: nothing written
    bool handler_done = body->len <= CHUNK_OUT;
    bool has_te = te_i >= 0 && vals[te_i]->len > 0;
    bool auto_cl = false;
    if (handler_done && !has_trailer && !has_te && body_ok && cl_i < 0 && (!head || body->len > 0)) {
        cl_val = body->len;
        auto_cl = true;
    }
    bool has_cl = cl_val >= 0;
    const char *extra_conn = 0;
    if (keep10 && cl_i >= 0 && vals[cl_i]->len > 0 && conn_i >= 0 && eq_c(vals[conn_i], "keep-alive"))
        close = false;
    if (keep10 && (head || has_cl || !body_ok)) {
        if (conn_i < 0) extra_conn = "keep-alive";
    } else if (http10) {
        close = true;
    }
    if (conn_i >= 0 && eq_c(vals[conn_i], "close")) close = true;
    const char *sniffed = 0;
    if (body_ok) {
        if (!encoded && !typed && !has_te && body->len > 0) sniffed = sniff(body); // DetectContentType
    } else {
        // without a body: net/http drops Content-Length and Transfer-Encoding, and for 304 Content-Type
        for (i64 i = 0; i < nk; i++)
            if (keys[i] && (eqfold(keys[i], "Content-Length") || eqfold(keys[i], "Transfer-Encoding") || (a->status == 304 && eqfold(keys[i], "Content-Type"))))
                keys[i] = 0;
    }
    bool auto_date = !has_date;
    if (has_cl && has_te && !eq_c(vals[te_i], "identity")) {
        if (cl_i >= 0) keys[cl_i] = 0;
        auto_cl = false;
        has_cl = false;
    }
    bool chunk = false;
    if (head || !body_ok || has_cl) {
        if (te_i >= 0) keys[te_i] = 0;
    } else if (!http10) {
        if (has_te && eq_c(vals[te_i], "identity")) {
            close = true;
            if (te_i >= 0) keys[te_i] = 0;
        } else {
            chunk = true;
            if (has_te && eq_c(vals[te_i], "chunked") && te_i >= 0) keys[te_i] = 0;
        }
    } else {
        close = true;
        if (te_i >= 0) keys[te_i] = 0;
    }
    if (chunk && cl_i >= 0) keys[cl_i] = 0;
    if (close && !(conn_i >= 0 && go_has(vals[conn_i], "close"))) {
        if (conn_i >= 0) keys[conn_i] = 0;
        extra_conn = !http10 ? "close" : 0;
    }
    Buf b = {0};
    if (!http10 && a->status == 200) {
        buf_add(&b, (const u8 *)"HTTP/1.1 200 OK\r\n", 17);
    } else {
        const char *st = status_text(a->status);
        const char *proto = http10 ? "HTTP/1.0" : "HTTP/1.1";
        buf_str(&b, st ? rt_sprintf("%c %d %c\r\n", proto, a->status, st) : rt_sprintf("%c %d status code %d\r\n", proto, a->status, a->status));
    }
    for (i64 i = 0; i < nk; i++) {
        if (!keys[i] || !token(keys[i])) continue;
        Str *v = vals[i];
        bool dirty = false;
        for (i64 k = 0; k < v->len; k++)
            if (v->p[k] == '\n' || v->p[k] == '\r') { dirty = true; break; }
        buf_str(&b, keys[i]);
        buf_add(&b, (const u8 *)": ", 2);
        if (!dirty) {
            i64 x = 0, y = v->len;
            while (x < y && (v->p[x] == ' ' || v->p[x] == '\t')) x++;
            while (y > x && (v->p[y - 1] == ' ' || v->p[y - 1] == '\t')) y--;
            buf_add(&b, v->p + x, y - x);
        } else {
            u8 *p;
            Str *w = str_buf(v->len, &p);
            for (i64 k = 0; k < v->len; k++) p[k] = v->p[k] == '\n' || v->p[k] == '\r' ? ' ' : v->p[k];
            i64 x = 0, y = w->len;
            while (x < y && (w->p[x] == ' ' || w->p[x] == '\t')) x++;
            while (y > x && (w->p[y - 1] == ' ' || w->p[y - 1] == '\t')) y--;
            buf_add(&b, w->p + x, y - x);
        }
        buf_add(&b, (const u8 *)"\r\n", 2);
    }
    if (auto_date) {
        buf_add(&b, (const u8 *)"Date: ", 6);
        buf_str(&b, rt_http_date());
        buf_add(&b, (const u8 *)"\r\n", 2);
    }
    if (auto_cl) {
        u8 clb[48];
        memcpy(clb, "Content-Length: ", 16);
        u8 digs[24];
        u64 u = (u64)cl_val;
        i64 dn = 0;
        do digs[dn++] = (u8)('0' + u % 10), u /= 10;
        while (u);
        i64 pos = 16;
        while (dn > 0) clb[pos++] = digs[--dn];
        clb[pos++] = '\r', clb[pos++] = '\n';
        buf_add(&b, clb, pos);
    }
    if (sniffed) {
        buf_add(&b, (const u8 *)"Content-Type: ", 14);
        buf_c(&b, sniffed);
        buf_add(&b, (const u8 *)"\r\n", 2);
    }
    if (extra_conn) {
        buf_add(&b, (const u8 *)"Connection: ", 12);
        buf_c(&b, extra_conn);
        buf_add(&b, (const u8 *)"\r\n", 2);
    }
    if (chunk) buf_add(&b, (const u8 *)"Transfer-Encoding: chunked\r\n", 28);
    buf_add(&b, (const u8 *)"\r\n", 2);
    bool large = body->len > LARGE;
    if (large) { // it becomes the buffer of the connection itself
        Buf all = a->wire;
        a->wire = (Buf){0};
        bool was = rt_arena_on;
        rt_arena_on = false;
        i64 need = c->out.n + b.n + wire_size(body);
        if (all.cap < c->out.n + b.n + wire_size(body) - 4096) all.p = rt_alloc((u64)need, ATOMIC), all.cap = need;
        rt_arena_on = was;
        buf_add(&all, c->out.p, c->out.n), buf_add(&all, b.p, b.n);
        b = all;
    }
    if (chunk) {
        for (i64 at = 0; at < body->len; at += CHUNK_OUT) {
            i64 n = body->len - at < CHUNK_OUT ? body->len - at : CHUNK_OUT;
            static const char hx[] = "0123456789abcdef";
            char h[20];
            i64 k = 0;
            for (i64 v = n; v; v >>= 4) h[k++] = hx[v & 15];
            while (k) buf_add(&b, (const u8 *)&h[--k], 1);
            buf_c(&b, "\r\n");
            buf_add(&b, body->p + at, n);
            buf_c(&b, "\r\n");
        }
        buf_c(&b, "0\r\n\r\n");
    } else {
        buf_str(&b, body);
    }
    if (large) {
        if (rec) rec_answer(rec, a->status, &(Str){b.n - c->out.n, b.p + c->out.n});
        c->out = b;
        a->body = 0; // words of old frames on the stacks can keep a for long, but not what is large
    } else {
        Str *all = buf_done(&b);
        if (rec) rec_answer(rec, a->status, all);
        bool was = rt_arena_on;
        rt_arena_on = false; // the buffer of the connection outlives the request
        out_add(c, all);
        rt_arena_on = was;
    }
    if (close || (!head && has_cl && body_ok && cl_val != written)) c->closing = true;
}

static void too_many(Conn *c) { // more than all unfinished requests together may take
    c->in = (Buf){0}, c->at = 0, c->body = 0, c->body_need = 0;
    c->reading = c->body_wait = c->isch_wait = false;
    Answer *a = json_error(503, S("too many large requests at the moment"));
    if (c->qhead) {
        queue_answer(c, a, 0, -1, false, false, false, true, true, false);
    } else {
        c->waitclose = true;
        respond_flags(c, false, false, false, a, true);
    }
}

// Is there no room for more of a request? Small ones may take a 64th of the memory together even if it is full: that comes out of
// the eighth above the limit, which is for the server itself. Past that they leave a 64th to the routes, or the smallest of them
// would find none for its stack, and large ones twice as much, or an eighth when requests hold more than that already. When it is
// the tables that are full, there is still room for a few.
static bool no_place(Conn *c) {
    i64 rest = c->in.n - c->at;
    if (!c->body && c->in.cap > IN_KEEP && rest + c->body_need < c->in.cap / 4) { // much more than the rest needs
        Buf nb = {0};
        buf_add(&nb, c->in.p + c->at, rest);
        c->in = nb, c->at = 0;
    }
    count_in(c);
    if (!c->kept || c->active || c->drain || c->closing || c->stop_read) return false;
    Buf *b = c->body ? &c->body->b : &c->in;
    i64 more = eighth() / 8;
    if (small(c)) {
        if (little <= more) return false;
    } else {
        more *= 2;
        if (b->cap - b->n < 1 << 16) more += 2 * b->cap; // it grows with the next read
        if (unfinished + little + behind + bodies > eighth()) more += eighth();
    }
    return crowded(c) || !memory_left(more);
}

static bool no_room(Conn *c) { // before and after more of it is read
    if (!no_place(c)) return false;
    too_many(c);
    work(c);
    return true;
}

static void last_words(Conn *c);
static _Noreturn void web_not_here(bool room); // webwork.h
static bool elsewhere(Conn *c, Route *r, bool body);

struct Error {
    EveryState *ej;
    Str *msg;
};
static void say_error(void *p) {
    struct Error *e = p;
    Str *line = rt_sprintf("every (%s): %s\n", e->ej->d->at, e->msg);
    rt_write_all(2, line->p, line->len);
    if (rt_route_trace) rt_write_all(2, rt_route_trace->p, rt_route_trace->len);
}

static bool ends(const void *p) { return is_shared(p) || rt_in_arena(p); }
static Str *lasting(Str *s) { return s && (ends(s) || ends(s->p)) ? str_new(s->p, s->len) : s; } // also a part of a text

// With a journal process other requests run while an answer waits for the disk, so it may not point into the shared rows, which are there only
// as long as the route runs, and it does not keep the memory of its request: with many that wait that would be a lot.
static Answer *answer_lasts(Answer *was) {
    Answer *a = rt_alloc(sizeof(Answer), SCAN);
    *a = *was;
    a->kind = lasting(a->kind), a->body = lasting(a->body);
    if (ends(a->wire.p)) a->wire = (Buf){0};
    if (!a->headers) return a;
    static const Desc sd = {K_STR, 0};
    void *m = map_new((Desc *)&sd, SCAN, SCAN);
    i64 n = *(i64 *)a->headers;
    for (i64 i = 0, j; (j = map_next(a->headers, i, n)) >= 0; i = j + 1) map_set(m, (u64)lasting((Str *)map_key(a->headers, j)), (u64)lasting((Str *)map_val(a->headers, j)));
    a->headers = m;
    return a;
}

static void lasts(void *p) { *(Answer **)p = answer_lasts(*(Answer **)p); }

static void route_over(Coro *co, Answer *a, i64 arena) {
    if (co->not_here || (shutting && stop_expired)) {
        rt_arena_on = false;
        rt_arena_end(arena);
    } else if (co->stream_begun) {
        if (conn_alive(co->conn, co->conn_gen)) {
            Conn *c = co->conn;
            bool was = rt_arena_on;
            rt_arena_on = false;
            if (!co->write_err) {
                if (!co->req_http10) out_add(c, S("0\r\n\r\n"));
                if (co->req_close || co->req_http10 || shutting || c->eof || co->client_gone) c->closing = true;
            } else {
                c->closing = true;
            }
            rt_arena_on = was;
        }
        rt_arena_on = false;
        rt_arena_end(arena);
    } else if (a && conn_alive(co->conn, co->conn_gen)) {
        Conn *c = co->conn;
        c->rec = co->rec;
        bool close = co->req_close || shutting;
        i64 wait = a->wait;
        if ((!rt_data_sync || wait <= last_synced) && !c->qhead) {
            c->hold_at = c->out.n;
            respond_flags(c, co->req_head, co->req_http10, co->req_keep10, a, close);
            rt_arena_on = false;
            rt_arena_end(arena);
            unread(c, co->req_waits);
        } else {
            if (view_on) {
                rt_arena_on = false;
                rt_route_trace = 0, rt_fail_status = 0;
                Str *msg = tried(lasts, &a);
                if (msg && !view_direct) fail(msg); // no memory for a copy, and nobody may say that nothing was changed
                if (msg) a = failed_as(co, co->req, msg);
                rt_arena_end(arena), arena = -1;
            }
            bool was = rt_reserve(view_on); // a few bytes
            queue_answer(c, a, wait, arena, co->req_head, co->req_http10, co->req_keep10, close, false, co->req_waits);
            rt_reserve(was);
            rt_arena_on = false;
            rt_arena_cur = -1;
        }
    } else {
        if (conn_alive(co->conn, co->conn_gen)) co->conn->closing = true;
        rt_arena_on = false;
        rt_arena_end(arena);
    }
}

struct Over {
    Coro *co;
    Answer *a;
    i64 arena;
};
static void over(void *p) { // if it fails for want of memory it has changed nothing but the end of `out`
    struct Over *o = p;
    route_over(o->co, o->a, o->arena);
}

// Entry point for every route and every-block coroutine on its own stack.
static _Noreturn void coro_main(void *arg) {
#ifdef RT_ASAN
    __sanitizer_finish_switch_fiber(0, &main_asan_bottom, &main_asan_size);
#endif
    Coro *co = arg;
    if (co->kind == CORO_ROUTE) {
        i64 overflows = rt_stack_overflows;
        i64 arena = co->arena;
        rt_arena_cur = arena;
        rt_arena_on = arena >= 0;
        rt_in_route = true;
        view_direct = view_on && (co->route->d->reads & ROUTE_READS);
        if (worker_me) clock_done();
        if (worker_me) view_look();
        rt_not_here = worker_me ? web_not_here : 0;
#ifdef ZEPTO_RUNTIME_TESTS
        pos_look();
#endif
        Answer *a = attempt(co, co->route, co->req);
        rt_in_route = false, rt_not_here = 0;
#ifdef ZEPTO_RUNTIME_TESTS
        say_pos(a);
#endif
        if (co->rec) rec_done(co->rec, 0, false);
        Req *q = co->req; // nor the body of the request
        if (q->body && q->body->len > LARGE) q->body = S("");
        struct Over o = {co, a, arena};
        i64 out_n = conn_alive(co->conn, co->conn_gen) ? co->conn->out.n : -1;
        bool fine = !tried(over, &o);
        if (!fine && (!a || co->stream_begun || co->req_head || a->body->len <= LARGE) && rt_room_to_answer()) { // as in flush_queued
            if (out_n >= 0) co->conn->out.n = out_n;
            rt_reserve(true);
            fine = !tried(over, &o);
            rt_reserve(false);
        }
        if (!fine) { // there is no memory for the answer
            rt_arena_on = false;
            rt_arena_end(arena);
            if (conn_alive(co->conn, co->conn_gen)) last_words(co->conn);
        }
        view_direct = false;
        if (worker_me) view_leave();
        if (rt_stack_overflows != overflows) co->stack_dirty = true, rt_gc();
    } else if (co->kind == CORO_EVERY) {
        EveryState *ej = co->every;
        i64 overflows = rt_stack_overflows;
        rt_arena_cur = -1;
        rt_arena_on = false;
        rt_in_route = false;
        TryFrame f;
        TryFrame *saved = rt_route_frame;
        rt_route_frame = &f;
        rt_trace_stop = __builtin_frame_address(0);
        rt_route_trace = 0;
        rt_fail_status = 0;
        Str *msg = rt_try_enter(&f);
        if (!msg) {
            ej->d->run();
            if (data_gone(co)) failc(DATA_GONE);
            if (rec_run) rec_room();
            if (rt_tx_commit) rt_tx_commit();
#ifdef ZEPTO_RUNTIME_TESTS
            if (pos_from > 0 && view_on) err_log(rt_sprintf("every %d %d\n", pos_now(), (i64)(ej - everys_st)));
#endif
            rt_try_leave(&f);
            rt_route_frame = saved;
            if (co->rec) rec_done(co->rec, 0, true);
        } else {
            rt_route_frame = saved;
            if (rt_tx_undo) rt_tx_undo();
            if (co->rec) rec_done(co->rec, msg, true);
            rt_reserve(msg->len < LARGE);
            struct Error e = {ej, msg};
            if (!(shutting && stop_expired)) tried(say_error, &e);
            rt_reserve(false);
        }
        if (rt_stack_overflows != overflows) co->stack_dirty = true, rt_gc();
    }
    co->done = true;
    rt_gc_stack_del(&co->gc_stack);
    void *to_sp = main_gc_stack.saved_sp;
    main_gc_stack.saved_sp = 0;
    rt_gc_set_stack(main_gc_stack.hi);
    void *dummy_sp;
#ifdef RT_ASAN
    __sanitizer_start_switch_fiber(0, main_asan_bottom, main_asan_size);
#endif
    rt_coro_switch(&dummy_sp, to_sp);
    __builtin_unreachable();
}

static Coro *coro_spawn(i64 kind) {
    bool was = rt_arena_on;
    rt_arena_on = false;
    Coro *co = rt_alloc(sizeof(Coro), SCAN);
    co->kind = kind;
    co->losses = rt_data_losses ? rt_data_losses() : 0;
    co->stack = stack_take();
    co->stack_lo = co->stack;
    co->stack_hi = co->stack + CORO_STACK_SIZE;
    co->stack_limit = (u64)(co->stack + CORO_GUARD + CORO_RESERVE);
    co->arena = -1;
    co->gc_stack.hi = co->stack_hi;
    co->gc_stack.saved_sp = rt_coro_prep(co->stack_hi, coro_main, co);
    rt_gc_stack_add(&co->gc_stack);
    co->prev = 0;
    co->next = coro_all;
    if (coro_all) coro_all->prev = co;
    coro_all = co;
    ncoros++;
    rt_arena_on = was;
    return co;
}
static void spawn_every(void *ej) { ((EveryState *)ej)->active = coro_spawn(CORO_EVERY); }

// url.ParseRequestURI: origin-form (/...), *, or absolute URI (scheme:opaque or scheme://authority/path).
static bool parse_uri(const u8 *u, i64 un, bool connect_auth, bool alloc, Str **rawpath, Str **path, Str **rawquery, Str **uhost) {
    if (un == 0) return false;
    for (i64 i = 0; i < un; i++)
        if (u[i] < 0x20 || u[i] == 0x7f) return false;
    if (un == 1 && u[0] == '*' && !connect_auth) {
        if (alloc) *rawpath = *path = S("*"), *rawquery = *uhost = S("");
        return true;
    }
    i64 sc = -1;
    const u8 *rest = u;
    i64 rn = un;
    if (!connect_auth) {
        for (i64 i = 0; i < un; i++) {
            u8 c = u[i];
            if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) continue;
            if ((c >= '0' && c <= '9') || c == '+' || c == '-' || c == '.') {
                if (i == 0) break;
                continue;
            }
            if (c == ':') {
                if (i == 0) return false;
                sc = i;
            }
            break;
        }
        if (sc > 0) rest = u + sc + 1, rn = un - sc - 1;
    }
    i64 qm = 0;
    while (qm < rn && rest[qm] != '?') qm++;
    const u8 *rq = qm < rn ? rest + qm + 1 : rest + rn;
    i64 rqn = qm < rn ? rn - qm - 1 : 0;
    rn = qm;
    if (!connect_auth && (rn == 0 || rest[0] != '/')) {
        if (sc > 0) { // opaque URI (e.g. mailto:a@b)
            if (alloc) *rawpath = *path = *uhost = S(""), *rawquery = str_new(rq, rqn);
            return true;
        }
        return false;
    }
    Str *host = 0;
    if (connect_auth || (sc > 0 && rn >= 2 && rest[0] == '/' && rest[1] == '/')) {
        const u8 *auth = connect_auth ? rest : rest + 2;
        i64 an = connect_auth ? rn : rn - 2, sl = 0;
        while (sl < an && auth[sl] != '/') sl++;
        rest = sl < an ? auth + sl : auth + an;
        rn = sl < an ? an - sl : 0;
        i64 at = -1;
        for (i64 i = 0; i < sl; i++)
            if (auth[i] == '@') at = i;
        if (at >= 0) {
            for (i64 i = 0; i < at; i++) {
                u8 c = auth[i];
                bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
                if (!ok) {
                    const char *ui = "-._:~!$&'()*+,;=%@";
                    for (const char *t = ui; *t && !ok; t++) ok = *t == c;
                }
                if (!ok) return false;
                if (c == '%' && (i + 2 >= at || hexval(auth[i + 1]) < 0 || hexval(auth[i + 2]) < 0)) return false;
            }
        }
        const u8 *hp = at >= 0 ? auth + at + 1 : auth;
        i64 hn = at >= 0 ? sl - at - 1 : sl;
        for (i64 i = 0; i < hn; i++) {
            u8 c = hp[i];
            if (c == '%' && (i + 2 >= hn || hexval(hp[i + 1]) < 0 || hexval(hp[i + 2]) < 0)) return false;
            if (c == ' ' || c == '[' || c == ']') return false;
        }
        for (i64 i = 0; i < hn; i++)
            if (hp[i] == ':') {
                for (i64 k = i + 1; k < hn; k++)
                    if (hp[k] < '0' || hp[k] > '9') return false;
                break;
            }
        if (alloc) host = unescape(str_new(hp, hn), false);
    }
    for (i64 i = 0; i < rn; i++)
        if (rest[i] == '%' && (i + 2 >= rn || hexval(rest[i + 1]) < 0 || hexval(rest[i + 2]) < 0)) return false;
    if (alloc) {
        *rawpath = str_new(rest, rn);
        *path = unescape(*rawpath, false);
        if (!*path) return false;
        *rawquery = str_new(rq, rqn);
        *uhost = host ? host : S("");
    }
    return true;
}

// The request line as http.ReadRequest checks it: METHOD URI HTTP/x.y, a token, a URI of a request.
static bool line_ok(const u8 *p, i64 n) {
    i64 s1 = 0;
    while (s1 < n && p[s1] != ' ') s1++;
    i64 s2 = s1 + 1;
    while (s2 < n && p[s2] != ' ') s2++;
    if (s1 >= n || s2 >= n) return false;
    const u8 *v = p + s2 + 1;
    i64 vn = n - s2 - 1;
    if (vn != 8 || memcmp(v, "HTTP/", 5) || v[6] != '.' || v[5] < '0' || v[5] > '9' || v[7] < '0' || v[7] > '9') return false;
    if (s1 == 0) return false;
    for (i64 i = 0; i < s1; i++)
        if (!is_tchar(p[i])) return false;
    const u8 *u = p + s1 + 1;
    i64 un = s2 - s1 - 1;
    bool conn_auth = s1 == 7 && memcmp(p, "CONNECT", 7) == 0 && un > 0 && u[0] != '/';
    return parse_uri(u, un, conn_auth, false, 0, 0, 0, 0);
}

// textproto reads the header lines one by one and refuses a bad one as soon as the byte after it has
// come (it looks for a continued line first): true if a line that has come so is bad.
static bool bad_lines(Conn *c, const u8 *p, i64 n, i64 i) {
    if (i < n && (p[i] == ' ' || p[i] == '\t')) return true;
    if (c->hl > i) i = c->hl; // the lines before were read when fewer bytes had come
    while (i < n) {
        i64 j = i == c->hl && c->hj > i ? c->hj : i;
        while (j < n && p[j] != '\n') j++;
        if (j == n) return c->hl = i, c->hj = j, false;
        i64 e = j > i && p[j - 1] == '\r' ? j - 1 : j, colon = i;
        while (colon < e && p[colon] != ':') colon++;
        if (colon == e || colon == i) return true;
        i64 k = j + 1;
        while (k < n && (p[k] == ' ' || p[k] == '\t')) { // continued lines
            i64 m = k;
            while (m < n && p[m] != '\n') m++;
            if (m == n) return c->hl = i, c->hj = i, false;
            k = m + 1;
        }
        if (k >= n) return c->hl = i, c->hj = i, false;
        for (i64 x = i; x < colon; x++)
            if (!is_tchar(p[x]) && p[x] != ' ') return true;
        for (i64 a = colon + 1; a < k;) { // the values of the line and of its continued lines
            i64 b = a;
            while (p[b] != '\n') b++;
            i64 f = b > a && p[b - 1] == '\r' ? b - 1 : b;
            for (i64 x = a; x < f; x++)
                if ((p[x] < ' ' && p[x] != '\t') || p[x] == 0x7f) return true;
            a = b + 1;
        }
        i = k;
    }
    return false;
}

// The largest input buffer that a connection has emptied, for the next one that reads a body: a connection that
// waits for a request keeps no more than IN_KEEP, or a thousand idle ones would hold 256 MB.
static Buf in_spare;

static void in_reserve(Conn *c, i64 need) {
    if (need <= c->in.cap) return;
    if (in_spare.cap >= need) {
        Buf b = in_spare;
        in_spare = (Buf){0};
        if (c->in.n) memcpy(b.p, c->in.p, (size_t)c->in.n);
        b.n = c->in.n, c->in = b;
        return;
    }
    i64 cap = (need + 16383) & ~(i64)16383;
    if (cap < 64) cap = 64;
    u8 *q = rt_alloc((u64)cap, ATOMIC);
    if (c->in.n) memcpy(q, c->in.p, (size_t)c->in.n);
    c->in.p = q, c->in.cap = cap;
}

struct Begin {
    Req *q;
    Buf *chunks; // the body, or p and n
    const u8 *p;
    i64 n;
    Coro *co;
};
// Is there room for one more stack? The eighth above the limit is for the server itself. After a collection that found none, the
// next routes are refused without another one for twenty times as long: with much alive in the heap each would take long.
static bool stack_room(void) {
    static i64 not_before;
    if (rt_held + CORO_COUNTS <= rt_limit) return true;
    i64 now = rt_now();
    if (now < not_before) return false;
    if (rt_room(CORO_COUNTS + rt_limit / 8)) return true;
    i64 end = rt_now();
    not_before = end + 20 * (end - now);
    return false;
}
static bool only_reads(Req *q) { return eq_c(q->method, "GET") || eq_c(q->method, "HEAD"); }
static bool route_begun; // in this step of guarded
static void begin_route(void *x) {
    struct Begin *b = x;
    route_begun = true;
    Req *q = b->q;
    q->body = b->chunks ? buf_done(b->chunks) : b->n > 0 ? str_new(b->p, b->n) : S("");
    q->no_query = !parse_query(q);
    rt_arena_on = false;
    if (pool_n == 0 && stacks >= CORO_POOL_MAX && !stack_room()) {
        rt_reserve(true);
        Str *s = rt_sprintf("out of memory: too many requests wait, and the limit is %s", rt_limit_text());
        rt_reserve(false);
        fail(s);
    }
    b->co = coro_spawn(CORO_ROUTE);
    b->co->who = only_reads(q) ? RT_READS : RT_STORES;
}

// Reads one request from the connection's bytes and answers it. Returns false if more bytes are needed.
static i64 web_rec(Conn *c, Req *q, Route *r, const u8 *p, i64 end, i64 n, i64 clen, bool isch, Body *body, bool *close); // webplay.h
static bool serve_one(Conn *c) {
    if (workers_n) memory_next();
    const u8 *p = c->in.p + c->at;
    i64 n = c->in.n - c->at;
    if (c->served > 0 && n < 4) { // net/http waits for 4 bytes of a next request before it reads one
        if (c->eof && n > 0) c->closing = true;
        return false;
    }
    if (c->served > 0 && c->last_post) { // and after a POST skips the CR and LF among them (old clients)
        i64 k = 0;
        while (k < 4 && (p[k] == '\r' || p[k] == '\n')) k++;
        c->at += k, p += k, n -= k;
        c->scanned = c->nl_from = c->hl = c->hj = 0, c->line_seen = false;
        c->last_post = false;
        if (k) return true; // read again from there
    }
    // the request line and the headers end with an empty line
    // (where the last call stopped is kept, so that a head that comes in small pieces is read once)
    i64 end = -1;
    for (i64 i = c->scanned; (i = line_end(p, i, n)) < n; i++)
        if (((i >= 1 && p[i - 1] == '\n') || (i >= 2 && p[i - 1] == '\r' && p[i - 2] == '\n'))) {
            end = i + 1;
            break;
        }
    if (end < 0) {
        c->scanned = n;
        // net/http reads the request line first and refuses a bad one before the rest has come
        i64 nl = c->nl_from = line_end(p, c->nl_from, n);
        if (nl < n && !c->line_seen && !line_ok(p, nl > 0 && p[nl - 1] == '\r' ? nl - 1 : nl)) {
            if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
            bad_request(c, 400, 0);
            return true;
        }
        c->line_seen = nl < n;
        if (nl < n && bad_lines(c, p, n, nl + 1)) {
            if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
            bad_request(c, 400, 0);
            return true;
        }
        if (n >= MAX_HEADER) {
            if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
            bad_request(c, 431, 0);
            return true;
        }
        if (n > 0) c->reading = true;
        if (c->eof && n > 0) { // the client stopped in the middle: Go reads what came as the head, and refuses it
            if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
            bad_request(c, 400, 0);
            return true;
        }
        return false;
    }
    // net/http checks shuttingDown() right after ReadRequest finishes, before error replies or ServeHTTP
    if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
    if (end > MAX_HEADER) {
        bad_request(c, 431, 0);
        return true;
    }
    Req *q = rt_alloc(sizeof(Req), SCAN);
    q->h = rt_alloc(sizeof(Header) * 16, SCAN);
    i64 caph = 16;
    // lines
    bool bad_name = false;
    i64 i = 0, line = 0;
    const u8 *first_p = 0;
    i64 first_n = 0;
    Buf fold = {0}; // the value of the last header, if it goes on over several lines
    bool folds = false;
    while (i < end) {
        i64 j = line_end(p, i, end), e = j;
        if (e > i && p[e - 1] == '\r') e--;
        const u8 *lp = p + i;
        i64 ln = e - i;
        i = j + 1;
        if (line++ == 0) {
            first_p = lp, first_n = ln;
            continue;
        }
        if (ln == 0) break;
        if (lp[0] == ' ' || lp[0] == '\t') { // a continued line
            if (q->nh == 0) return bad_request(c, 400, 0), true;
            i64 a = 0, b = ln;
            while (a < b && (lp[a] == ' ' || lp[a] == '\t')) a++;
            while (b > a && (lp[b - 1] == ' ' || lp[b - 1] == '\t')) b--;
            Str *t = str_new(lp + a, b - a);
            if (!valid_field_value(t)) return bad_request(c, 400, 0), true;
            if (!folds) fold = (Buf){0}, buf_str(&fold, q->h[q->nh - 1].value);
            folds = true;
            if (fold.n) buf_c(&fold, " ");
            buf_str(&fold, t);
            continue;
        }
        if (folds) q->h[q->nh - 1].value = buf_done(&fold), folds = false;
        if (q->nh == MAX_LINES) return bad_request(c, 431, 0), true;
        i64 colon = 0;
        bool spaced = false, same = true, up = true; // same: the name is written as Go writes it (canonical)
        for (; colon < ln && lp[colon] != ':'; colon++) {
            u8 t = tchar[lp[colon]];
            if (!t && lp[colon] != ' ') return bad_request(c, 400, 0), true;
            if (!t) spaced = true;
            if (t & (up ? T_SMALL : T_CAPITAL)) same = false;
            up = lp[colon] == '-';
        }
        if (colon == ln || colon == 0) return bad_request(c, 400, 0), true;
        if (spaced) bad_name = true;
        i64 a = colon + 1, b = ln;
        while (a < b && (lp[a] == ' ' || lp[a] == '\t')) a++;
        while (b > a && (lp[b - 1] == ' ' || lp[b - 1] == '\t')) b--;
        Str *v = str_new(lp + a, b - a);
        if (!valid_field_value(v)) return bad_request(c, 400, 0), true;
        if (q->nh == caph) {
            Header *nh = rt_alloc(sizeof(Header) * caph * 2, SCAN);
            memcpy(nh, q->h, sizeof(Header) * q->nh);
            q->h = nh, caph *= 2;
        }
        q->h[q->nh].key = spaced || same ? str_new(lp, colon) : titled(lp, colon), q->h[q->nh].value = v, q->nh++;
    }
    if (folds) q->h[q->nh - 1].value = buf_done(&fold);
    // the request line: METHOD URI PROTO
    i64 s1 = 0;
    while (s1 < first_n && first_p[s1] != ' ') s1++;
    i64 s2 = s1 + 1;
    while (s2 < first_n && first_p[s2] != ' ') s2++;
    if (s1 >= first_n || s2 >= first_n) return bad_request(c, 400, 0), true;
    q->method = str_new(first_p, s1);
    q->uri = str_new(first_p + s1 + 1, s2 - s1 - 1);
    const u8 *proto = first_p + s2 + 1;
    if (first_n - s2 - 1 != 8 || memcmp(proto, "HTTP/", 5) || proto[6] != '.' || proto[5] < '0' || proto[5] > '9' || proto[7] < '0' || proto[7] > '9')
        return bad_request(c, 400, 0), true;
    q->major = proto[5] - '0', q->minor = proto[7] - '0';
    if (!token(q->method)) return bad_request(c, 400, 0), true;
    Str *u = q->uri, *uhost = 0;
    bool conn_auth = eq_c(q->method, "CONNECT") && u->len > 0 && u->p[0] != '/';
    if (!parse_uri(u->p, u->len, conn_auth, true, &q->rawpath, &q->path, &q->rawquery, &uhost))
        return bad_request(c, 400, 0), true;
    i64 nhost = header_count(q, "Host");
    if (nhost > 1) return bad_request(c, 400, 0), true; // http.ReadRequest
    // the body: chunked or Content-Length (parseTransferEncoding, then fixLength of net/http)
    bool v11 = q->major > 1 || (q->major == 1 && q->minor >= 1);
    i64 nte = v11 ? header_count(q, "Transfer-Encoding") : 0; // HTTP/1.0: ignored
    bool isch = false;
    if (nte > 0) {
        if (nte > 1 || !eqfold(header(q, "Transfer-Encoding"), "chunked")) {
            if (read_limit(c)) return bad_request(c, 431, 0), true;
            queue_raw(c, S("HTTP/1.1 501 Not Implemented\r\nContent-Type: text/plain; charset=utf-8\r\nConnection: close\r\n\r\nUnsupported transfer encoding"), true, false);
            return true;
        }
        isch = true;
    }
    header_del(q, "Transfer-Encoding");
    Str *first_cl = 0;
    for (i64 k = 0; k < q->nh; k++)
        if (eqfold(q->h[k].key, "Content-Length")) {
            Str *t = q->h[k].value;
            if (!first_cl) first_cl = t;
            else if (!strEq(first_cl, t)) return bad_request(c, 400, 0), true;
        }
    i64 clen = 0;
    if (first_cl) {
        if (first_cl->len == 0) return bad_request(c, 400, 0), true;
        u64 v = 0;
        for (i64 k = 0; k < first_cl->len; k++) {
            u8 d = first_cl->p[k];
            if (d < '0' || d > '9' || v > (((u64)1 << 63) - 1 - (u64)(d - '0')) / 10) return bad_request(c, 400, 0), true;
            v = v * 10 + (u64)(d - '0');
        }
        clen = (i64)v;
    }
    if (isch) {
        header_del(q, "Content-Length");
        clen = 0;
    }
    // the checks of net/http's server after http.ReadRequest
    if (q->major != 1) return bad_request(c, 505, "unsupported protocol version"), true;
    if (v11 && nhost == 0 && !eq_c(q->method, "CONNECT")) return bad_request(c, 400, "missing required Host header"), true;
    Str *hhost = nhost ? header(q, "Host") : S("");
    if (nhost && !valid_host(hhost)) return bad_request(c, 400, "malformed Host header"), true;
    q->host = uhost->len ? uhost : hhost;
    if (bad_name) return bad_request(c, 400, "invalid header name"), true;
    Str *expect = header(q, "Expect");
    bool cont = has_token(expect, "100-continue") && v11; // 100 Continue is sent when the route reads the body
    if (expect && expect->len && !has_token(expect, "100-continue")) { // net/http: 417 for any other expectation
        bool head = eq_c(q->method, "HEAD"); // an answer to HEAD without a body has no length in net/http
        queue_raw(c, rt_sprintf("HTTP/1.%d 417 Expectation Failed\r\nConnection: close\r\nDate: %s\r\n%c\r\n", (i64)(v11 ? 1 : 0), rt_http_date(), head ? "" : "Content-Length: 0\r\n"), true, false);
        return true;
    }
    List *allow;
    Route *r = find_route(q, &allow);
    if (workers_n && elsewhere(c, r, isch || clen > 0)) return false;
    Conn before = *c;
    // the body: all of it for a route (up to max_body + 1 kept), else at most 256 KB are taken in
    i64 limit = r ? max_body + 1 : 0;
    Body body = {.left = AT_SIZE};
    const u8 *cl_body_p = 0;
    i64 cl_body_n = 0;
    i64 reqend = end;
    bool close = false;
    if (r && cont && (isch || clen > 0) && !c->cont) {
        queue_raw(c, S("HTTP/1.1 100 Continue\r\n\r\n"), false, false);
        c->cont = true;
    }
    if (isch) {
        if (!r && cont) {
            close = true; // the body is never read
        } else {
            if (!c->body) {
                c->body = rt_alloc(sizeof(Body), SCAN);
                c->body->left = AT_SIZE, c->body_at = end, c->body_limit = limit;
            }
            if (!chunked_on(c)) {
                c->reading = c->body_wait = c->isch_wait = true;
                c->body_need = c->body->left > 0 ? c->body->left : 0;
                return false;
            }
            body = *c->body, c->body = 0; // its bytes are gone from in: the next request begins behind the head
            bool done = body.done || body.err;
            n = c->in.n - c->at;
            if (!done && !c->eof) { // past the limit: answer() drains 100 MB + body.Close() drains up to 256 KB more
                c->ch_excess = body.excess, c->ch_left = body.left, c->ch_budget = (i64)(100 << 20) + (256 << 10) + 1 - (body.total - (max_body + 1));
                c->drain = 1, c->hold = c->chd = true; // until the chunks end (keep-alive), break (close) or budget runs out
            } else
            if (!done) body.err = true, reqend = n; // the body ends early
            if (done && r && body.b.n > max_body && body.total > max_body + 1 + (100 << 20) + (256 << 10)) close = true, c->waitclose = true;
            if (body.err && r && body.b.n > max_body) body.err = false, close = true; // io.ReadAll stopped at the limit first
            if (body.err && !r) close = true;
            if (!r && body.total > 256 << 10) close = true;
        }
    } else if (clen > 0) {
        // net/http's body.Close reads nothing of a body of known length when r.Close (body.closing) is true
        bool closes = req_close(q);
        if (!r && closes) {
            if (q->minor != 0) close = true; // HTTP/1.0: keep-alive is decided by wantsHttp10KeepAlive in respond
        } else if (!r && clen > (wants_close(q) ? (256 << 10) : (256 << 10) - 1)) {
            close = true;
        } else if (!r && cont) { // 100 Continue never sent: net/http answers, then reads the body away and closes
            i64 have = n - end < clen ? n - end : clen;
            reqend = end + have;
            c->drain = clen - have;
            close = true;
        } else {
            // A body over max_body: net/http reads max_body + 1 bytes, answer() drains up to 100 MB,
            // and body.Close() drains up to 256 KB more (< 256 KB for keep-alive; <= 256 KB for non-rClose close).
            bool big = r && clen > max_body && n - end > max_body;
            if (n - end < clen && !c->eof && !big) {
                c->reading = c->body_wait = true;
                c->isch_wait = false;
                i64 target = r && clen > max_body ? max_body + 1 : clen;
                c->body_need = target - (n - end);
                i64 need_cap = c->in.n + c->body_need;
                // at once, but not on the word of many clients that have sent nothing of it yet
                if (need_cap > c->in.cap && need_cap <= (256 << 10) && unfinished + little + need_cap <= eighth() / 4) {
                    i64 want_cap = need_cap + 4096;
                    if (want_cap > (256 << 10)) want_cap = 256 << 10;
                    in_reserve(c, want_cap);
                }
                return false;
            }
            i64 have = n - end < clen ? n - end : clen;
            if (big) {
                i64 extra = req_close(q) ? 0 : (wants_close(q) ? (256 << 10) : (256 << 10) - 1);
                i64 consume = clen - (max_body + 1) <= (100 << 20) + extra ? clen : max_body + 1 + (100 << 20);
                if (have > consume) have = consume;
                if (have < consume && !c->eof) c->drain = consume - have, c->hold = true; // read away, then answer
                if (clen > consume && !req_close(q)) close = true, c->waitclose = true; // tooBig: closeWriteAndWait
            }
            if (have < clen) { // the body ends early: for a route its error (unless the limit came first), for no route one when it is thrown away
                if (r) {
                    body.err = have <= max_body;
                    if (!c->drain && clen - have >= 256 << 10 && !req_close(q)) close = true, c->waitclose = true; // tooBig: closeWriteAndWait
                } else {
                    close = true;
                }
            }
            i64 take = have < limit ? have : limit;
            cl_body_p = p + end;
            cl_body_n = take;
            body.total = have;
            reqend = end + have;
        }
    }
    bool waits = !r && close && !c->drain && !(cont && !isch); // closeWriteAndWait of net/http after a large body that no route takes
    if (!r && clen > 0 && !isch && req_close(q))
        waits = false;
    c->at += reqend;
    c->scanned = c->nl_from = c->hl = c->hj = 0, c->line_seen = false;
    c->served++;
    c->last_post = eq_c(q->method, "POST");
    c->idle_at = 0, c->isch_wait = false, c->body_need = 0;
    c->reading = c->body_wait = c->drain > 0; // the rest of a body has to come within the minute of its request
    c->t0 = !c->drain ? 0 : c->t0 ? c->t0 : now_s();
    c->cont = false;
    // HTTP/1.0: keep-alive as wantsHttp10KeepAlive says (hasToken of the first line), close tokens or not (respond)
    if ((q->minor != 0 && wants_close(q)) || shutting) close = true;
    bool req_head = eq_c(q->method, "HEAD");
    bool req_http10 = q->minor == 0;
    bool req_keep10 = req_http10 && go_has(header(q, "Connection"), "keep-alive");
    if (rec_on && !isch) body.b.p = (u8 *)cl_body_p, body.b.n = cl_body_n;
    i64 rec = c->rec = rec_on ? web_rec(c, q, r, p, end, n, clen, isch, &body, &close) : 0;
    Answer *a;
    if (!r) {
        if (allow) {
            a = json_error(405, S("this method is not allowed here"));
            Buf ab = {0};
            for (i64 k = 0; k < allow->len; k++) {
                if (k) buf_c(&ab, ", ");
                buf_str(&ab, item(allow, k));
            }
            static const Desc sd = {K_STR, 0};
            a->headers = map_new((Desc *)&sd, SCAN, SCAN);
            map_set(a->headers, (u64)S("Allow"), (u64)buf_done(&ab));
        } else {
            a = json_error(404, S("not found"));
        }
        if (c->qhead) {
            queue_answer(c, a, 0, -1, req_head, req_http10, req_keep10, close, false, waits);
        } else {
            respond_flags(c, req_head, req_http10, req_keep10, a, close);
            unread(c, waits);
        }
        return true;
    }
    if (body.err) { // a broken chunked body: what follows is no request (body.Close sets earlyClose -> closeWriteAndWait)
        Answer *ba = json_error(400, S("the body could not be read"));
        if (c->qhead) {
            queue_answer(c, ba, 0, -1, req_head, req_http10, req_keep10, isch || close, isch, false);
        } else {
            if (isch) c->waitclose = true;
            respond_flags(c, req_head, req_http10, req_keep10, ba, isch || close);
        }
        return true;
    }
    q->big = (isch ? body.b.n : cl_body_n) > max_body;
    i64 arena = (r->d->reads & ROUTE_READS) ? rt_arena_begin() : -1;
    struct Begin b = {q, isch && !q->big ? &body.b : 0, cl_body_p, isch || q->big ? 0 : cl_body_n, 0};
    rt_arena_on = arena >= 0;
    Str *msg = rec_on == REC_PLAY ? play_unbegun(rec) : 0;
    if (!msg) msg = tried(begin_route, &b);
    rt_arena_on = false;
    rt_arena_cur = -1;
    if (msg) { // no memory for the body: the route has not begun, and the next request can follow
        if (!rt_is_no_memory(msg)) fail(msg);
        rt_reserve(true);
        err_log(rt_sprintf("%s %s: %s\n", q->method, q->path, msg));
        rt_reserve(false);
        if (rec) rec_unbegun(rec, msg);
        rt_arena_end(arena); // msg can be in it
        if (c->qhead) {
            queue_answer(c, plain_500, 0, -1, req_head, req_http10, req_keep10, close, false, waits);
        } else {
            c->hold_at = c->out.n; // what was ready before goes out at once
            respond_flags(c, req_head, req_http10, req_keep10, plain_500, close);
            unread(c, waits);
        }
        return true;
    }
    Coro *co = b.co;
    co->arena = arena;
    co->arena_on = arena >= 0;
    co->rec = co->rec_now = rec, c->rec = 0;
    co->conn = c;
    co->conn_gen = c->gen;
    co->route = r;
    co->req = q;
    co->req_close = close;
    co->req_waits = waits;
    co->req_head = req_head;
    co->req_http10 = req_http10;
    co->req_keep10 = req_keep10;
    c->active = co;
    i64 began = workers_n ? rt_now() : 0;
    coro_enter(co);
    if (co->done) {
        bool not_here = co->not_here, no_room = co->no_room;
        coro_reap(co);
        if (!not_here) {
            if (workers_n) r->left = 0, workers_took(r - routes, rt_now() - began), workers_did(DID_ANSWER);
            return true;
        }
        r->left++, workers_did(DID_LEAVE);
        c->at = before.at, c->served = before.served, c->last_post = before.last_post, c->t0 = before.t0, c->idle_at = before.idle_at;
        c->pass = 1, c->must = true, c->no_room = no_room;
        if (no_room) had_no_room(r);
        return false;
    }
    // Route suspended (rt_wait / sleep / send): freeze pipelining on c until it finishes.
    c->due = 0; // while it runs nobody waits for the client
    return false;
}

// --- the loop ---

static void conn_make(void *p) {
    i64 fd = (i64)p;
    i64 one = 1;
    // SO_NOSIGPIPE: fails if the client has gone away already, and then the first write would end the program
    // (a request that is played back has no socket)
    if (!L && fd >= 0 && sc(0, 105, fd, 0xffff, 0x1022, (i64)&one, 4, 0) < 0) {
        sclose(fd);
        return;
    }
    if (nconns == capconns) {
        i64 cap = capconns ? capconns * 2 : 64;
        Conn **nc = rt_alloc(8 * cap, SCAN);
        if (nconns) memcpy(nc, conns, 8 * nconns);
        conns = nc, capconns = cap;
    }
    Conn *c = rt_alloc(sizeof(Conn), SCAN);
    c->fd = fd;
    c->idx = nconns;
    c->gen = ++conn_gen_seq;
    c->t0 = now_s(), c->deadline = c->t0 + 10;
    conns[nconns++] = c;
    nonblock(fd);
    sc(208, 105, fd, 6, 1, (i64)&one, 4, 0); // TCP_NODELAY, as Go sets it
    poll_conn(c, true, false, true);
}

enum { IN_ONCE = 65536 };
static u8 *in_tmp; // of on_read, which every connection goes through first; nothing in it is needed once work has begun

// The answer of a service that has no memory for a request. It goes past the buffers, which could need a page. Its text is made
// once for each Date and lies outside of the heap, or many of them would take the last free blocks from the routes. And nothing
// is collected for it: clients that hold all there is could keep the service busy with that.
enum { FULL_DATE = 40 }; // where the Date stands in it
static bool say_full(i64 fd) {
    static u8 text[320];
    static i64 n;
    static const char body[] = "{\"error\": \"no memory for this request at the moment\"}";
    bool was = rt_reserve(true);
    Str *date = rt_http_date();
    if (!n || memcmp(text + FULL_DATE, date->p, date->len) != 0) {
        Str *s = rt_sprintf("HTTP/1.1 503 Service Unavailable\r\nDate: %s\r\nContent-Type: application/json\r\nX-Content-Type-Options: nosniff\r\nContent-Length: %d\r\nConnection: close\r\n\r\n%c", date, (i64)sizeof body - 1, body);
        if (s->len <= (i64)sizeof text) memcpy(text, s->p, s->len), n = s->len;
    }
    rt_reserve(was);
    return (L ? sc(206, 0, fd, (i64)text, n, 0x4000, 0, 0) : sys_write(fd, text, n)) == n; // see flush_conn
}

// Clients that got it may still be sending, so they wait the 500 ms of flush_conn too. But only their files do, here: a Conn for
// each would hold the last pages, which routes need. If there are too many, the oldest goes.
enum { PARTED = 64 };
static struct {
    i64 fd, until;
} parted[PARTED];
static i64 parted_at, parted_n; // the oldest, and how many

static void part_end(void) {
    i64 fd = parted[parted_at].fd;
    for (i64 k = 0; k < 64 && in_tmp && sys_read(fd, in_tmp, IN_ONCE) > 0; k++) {} // see end_linger
    sclose(fd);
    parted_at = (parted_at + 1) % PARTED, parted_n--;
}

static void part(i64 fd) {
    sc(210, 134, fd, 1, 0, 0, 0, 0);
    if (parted_n == PARTED) part_end();
    i64 i = (parted_at + parted_n++) % PARTED;
    parted[i].fd = fd, parted[i].until = now_ms() + 500;
}

static void conn_new(i64 fd) {
    Str *msg = tried(conn_make, (void *)fd);
    if (!msg) return;
    if (!rt_is_no_memory(msg)) fail(msg);
    nonblock(fd);
    if (say_full(fd)) part(fd);
    else sclose(fd);
}

// The next request, the rest of one, or idleness: the time for it begins now.
static void time_next(Conn *c) {
    i64 now = now_s();
    if (c->t0) c->t0 = now;
    else c->idle_at = now;
    c->deadline = now + (!c->t0 ? 120 : c->body_wait ? 60 : 10);
}

// The last answer waits until work has seen the end of the body, as its head may still change (splice_close).
static bool held(Conn *c) { return c->hold && c->drain; }


// Bytes of the client that nobody reads would turn the close into a reset, which can take the answer from a client that has not
// read it yet: true if there are some behind the last request.
static bool leftover(Conn *c) { return !c->eof && sys_read(c->fd, in_tmp, IN_ONCE) > 0; }

// The end of the 500 ms, or sooner if its file is needed: without a reset for what has come by now.
static void end_linger(Conn *c) {
    for (i64 k = 0; k < 64 && sys_read(c->fd, in_tmp, IN_ONCE) > 0; k++) {}
    conn_close_ptr(c);
}

// Writes what can be written; false if the connection is finished and closed.
static bool flush_conn(Conn *c) {
    if (!c || c->closed) return false;
    i64 end = c->out.n; // an answer that waits until a body has been read away stays, but not what is before it
    if (held(c) && !c->qhead && !c->active && c->hold_at < end) end = c->hold_at;
    while (c->sent < end) {
        // a client that went away is no SIGPIPE: MSG_NOSIGNAL on Linux, SO_NOSIGPIPE on macOS
        i64 w = L ? sc(206, 0, c->fd, (i64)(c->out.p + c->sent), end - c->sent, 0x4000, 0, 0) : sys_write(c->fd, c->out.p + c->sent, end - c->sent);
        if (w == -EINTR_) continue;
        if (again(w)) {
            i64 most = now_s() + 120;
            if (!c->due || c->due > most) c->due = most;
            poll_conn(c, c->poll_r, true, false);
            return true;
        }
        if (w <= 0) {
            conn_close_ptr(c);
            return false;
        }
        c->sent += w;
        // A KB that the system takes for the client gives a second more, up to 120 s from now: who takes a few bytes now
        // and then does not hold the connection, and what is to be written, for ever.
        if (c->due) c->paid += w, c->due += c->paid >> 10, c->paid &= 1023;
    }
    if (c->due) c->due = c->paid = 0, time_next(c);
    if (held(c)) {
        if (c->poll_w) poll_conn(c, c->poll_r || !c->active, false, false);
        return true;
    }
    c->out.n = 0, c->sent = 0;
    if (c->out.cap > 1 << 16) c->out = (Buf){0};
    if (c->poll_w) poll_conn(c, c->poll_r || !c->active, false, false); // on_read may have left it alone
    if (c->qhead || c->active) return true; // never close/linger while queued answers or active coroutine remain
    if (c->closing && c->drain && !c->eof) return true; // the rest of the body first
    if (c->closing && !c->waitclose) c->waitclose = leftover(c); // remembered: this may be called again while c waits
    if (c->closing && c->waitclose) { // shut the writing side, read nothing more, close after 500 ms
        sc(210, 134, c->fd, 1, 0, 0, 0, 0);
        unpoll(c);
        c->linger = now_ms() + 500, c->reading = false, conns_wait = true;
        c->in = c->out = (Buf){0}, c->at = 0, c->body = 0; // many that wait must not take the memory from others
        count_in(c);
        return false;
    }
    if (c->closing) {
        conn_close_ptr(c);
        return false;
    }
    if (c->eof && !c->drain && c->in.n == c->at) {
        conn_close_ptr(c);
        return false;
    }
    return true;
}

static void splice_close(Conn *c) {
    if (c->qtail) {
        c->qtail->close = true;
        return;
    }
    if (c->out.n - c->hold_at < 8) return;
    if (memcmp(c->out.p + c->hold_at, "HTTP/1.0", 8) == 0) {
        const char *ka = "\r\nConnection: keep-alive\r\n";
        i64 kn = 26;
        for (i64 i = c->hold_at; i + 4 <= c->out.n; i++) {
            if (memcmp(c->out.p + i, "\r\n\r\n", 4) == 0) return;
            if (i + kn <= c->out.n && memcmp(c->out.p + i, ka, kn) == 0) {
                Buf nb = {0};
                buf_add(&nb, c->out.p, i + 2);
                buf_add(&nb, c->out.p + i + kn, c->out.n - i - kn);
                c->out = nb;
                return;
            }
        }
        return;
    }
    if (memcmp(c->out.p + c->hold_at, "HTTP/1.1", 8) != 0) return;
    for (i64 i = c->hold_at; i + 4 <= c->out.n; i++)
        if (memcmp(c->out.p + i, "\r\n\r\n", 4) == 0) {
            if (i - 28 > c->hold_at && memcmp(c->out.p + i - 28, "\r\nTransfer-Encoding: chunked", 28) == 0) i -= 28; // it stays the last one
            Buf nb = {0};
            buf_add(&nb, c->out.p, i + 2);
            buf_c(&nb, "Connection: close\r\n");
            buf_add(&nb, c->out.p + i + 2, c->out.n - i - 2);
            c->out = nb;
            return;
        }
}

// There is no memory to read a request. 503 is the true answer if no route has begun in this step, no earlier request waits for
// its answer, and what is read is not the rest of a request that has been decided (drain, closing).
static bool refused(Conn *c) {
    if (route_begun || c->closed || c->closing || c->drain || c->active || c->qhead || c->out.n || !say_full(c->fd)) return false;
    unpoll(c);
    part(c->fd);
    c->fd = -1;
    conn_close_ptr(c);
    return true;
}

// Runs a step of the server for a connection. If it finds no memory, that connection ends, and the service goes on.
static void guarded(Conn *c, void (*step)(void *)) {
    route_begun = false;
    Str *msg = tried(step, c);
    if (!msg) return;
    rt_arena_on = false;
    if (!rt_is_no_memory(msg)) fail(msg);
    rt_reserve(true);
    err_log(rt_sprintf("a connection was closed: %s\n", msg));
    if (!refused(c)) conn_close_ptr(c);
    rt_reserve(false);
}

static void work_now(void *p);
static void work(Conn *c) {
    if (c && !c->closed && !c->active) guarded(c, work_now);
}

static void pass_on(Conn *c);
static void work_now(void *p) {
    Conn *c = p;
    c->pass = 0;
    if (c->chd && c->ch_left != 0 && c->ch_budget > 0 && c->ch_left != BROKEN) { // a chunked body (see serve_one)
        Body y = {.left = c->ch_left, .excess = c->ch_excess};
        i64 n = c->in.n - c->at;
        if (y.left > 0 && n > c->ch_budget) n = c->ch_budget;
        c->at += chunks(&y, c->in.p + c->at, n, 0), c->ch_budget -= y.total, c->ch_excess = y.excess;
        c->ch_left = y.err ? BROKEN : y.done && c->ch_budget > 0 ? 0 : y.done ? AT_SIZE : y.left;
    }
    if (c->chd && c->ch_left != 0 && c->ch_budget > 0 && c->ch_left != BROKEN && !c->eof) {
        c->reading = c->body_wait = true, c->t0 = c->t0 ? c->t0 : now_s();
    } else if (c->chd) { // the chunked body is read away: the answer goes
        if (c->ch_left != 0) { // 100 MB + 256 KB (tooBig: closeWriteAndWait) or broken: the answer says Connection: close
            bool was_closing = c->closing || c->stop_read;
            if (c->qtail) c->qtail->waitclose = c->ch_left != BROKEN, c->stop_read = true;
            else c->closing = true, c->waitclose = c->ch_left != BROKEN;
            if (!was_closing) splice_close(c);
        }
        c->drain = 0, c->chd = false, c->ch_left = 0;
    }
    if (c->drain && !c->chd) {
        i64 k = c->in.n - c->at < c->drain ? c->in.n - c->at : c->drain;
        c->at += k, c->drain -= k;
        if (c->drain && !c->eof) c->reading = c->body_wait = true, c->t0 = c->t0 ? c->t0 : now_s();
        else if (c->drain && c->eof) {
            if (c->hold && c->drain >= 256 << 10) {
                bool was_closing = c->closing || c->stop_read;
                if (c->qtail) c->qtail->waitclose = true, c->stop_read = true;
                else c->closing = true, c->waitclose = true;
                if (!was_closing) splice_close(c);
            }
            c->drain = 0;
        }
    }
    if (c->hold && !c->drain) c->hold = c->reading = c->body_wait = false, c->t0 = c->idle_at = 0; // the body is read away
    if (c->body && !chunked_on(c)) c->body_need = c->body->left > 0 ? c->body->left : 0;
    else
        while (!full(c) && !c->closed && !c->closing && !c->stop_read && !c->drain && !c->active && serve_one(c)) {
            if (c->in.n > c->at && turn_over()) { // the others first
                if (ready(c)) c->pending_work = conns_wait = true;
                break;
            }
        }
    if (c->closed) return;
    if (c->at > 0 && (c->at == c->in.n || c->at > (1 << 16))) { // compact or drop what was used
        i64 rest = c->in.n - c->at;
        if (c->in.cap <= (256 << 10)) {
            if (rest) memmove(c->in.p, c->in.p + c->at, (size_t)rest);
            c->in.n = rest, c->at = 0;
            if (!rest && c->in.cap > IN_KEEP) {
                if (c->in.cap > in_spare.cap) in_spare = c->in;
                c->in = (Buf){0};
            }
        } else {
            Buf nb = {0};
            if (rest) buf_add(&nb, c->in.p + c->at, rest);
            c->in = nb, c->at = 0;
        }
    }
    count_in(c);
    // net/http: ReadHeaderTimeout 10 s and ReadTimeout 1 min from the start of a request (the first one
    // at the accept, later ones when 4 bytes of them have come), IdleTimeout 2 min in between
    bool need_t0 = !c->t0 && c->in.n - c->at >= 4;
    if (need_t0 || c->idle_at == 0) {
        i64 now = now_s();
        if (need_t0) c->t0 = now;
        if (c->idle_at == 0) c->idle_at = now;
    }
    c->deadline = c->t0 ? c->t0 + (c->body_wait ? 60 : 10) : c->idle_at + 120;
    if (shutting && !c->reading && !c->active && !c->qhead && c->out.n == 0) c->closing = true;
    if (!c->active || !c->active->wait_write) {
        bool was = full(c);
        bool open = flush_conn(c);
        if (open && c->pass && !c->out.n) return pass_on(c); // else when its answers are written: then the loop comes here again
        if (open && was && !full(c) && ready(c)) c->pending_work = conns_wait = true; // no event would come for it
    }
}

static bool enough_behind(Conn *c) {
    count_in(c);
    i64 have = c->in.n - c->at;
    return have >= 65536 || (have && (behind > eighth() || rt_held + (u64)eighth() / 4 > rt_limit));
}

static void on_read_active(Conn *c, bool err_hup) {
    Coro *co = c->active;
    if (!co) return;
    if (co->is_events) {
        if (err_hup) {
            c->eof = true, co->write_err = true, co->client_gone = true, co->wake_now = true;
            poll_none(c);
            return;
        }
        u8 tmp[4096];
        for (;;) {
            if (enough_behind(c)) { // the rest is read after the stream; a client that goes away is noticed by writing
                poll_conn(c, false, c->poll_w, false);
                return;
            }
            i64 r = sys_read(c->fd, tmp, sizeof tmp);
            if (r == -EINTR_) continue;
            if (again(r)) break;
            if (r <= 0) {
                c->eof = true, co->client_gone = true, co->wake_now = true;
                if (r < 0) co->write_err = true;
                poll_conn(c, false, c->poll_w, false);
                return;
            }
            buf_add(&c->in, tmp, r);
            if (r < (i64)sizeof tmp) break;
        }
        count_in(c);
        return;
    }
    // Non-Events route waiting: freeze pipelining, detect disconnect cleanly.
    if (err_hup) {
        conn_close_ptr(c);
        return;
    }
    u8 tmp[4096];
    for (;;) {
        if (enough_behind(c)) {
            poll_conn(c, false, c->poll_w, false);
            return;
        }
        i64 want = 65536 - (c->in.n - c->at);
        if (want > (i64)sizeof tmp) want = (i64)sizeof tmp;
        i64 r = sys_read(c->fd, tmp, want);
        if (r == -EINTR_) continue;
        if (again(r)) break;
        if (r == 0) {
            c->eof = true; // may be SHUT_WR while client waits for response: pause READ until route finishes
            poll_conn(c, false, c->poll_w, false);
            return;
        }
        if (r < 0) {
            conn_close_ptr(c);
            return;
        }
        buf_add(&c->in, tmp, r);
        if (r < want) break;
    }
    count_in(c);
}

static void on_more(void *c) { on_read_active(c, false); }

// Answers wait for the disk, and this connection has nothing to say that can be used before they are gone. The socket must
// not wake the loop for it again and again. flush_queued listens again.
static bool deaf(Conn *c) { return c->qhead && (c->eof || (!c->drain && (c->closing || c->stop_read || full(c)))); }

static void on_read(void *p) {
    Conn *c = p;
    if (deaf(c)) {
        poll_conn(c, false, c->poll_w, false);
        return;
    }
    if (full(c) && !c->drain) { // flush_conn reads again when all is written
        poll_conn(c, false, true, false);
        return;
    }
    // not on the stack: what earlier calls have left there would stay alive in the part that is not written
    if (!in_tmp && !(in_tmp = sys_mmap(IN_ONCE))) failc("out of memory");
    u8 *tmp = in_tmp;
    i64 total_read = 0, served = c->served;
    for (;;) {
        if (c->closed || c->active || c->pending_work) return;
        if ((c->closing || c->stop_read) && !c->drain) {
            if (c->poll_w) poll_conn(c, false, true, false); // what still comes would wake the loop until the client reads
            break;
        }
        if (!small(c) && no_room(c)) break; // a small one that is here as a whole passes always
        i64 want;
        if (c->drain && !c->chd) {
            if (c->drain < 4096) want = 4096;
            else if (c->drain < IN_ONCE + 8192) want = c->drain < 8192 ? c->drain : 8192;
            else want = IN_ONCE;
        } else if (c->chd) {
            if (c->ch_left > 0) {
                i64 lim = c->ch_left < c->ch_budget ? c->ch_left + 2 : c->ch_budget;
                want = lim < IN_ONCE ? lim : IN_ONCE;
                if (want <= 0) want = 1;
            } else {
                want = 4096;
            }
        } else if (c->body_wait) {
            if (!c->isch_wait) {
                if (c->body_need < 4096) want = 4096;
                else if (c->body_need > IN_ONCE && c->body_need < IN_ONCE + 4096) want = 32768;
                else want = c->body_need < IN_ONCE ? c->body_need : IN_ONCE;
            } else {
                want = c->body_need > 4096 ? (c->body_need < IN_ONCE ? c->body_need : IN_ONCE) : 4096;
            }
        } else {
            // Read to 4,096-byte boundaries for headers, matching net/http's bufio.Reader, so that
            // unread bytes past a rejected or closing request and the 1 MB + 4 KB read limit match Go.
            i64 have = c->in.n - c->at;
            want = 4096 - (have & 4095);
            if (have < MAX_HEADER && have + want > MAX_HEADER) want = MAX_HEADER - have;
        }
        bool direct = !c->drain && c->in.cap - c->in.n >= want;
        i64 r = sys_read(c->fd, direct ? c->in.p + c->in.n : tmp, want);
        if (r == -EINTR_) continue;
        if (again(r)) break;
        if (r <= 0) {
            c->eof = true;
            work(c);
            if (c->poll_w && !c->active && !c->linger) poll_conn(c, false, true, false); // so would the end of what it sends
            break;
        }
        total_read += r;
        if (direct) {
            c->in.n += r;
            if (!c->chd && c->body_wait && !c->isch_wait) {
                c->body_need -= r;
                if (c->body_need > 0) {
                    if (r < want || total_read >= MAX_HEADER + (4 << 20)) break;
                    continue;
                }
            }
        } else if (c->drain && !c->chd && c->in.n == c->at) {
            i64 k = r < c->drain ? r : c->drain;
            c->drain -= k;
            if (r > k) buf_add(&c->in, tmp + k, r - k);
            if (c->drain > 0) {
                if (r < want || total_read >= MAX_HEADER + (4 << 20)) break;
                continue;
            }
        } else if (!c->chd && c->body_wait && !c->isch_wait) {
            buf_add(&c->in, tmp, r);
            c->body_need -= r;
            if (c->body_need > 0) {
                if (r < want || total_read >= MAX_HEADER + (4 << 20)) break;
                continue;
            }
        } else {
            buf_add(&c->in, tmp, r);
        }
        work(c);
        if (c->closed || c->active) return;
        if ((c->closing || c->stop_read) && !c->drain) return;
        if (full(c) || c->pending_work) break;
        if (r < want || total_read >= MAX_HEADER + (4 << 20)) break; // what is left wakes the loop again
        if (c->served != served && turn_over()) break; // not in the middle of a request: a body in chunks comes in many small pieces
    }
    if (c->closed || c->active || c->pending_work) return; // whole requests that wait for their turn are no unfinished ones
    no_room(c);
    if (!c->closed && !c->active && !c->qhead && !c->pending_work && c->eof && c->out.n == 0 && !c->linger) conn_close_ptr(c);
    else if (!c->closed && deaf(c)) poll_conn(c, false, c->poll_w, false);
}

// After a route or an answer that others had to wait for: the next request. If it is not whole, there has to be room for it from
// now on; if there is none, the rest may have come already.
static void look_again(void *p) {
    if (no_place(p)) on_read(p);
}
static void go_on(Conn *c) {
    work(c);
    if (!c->closed) guarded(c, look_again);
}

static void finish_coro(Coro *co, bool run_next) {
    Conn *resume_c = (co->kind == CORO_ROUTE && conn_alive(co->conn, co->conn_gen)) ? co->conn : 0;
    coro_reap(co);
    if (!resume_c || resume_c->closed) return;
    count_in(resume_c);
    time_next(resume_c); // not from the start of a route that waited long
    if (!resume_c->eof && !resume_c->poll_r) poll_conn(resume_c, true, resume_c->poll_w, false);
    if (!flush_conn(resume_c)) return;
    if (ready(resume_c)) {
        if (run_next) go_on(resume_c);
        else resume_c->pending_work = conns_wait = true;
    }
}

// A client that gets no answer, because nobody knows a true one: what came before is sent, then the connection ends. A route
// that still writes to it is told that the client has gone.
static void last_words(Conn *c) {
    for (RespQ *q = c->qhead; q; q = q->next)
        if (!q->is_raw && q->arena >= 0) rt_arena_end(q->arena);
    c->qhead = c->qtail = 0, c->queued = 0;
    Coro *co = c->active;
    if (co) co->write_err = co->client_gone = co->wake_now = true, co->conn_gen = -1;
    c->active = 0, c->closing = true;
    flush_conn(c);
}

static void respond_queued(void *p) {
    RespQ *q = p;
    q->conn->rec = q->rec;
    respond_flags(q->conn, q->head, q->http10, q->keep10, q->a, q->close);
}

static void raw_queued(void *p) {
    RespQ *q = p;
    out_add(q->conn, q->raw);
}
static void flush_queued(Conn *c, i64 synced, bool lost_pass, bool run_next) {
    if (!c || c->closed || !c->qhead) return;
    while (c->qhead && (lost_pass || c->qhead->wait <= synced)) {
        RespQ *q = c->qhead;
        c->qhead = q->next, c->queued -= q->size;
        if (!c->qhead) c->qtail = 0;
        if (q->is_raw) {
            q->conn = c;
            if (tried(raw_queued, q)) return last_words(c);
            if (q->waitclose) c->waitclose = true;
            if (q->close) c->closing = true;
        } else {
            Answer *a = q->a;
            if (lost_pass && rt_data_lost && rt_data_lost(q->wait)) {
                if (rt_data_in_doubt && rt_data_in_doubt()) { // a power loss may bring the change back: no answer is the only true one
                    for (; q; q = q->next) // nor for those after it, or the client would take theirs for this one
                        if (!q->is_raw && q->arena >= 0) rt_arena_end(q->arena);
                    c->qhead = c->qtail = 0, c->queued = 0;
                    last_words(c);
                    return;
                }
                a = plain_500;
            }
            c->hold_at = c->out.n;
            q->a = a, q->conn = c;
            Str *why = tried(respond_queued, q);
            if (why && (q->head || a->body->len <= LARGE) && rt_room_to_answer()) { // its few KB may go beyond the limit, as the text of an error may
                c->out.n = c->hold_at;
                rt_reserve(true);
                if (!tried(respond_queued, q)) why = 0;
                rt_reserve(false);
            }
            if (why) { // there is no memory for the answer
                bool was = rt_reserve(true);
                err_log(rt_sprintf("%s: %s\n", S(worker_me ? "an answer was refused" : "a connection was closed"), why));
                if (worker_me) c->out.n = c->hold_at, q->a = plain_500, why = tried(respond_queued, q); // in main it may be that of a change, which is done
                rt_reserve(was);
            }
            if (q->arena >= 0) rt_arena_end(q->arena);
            if (why) return last_words(c);
            if (q->waitclose) c->waitclose = true;
            unread(c, q->waits);
        }
    }
    if (!flush_conn(c)) return;
    if (!c->poll_r && !c->poll_w && !c->active && !deaf(c)) poll_conn(c, true, false, false);
    if (ready(c)) {
        if (run_next) go_on(c);
        else c->pending_work = conns_wait = true;
    }
}

static void sync_and_flush(void) {
    if (!rt_data_sync) return;
    i64 synced = rt_data_sync();
    turn = rt_now(); // the time of the disk is nobody's turn, or a slow one would sync each request in a row alone
    if (rec_on && synced != last_synced) rec_sync(synced == -1);
    if (synced == -1) {
        for (i64 i = nconns - 1; i >= 0; i--)
            if (i < nconns) flush_queued(conns[i], 0, true, false);
        // Before running any new route, resume every suspended coroutine (table.h & wait.h)
        Str *why = S(DATA_GONE);
        for (Coro *co = coro_all, *next; co; co = next) {
            next = co->next;
            if (co->wait_sync) {
                co->sync_lost = rt_data_lost && rt_data_lost(co->sync_seq);
                co->wait_sync = false;
                if (co->sync_lost && !co->sync_fetch && rt_data_in_doubt && rt_data_in_doubt() && conn_alive(co->conn, co->conn_gen))
                    last_words(co->conn); // a route that waits in fetch has changed nothing itself: its 500 is true
                coro_enter(co);
                if (co->done) finish_coro(co, false);
            } else if (co->waiting || co->wait_write) {
                co->wait_res = -1;
                co->cancel_why = why;
                rt_wait_why = why;
                co->wait_write = false;
                coro_enter(co);
                if (co->done) finish_coro(co, false);
            }
        }
        return;
    }
    last_synced = synced;
    for (i64 i = conns_wait ? nconns - 1 : -1; i >= 0; i--)
        if (i < nconns) flush_queued(conns[i], synced, false, true);
    for (Coro *co = coro_all, *next; co; co = next) {
        next = co->next;
        if (co->wait_sync && co->sync_seq <= synced && (co->sync_fetch || !conn_alive(co->conn, co->conn_gen) || !co->conn->qhead)) {
            co->wait_sync = false;
            coro_enter(co);
            if (co->done) finish_coro(co, true);
        }
    }
}

// Without a free file descriptor a connection stays in the queue and would wake the loop again and again: the socket
// is left alone for a moment (net/http waits too).
static i64 listen_again; // when it is looked at again, in ms; 0: it is

static void listen_poll(bool on) {
    if (L) {
        EpollEvent ev = {1, TAG_LISTEN};
        sc(21, 0, poll_fd, on ? 1 : 2, listen_fd, (i64)&ev, 0, 0);
    } else {
        i64 e[4];
        kev_u(e, listen_fd, -1, on ? 1 : 2, TAG_LISTEN); // EV_ADD, EV_DELETE
        sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
    }
}

// As Go does at the start of a program: the soft limit of open files becomes the hard one.
static void more_files(void) {
    u64 l[2], per = 0;
    if (sys_call(163, 194, L ? 7 : 8, (i64)l, 0, 0, 0, 0) < 0 || l[0] >= l[1]) return;
    u64 want[2] = {l[1], l[1]};
    if (!L) {
        i64 n = 4;
        sys_darwin(274, (i64)"kern.maxfilesperproc", 20, (i64)&per, (i64)&n, 0, 0); // sysctlbyname
        if (per && want[0] > per) want[0] = per;
    }
    sys_call(164, 195, L ? 7 : 8, (i64)want, 0, 0, 0, 0);
}

// No file is free for a new client: those that have their answer and only wait to be closed give theirs back. True if there were some.
static bool give_way(void) {
    bool any = parted_n > 0;
    while (parted_n > 0) part_end();
    for (i64 i = nconns - 1; i >= 0; i--)
        if (conns[i]->linger) end_linger(conns[i]), any = true;
    return any;
}

static void accept_all(void) {
    static bool late;
    if (workers_n && !late && !workers_least()) { // all have been woken: who has fewer connections goes first
        listen_poll(false), listen_again = now_ms() + 1, late = true;
        return;
    }
    late = false;
    for (;;) {
        i64 fd = L ? sc(242, 0, listen_fd, 0, 0, 0x800 | 0x80000, 0, 0) : sc(0, 30, listen_fd, 0, 0, 0, 0, 0);
        if (fd == -EINTR_) continue;
        if (fd == -24 || fd == -23) { // EMFILE, ENFILE
            if (give_way()) continue;
            listen_poll(false), listen_again = now_ms() + 50;
        }
        if (fd < 0) return;
        conn_new(fd);
        if (workers_n) return workers_count(nconns); // the next one may be for somebody else
    }
}

static void new_poll(void) { poll_fd = L ? sc(20, 0, 0x80000, 0, 0, 0, 0, 0) : sc(0, 362, 0, 0, 0, 0, 0, 0); }

// macOS: takes a stop signal that waits for the program, 0 if there is none. A blocked signal goes on waiting after kqueue has told of it.
static i64 sig_take(void) {
    u32 mask = (1 << (2 - 1)) | (1 << (15 - 1)), waits = 0, sig = 0;
    sc(0, 52, (i64)&waits, 0, 0, 0, 0, 0); // sigpending
    if (waits & mask) sc(0, 330, (i64)&mask, (i64)&sig, 0, 0, 0, 0); // __sigwait
    return sig;
}

static void sigs(void) {
    u64 mask = (1 << (2 - 1)) | (1 << (15 - 1)); // SIGINT, SIGTERM
    if (L) {
        sc(135, 0, 0, (i64)&mask, 0, 8, 0, 0); // rt_sigprocmask(SIG_BLOCK)
        sig_fd = sc(74, 0, -1, (i64)&mask, 8, 0x800 | 0x80000, 0, 0);
        EpollEvent ev = {1, TAG_SIG};
        sc(21, 0, poll_fd, 1, sig_fd, (i64)&ev, 0, 0);
    } else {
        u32 m = (u32)mask;
        sc(0, 48, 1, (i64)&m, 0, 0, 0, 0); // sigprocmask(SIG_BLOCK)
        i64 e[8];
        kev_u(e, 2, -6, 1, TAG_SIG), kev_u(e + 4, 15, -6, 1, TAG_SIG); // EVFILT_SIGNAL
        sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
        i64 early = sig_take(); // it came after an earlier serve(): kqueue tells only of those that come from now on
        if (early) sc(0, 37, sc(0, 20, 0, 0, 0, 0, 0, 0), early, 1, 0, 0, 0); // kill(getpid(), early)
    }
}

// net.Listen("tcp", host:port); fails as Go would: "listen tcp 127.0.0.1:8080: bind: address already in use"
static void listen_on(i64 port, Str *host) {
    u8 sa[32] = {0};
    i64 salen, fam;
    Str *addr = rt_sprintf("%s:%d", host, port);
    bool any = host->len == 0, v6 = false;
    u8 ip[16] = {0};
    if (eqfold(host, "localhost")) host = S("127.0.0.1");
    if (!any) {
        i64 parts = 0, v = 0, k = 0;
        bool ok = true;
        for (i64 i = 0; i <= host->len && ok; i++) {
            if (i == host->len || host->p[i] == '.') {
                if (k == 0 || v > 255 || parts == 4) ok = false;
                else ip[parts++] = (u8)v;
                v = 0, k = 0;
            } else if (host->p[i] >= '0' && host->p[i] <= '9') {
                v = v * 10 + (host->p[i] - '0'), k++;
            } else {
                ok = false;
            }
        }
        if (!ok || parts != 4) {
            if (host->len == 2 && host->p[0] == ':' && host->p[1] == ':') any = true, v6 = true;
            else if (host->len == 3 && memcmp(host->p, "::1", 3) == 0) v6 = true, ip[15] = 1;
            else failf("listen tcp %s: native: host names and addresses other than IPv4, localhost, :: and ::1 are not supported yet", addr);
            addr = rt_sprintf("[%s]:%d", host, port);
        }
    }
    if (any) addr = rt_sprintf(":%d", port), v6 = true;
    if (v6) {
        fam = L ? 10 : 30;
        salen = 28;
        if (L) *(u16 *)sa = (u16)fam;
        else sa[0] = 28, sa[1] = (u8)fam;
        sa[2] = (u8)(port >> 8), sa[3] = (u8)port;
        memcpy(sa + 8, ip, 16);
    } else {
        fam = 2;
        salen = 16;
        if (L) *(u16 *)sa = 2;
        else sa[0] = 16, sa[1] = 2;
        sa[2] = (u8)(port >> 8), sa[3] = (u8)port;
        memcpy(sa + 4, ip, 4);
    }
    listen_fd = L ? sc(198, 0, fam, 1 | 0x800 | 0x80000, 6, 0, 0, 0) : sc(0, 97, fam, 1, 6, 0, 0, 0);
    if (listen_fd < 0) failf("listen tcp %s: socket: %s", addr, rt_errno_text(-listen_fd));
    i64 one = 1, zero = 0;
    sc(208, 105, listen_fd, L ? 1 : 0xffff, L ? 2 : 4, (i64)&one, 4, 0); // SO_REUSEADDR
    if (v6) sc(208, 105, listen_fd, 41, L ? 26 : 27, (i64)&zero, 4, 0); // IPV6_V6ONLY off: both kinds
    if (port < 0 || port > 65535) failf("listen tcp %s: address %d: invalid port", addr, port);
    i64 r = sc(200, 104, listen_fd, (i64)sa, salen, 0, 0, 0);
    // The readers of a program that was killed end a moment after it
    for (i64 i = 0; r == -(L ? 98 : 48) && i < 50 && workers_wanted() > 1; i++) rest_a_moment(), r = sc(200, 104, listen_fd, (i64)sa, salen, 0, 0, 0);
    if (r < 0) failf("listen tcp %s: bind: %s", addr, rt_errno_text(-r));
    r = sc(201, 106, listen_fd, 4096, 0, 0, 0, 0);
    if (r < 0) failf("listen tcp %s: listen: %s", addr, rt_errno_text(-r));
    if (!L) nonblock(listen_fd);
}

static void start_everys(Everys *es) {
    neverys = 0, everys_st = 0;
    if (!es || es->n <= 0) return;
    everys_st = rt_alloc(sizeof(EveryState) * es->n, SCAN);
    neverys = es->n;
    for (i64 i = 0; i < es->n; i++) {
        f64 secs = es->e[i].period();
        if (!(secs > 0.0) || secs > 1e9)
            failf("every (%s): the period must be more than 0 seconds, not %s", es->e[i].at, formatFloat(secs, 'g', -1));
        i64 pns = (i64)(secs * 1e9);
        if (pns < 1) pns = 1;
        everys_st[i].d = &es->e[i];
        everys_st[i].period_ns = pns;
        everys_st[i].next_ns = rt_now() + pns;
        everys_st[i].active = 0;
    }
}

i64 file_exists(Str *path);
void make_dir(Str *path);

static Routes *call_routes_src;

#include "webplay.h"
#include "webwork.h"

static i64 stop_at_ns;
static void stop_serving(void) {
    if (shutting) return;
    shutting = true;
    if (rec_on) rec_stop();
    if (!worker_me) workers_stop();
    stop_at_ns = rt_now() + 1000000000LL;
    if (listen_fd >= 0) sclose(listen_fd), listen_fd = -1;
    // End `-> Events` streams immediately on SIGTERM (runtime/web.go's closeStream)
    for (Coro *co = coro_all; co; co = co->next)
        if (co->is_events) co->wake_now = true;
    for (i64 i = nconns - 1; i >= 0; i--)
        if (!conns[i]->reading && conns[i]->out.n == 0 && !conns[i]->active && !conns[i]->qhead) conn_close_ptr(conns[i]);
}

// serve_(port, data, max_body, host) with the routes and every blocks of the program
void web_serve(i64 port, Str *data, i64 maxBody, Str *host, Routes *rs, Everys *es) {
    if (rt_in_test) failc("serve() does not run in a test: reach the routes with call(method, path)");
    tables_start();
    conns = 0, nconns = capconns = 0;
    coro_all = 0, coro_cur = 0, ncoros = 0;
    stack_give_n = 0, in_spare = (Buf){0};
    everys_st = 0, neverys = 0;
    shutting = false, stop_expired = false, last_synced = 0;
    more_files();
    listen_again = 0;
    listen_fd = -1, poll_fd = -1, sig_fd = -1;
    if (rec_on) data = rec_serve(data);
    if (rt_data_open) rt_data_open(data);
    else make_dir(data);
    if (rec_on) rec_opened();
    start_everys(es);
    if (rec_on) rec_loop();
    flushOut();
    prepare_routes(rs);
    call_routes_src = rs;
    max_body = maxBody;
    if (rec_on == REC_PLAY) {
        rt_gc_for(RT_SERVER);
        web_play();
        rt_gc_for(RT_PROGRAM);
        return;
    }
    listen_on(port, host);
#ifdef ZEPTO_RUNTIME_TESTS
    pos_look(); // the same clock in all processes
#endif
    new_poll();
    sigs(); // before the fork: clients can already connect, and who does may also stop the service
    workers_start(beside_main);
    if (worker_me) new_poll(), view_reader(worker_me), workers_hello();
    if (workers_n) poll_peer(0, true), poll_reads(workers_bell(), TAG_BELL);
    poll_reads(listen_fd, TAG_LISTEN);
    i64 data_fd = rt_data_fd ? rt_data_fd() : -1; // the journal process
    poll_reads(data_fd, TAG_DATA);
    main_gc_stack.hi = rt_stack_hi;
    main_gc_stack.saved_sp = 0;
    rt_gc_stack_add(&main_gc_stack);
    rt_gc_for(RT_SERVER);
    i64 (*saved_wait_loop)(FdWait *, i64, i64) = rt_wait_loop;
    i64 (*saved_fetch_changed)(void) = rt_fetch_changed;
    rt_wait_loop = web_wait;
    rt_fetch_changed = web_fetch_changed, rt_fetch_stored = web_fetch_stored;
    pw_may_leave = web_may_leave, pw_leave = web_leave;
    stop_at_ns = 0;
    i64 now_ns = rt_now(), limits_at = 0;
    if (worker_me) on_peer(0, false); // what has come together with the first message
    for (;;) {
        if (shutting) {
            bool busy = ncoros > 0;
            for (i64 i = 0; i < nconns && !busy; i++)
                busy = conns[i]->reading || conns[i]->out.n > 0 || conns[i]->active != 0 || conns[i]->qhead != 0;
            if (workers_n && (worker_me ? !peer_has_all(0) : workers_left())) busy = true; // what readers have read of requests for main is answered, too
            if (!busy) break;
            if (now_ns >= stop_at_ns) { // srv.Shutdown 1 s deadline expired: cancel remaining coroutines
                stop_expired = true;
                Str *why = S("the service stops");
                for (i64 guard = 0; coro_all && guard < 100000; guard++) {
                    Coro *co = coro_all;
                    co->wait_res = -1;
                    co->cancel_now = true;
                    co->cancel_why = why;
                    rt_wait_why = why;
                    co->wait_write = false;
                    co->wait_sync = false;
                    co->sync_lost = true;
                    coro_enter(co);
                    if (co->done) coro_reap(co);
                }
                break;
            }
        }
        // Compute earliest wakeup deadline across coroutines, every timers, lingering closes, SIGTERM, and queued answers
        i64 wait_ns = hash_first ? 0 : 1000000000LL;
        i64 ms_now = now_ns / 1000000;
        if (listen_again && listen_fd >= 0) {
            if (ms_now >= listen_again) listen_again = 0, listen_poll(true);
            else if (wait_ns > (listen_again - ms_now) * 1000000LL) wait_ns = (listen_again - ms_now) * 1000000LL;
        }
        bool some = false, on_way = rt_data_rest && rt_data_rest(); // answers wait for the journal process, and it will wake this loop
        for (i64 i = 0; conns_wait && i < nconns; i++) {
            Conn *c = conns[i];
            if (c->qhead || c->pending_work) some = true;
            if ((c->qhead && !on_way) || c->pending_work) { wait_ns = 0; break; }
            if (c->linger) {
                i64 rem = (c->linger - ms_now) * 1000000LL;
                if (rem < wait_ns) wait_ns = rem;
                some = true;
            }
        }
        conns_wait = some;
        if (parted_n > 0 && wait_ns > (parted[parted_at].until - ms_now) * 1000000LL) wait_ns = (parted[parted_at].until - ms_now) * 1000000LL;
        if (shutting) {
            i64 rem = stop_at_ns - now_ns;
            if (rem < wait_ns) wait_ns = rem;
        }
        for (Coro *co = coro_all; co && wait_ns > 0; co = co->next) {
            if (co->wait_sync ? !on_way : co->wake_now) {
                wait_ns = 0;
            } else if (co->waiting || co->wait_write) {
                i64 rem = co->until_ns - now_ns;
                if (rem < wait_ns) wait_ns = rem;
            }
        }
        if (!shutting) {
            for (i64 i = 0; i < neverys && wait_ns > 0; i++)
                if (!everys_st[i].active) {
                    i64 rem = everys_st[i].next_ns - now_ns;
                    if (rem < wait_ns) wait_ns = rem;
                }
        }
        if (wait_ns < 0) wait_ns = 0;
        i64 evs[256 * 4];
        i64 n;
        if (L) {
            i64 tms = wait_ns == 0 ? 0 : (wait_ns + 999999) / 1000000;
            if (tms > 1000) tms = 1000;
            n = sc(22, 0, poll_fd, (i64)evs, 256, tms, 0, 8); // epoll_pwait
        } else {
            i64 ts[2] = {wait_ns / 1000000000LL, wait_ns % 1000000000LL};
            n = sc(0, 363, poll_fd, 0, 0, (i64)evs, 256, (i64)ts);
        }
        if (n == 0) stack_pool_trim_idle();
        turn_events = n;
        if (workers_n) workers_count(nconns), memory_turn(n == 0 && wait_ns == 1000000000LL), poll_peers();
        i64 woke = turn = rt_now();
        for (i64 k = 0; k < n; k++) {
            u64 tag;
            bool rd = false, wr = false, err_hup = false;
            i64 wready = 0;
            if (L) {
                EpollEvent *e = (EpollEvent *)evs + k;
                tag = e->data;
                u32 ev = e->events;
                rd = (ev & (1 | 8 | 16 | 0x2000)) != 0;
                wr = (ev & 4) != 0;
                err_hup = (ev & (8 | 16)) != 0; // EPOLLERR | EPOLLHUP (not EPOLLRDHUP alone)
                wready = (ev & 1 ? WAIT_READ : 0) | (ev & 4 ? WAIT_WRITE : 0);
                if (ev & ~(u32)(1 | 4)) wready = WAIT_READ | WAIT_WRITE;
            } else {
                i64 *e = evs + 4 * k;
                short filt = (short)(e[1] & 0xffff);
                u16 flags = (u16)((u64)e[1] >> 16);
                u32 fflags = (u32)((u64)e[1] >> 32);
                tag = filt == -6 ? TAG_SIG : (u64)e[3];
                rd = filt == -1;
                wr = filt == -2;
                err_hup = (flags & 0x4000) != 0 || ((flags & 0x8000) != 0 && fflags != 0);
                wready = filt == -1 ? WAIT_READ : (filt == -2 ? WAIT_WRITE : 0);
                if (flags & (0x4000 | 0x8000)) wready = WAIT_READ | WAIT_WRITE;
            }
            if (tag == TAG_SIG) {
                if (L) {
                    u8 info[128];
                    sys_read(sig_fd, info, sizeof info);
                } else {
                    while (sig_take()) {}
                }
                stop_serving();
                continue;
            }
            if ((tag & 255) == TAG_PEER) {
                on_peer((i64)(tag >> 8), wr);
                continue;
            }
            if (tag == TAG_LISTEN) {
                if (!shutting) accept_all();
                continue;
            }
            if (tag == TAG_DATA) {
                rt_data_news();
                continue;
            }
            if (tag == TAG_BELL) {
                memory_rung();
                continue;
            }
            if ((tag & 3) == TAG_WAIT) {
                WaitSlot *ws = (WaitSlot *)(tag & ~(u64)3);
                if (ws->active && ws->coro && ws->coro->waiting) {
                    Coro *co = ws->coro;
                    for (i64 i = 0; i < co->wait_n; i++)
                        if (co->wait_w[i].fd == ws->fd) co->wait_w[i].ready |= wready & co->wait_w[i].want;
                    co->wake_now = true;
                }
                continue;
            }
            Conn *c = (Conn *)tag;
            if (!c || c->closed) continue;
            if (wr && !c->closed) {
                if (c->active && c->active->wait_write) {
                    if (!stream_flush_nb(c)) {
                        c->eof = true, c->active->write_err = true, c->active->client_gone = true, c->active->wait_write = false, c->active->wake_now = true;
                        poll_conn(c, c->poll_r, false, false);
                    } else if (c->sent == c->out.n) {
                        poll_conn(c, c->poll_r, false, false);
                        c->active->wait_write = false, c->active->wake_now = true;
                    }
                } else {
                    if (flush_conn(c) && c->out.n == 0 && ready(c)) go_on(c);
                }
            }
            if (rd && !c->closed) {
                if (c->active && err_hup) on_read_active(c, true);
                else if (err_hup && c->qhead) conn_close_ptr(c); // nobody is there to get the answers
                else guarded(c, c->active ? on_more : on_read);
            }
        }
        // Kick any deferred pipelined work (e.g., after data_sync == -1 finished resuming paused coroutines)
        // They take turns, so that a new client does not wait for one request of each: at least one, more while this turn is young,
        // or as long as the new events took, as a stream of those would leave next to nothing for them. But at most 0.2 s.
        static i64 at;
        bool any = false;
        i64 since = rt_now(), share = since - turn < 200000000 ? since - turn : 200000000;
        for (i64 k = conns_wait ? nconns : 0; k > 0 && nconns > 0 && !(any && turn_over() && rt_now() - since > share); k--) {
            if (--at < 0 || at >= nconns) at = nconns - 1;
            Conn *c = conns[at];
            if (!c->pending_work) continue;
            c->pending_work = false;
            if (ready(c)) go_on(c), any = true;
        }
        // Resume ready coroutines (ready fds, timers, stream write completions, disconnects, SIGTERM on Events)
        now_ns = rt_now();
        for (Coro *co = coro_all, *next; co; co = next) {
            next = co->next;
            if (co->wait_sync) continue;
            bool go = co->wake_now || (co->waiting && now_ns >= co->until_ns) || (co->wait_write && now_ns >= co->until_ns);
            if (!go) continue;
            if (co->wait_write && now_ns >= co->until_ns) co->write_err = true, co->client_gone = true, co->wait_write = false;
            co->wake_now = false;
            coro_enter(co);
            if (co->done) finish_coro(co, true);
        }
        // Fire due `every` blocks (only while not shutting down)
        if (!shutting && neverys > 0) {
            now_ns = rt_now();
            for (i64 i = 0; i < neverys; i++) {
                EveryState *ej = &everys_st[i];
                if (!ej->active && now_ns >= ej->next_ns) {
                    Str *msg = tried(spawn_every, ej);
                    if (msg) { // no memory even to begin: at the next time again
                        if (!rt_is_no_memory(msg)) fail(msg);
                        ej->next_ns = now_ns + ej->period_ns;
                        continue;
                    }
                    Coro *co = ej->active;
                    co->rec = co->rec_now = rec_on ? rec_every(i) : 0;
                    co->every = ej;
                    ej->started_ns = now_ns;
                    ej->active = co;
                    coro_enter(co);
                    if (co->done) coro_reap(co);
                }
            }
        }
        hash_slice();
        // Sync journal writes and flush ready queued answers (and handle data_sync == -1)
        sync_and_flush();
        if (rec_on) rec_turn(ncoros > 0);
        static u64 made;
        if (rt_made() - made > 1 << 20) made = rt_made(), stack_clear();
        // Check idle/read/linger timeouts (disabled while a route coroutine or queued answer is pending). The limits are in whole
        // seconds: once in each is enough, but for connections that linger. Nobody is late with what this turn has not looked at.
        now_ns = rt_now();
        i64 now = woke / 1000000000 + 1, ms = now_ns / 1000000;
        while (parted_n > 0 && ms >= parted[parted_at].until) part_end();
        bool look = conns_wait || now != limits_at;
        limits_at = now;
        for (i64 i = look ? nconns - 1 : -1; i >= 0; i--) {
            if (i >= nconns) continue;
            Conn *c = conns[i];
            if (c->active || c->qhead || c->pending_work) continue;
            if (c->linger && ms >= c->linger) end_linger(c);
            else if (!c->linger && now > (c->due ? c->due : c->deadline)) conn_close_ptr(c);
        }
    }
    if (rt_data_settle) rt_data_settle();
    sync_and_flush();
    if (worker_me) sys_exit(0);
    while (nconns > 0) conn_close_ptr(conns[nconns - 1]);
    while (parted_n > 0) part_end();
    if (listen_fd >= 0) sclose(listen_fd), listen_fd = -1;
    if (sig_fd >= 0) sclose(sig_fd), sig_fd = -1;
    if (poll_fd >= 0) sclose(poll_fd), poll_fd = -1;
    if (workers_n) workers_end();
    while (pool_n > 0) stack_unmap(stack_take());
    rt_wait_loop = saved_wait_loop;
    rt_fetch_changed = saved_fetch_changed, rt_fetch_stored = 0;
    pw_may_leave = 0, pw_leave = 0;
    hash_first = hash_last = 0, hashing = 0;
    rt_gc_stack_del(&main_gc_stack);
    rt_gc_for(RT_PROGRAM);
    if (rec_on) rec_loop_end();
    if (rt_data_close) rt_data_close();
}

// --- in-process call() for `zepto test` and programs that call routes directly ---

Str *rt_go_quote(Str *s);

void web_call_reset(void) {
    coro_cur = 0;
    rt_in_route = false;
    rt_gc_for(RT_PROGRAM);
    rt_fetch_changed = 0;
}

static void call_set_header(Req *q, i64 *cap, Str *key, Str *val) {
    Str *ck = canonical(key);
    for (i64 i = 0; i < q->nh; i++) {
        if (strEq(q->h[i].key, ck)) {
            q->h[i].value = val;
            return;
        }
    }
    if (q->nh == *cap) {
        i64 nc = *cap ? *cap * 2 : 8;
        Header *nh = rt_alloc((u64)nc * sizeof(Header), SCAN);
        if (q->nh > 0) memcpy(nh, q->h, (size_t)q->nh * sizeof(Header));
        q->h = nh, *cap = nc;
    }
    q->h[q->nh].key = ck, q->h[q->nh].value = val, q->nh++;
}

static Str *trunc_body_300(Str *s) {
    if (s->len <= 300) return s;
    Buf b = {0};
    const u8 *p = s->p;
    for (i64 i = 0; i < 300;) {
        u8 c = p[i];
        if (c < 0x80) {
            buf_add(&b, p + i, 1);
            i++;
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        if (!need || i + need > 300) {
            i++;
            continue;
        }
        u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80;
        u8 hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
        bool ok = p[i + 1] >= lo && p[i + 1] <= hi;
        for (i64 k = 2; k < need && ok; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
        if (ok) {
            buf_add(&b, p + i, need);
            i += need;
        } else {
            i++;
        }
    }
    buf_c(&b, "...");
    return buf_done(&b);
}

Answer *web_call(Str *method, Str *path, Str *body, Str *kind, Str *token_s, void *headers, Routes *rs, Desc *sd) {
    tables_start();
    if (rt_in_route) failc("`call` cannot run a route while a route runs; call the function that both need");
    bool bad = (method->len > 0 && !token(method)) || path->len == 0 || path->p[0] != '/';
    for (i64 i = 0; i < path->len && !bad; i++)
        if (path->p[i] < 0x20 || path->p[i] == 0x7f) bad = true;
    Str *rp = 0, *rq = 0, *up = 0, *rf = 0;
    bool fq = false;
    if (!bad) {
        i64 hash = 0;
        while (hash < path->len && path->p[hash] != '#') hash++;
        i64 qm = 0;
        while (qm < hash && path->p[qm] != '?') qm++;
        rp = str_new(path->p, qm);
        rq = qm < hash ? str_new(path->p + qm + 1, hash - qm - 1) : S("");
        fq = qm < hash && rq->len == 0;
        if (hash < path->len) {
            rf = str_new(path->p + hash + 1, path->len - hash - 1);
            if (!unescape(rf, false)) bad = true;
        }
        up = unescape(rp, false);
        if (!up) bad = true;
    }
    if (bad) {
        Str *both = rt_cat(rt_cat(method, S(" ")), path);
        failf("call: %s is not a method and a path that starts with `/`", rt_go_quote(both));
    }
    if (rs && rs != call_routes_src) {
        bool was = rt_arena_on;
        rt_arena_on = false;
        prepare_routes(rs);
        call_routes_src = rs;
        rt_arena_on = was;
    }
    Req *q = rt_alloc(sizeof(Req), SCAN);
    q->method = method->len ? method : S("GET");
    q->uri = path;
    q->rawpath = escaped_path(rp, up);
    q->path = up;
    q->rawquery = rq;
    q->force_query = fq;
    q->frag = rf;
    q->major = 1, q->minor = 1;
    q->host = S("localhost");
    q->is_call = true;
    i64 hcap = 0;
    if (kind && kind->len > 0) call_set_header(q, &hcap, S("Content-Type"), kind);
    if (token_s && token_s->len > 0) call_set_header(q, &hcap, S("Authorization"), rt_cat(S("Bearer "), token_s));
    if (headers) {
        i64 n = map_len(headers);
        for (i64 i = 0, j; (j = map_next(headers, i, n)) >= 0; i = j + 1)
            call_set_header(q, &hcap, (Str *)map_key(headers, j), (Str *)map_val(headers, j));
    }
    if (body && body->len > 1000000) {
        q->big = true;
        q->body = S("");
    } else {
        q->big = false;
        q->body = body ? body : S("");
    }
    q->no_query = !parse_query(q);
    i64 held = rt_tables_wait ? rt_tables_wait() : 0;
    if (rt_tx_commit) rt_tx_commit();
    rt_last_call = rt_sprintf("%s %s (no answer yet)", method, path);

    List *allow = 0;
    Route *found = find_route(q, &allow);
    Answer *a = 0;
    if (!found) {
        if (allow) {
            a = json_error(405, S("this method is not allowed here"));
            void *hm = map_new(sd, SCAN, SCAN);
            map_set(hm, (u64)S("Allow"), (u64)str_join(S(", "), allow));
            a->headers = hm;
        } else {
            a = json_error(404, S("not found"));
        }
    } else {
        Coro co;
        memset(&co, 0, sizeof co);
        co.in_call = true;
        co.losses = rt_data_losses ? rt_data_losses() : 0;
        Coro *saved_coro = coro_cur;
        bool saved_in_route = rt_in_route;
        i64 (*saved_fetch_changed)(void) = rt_fetch_changed;
        coro_cur = &co;
        rt_in_route = true;
        rt_gc_for(only_reads(q) ? RT_READS : RT_STORES);
        rt_fetch_changed = web_fetch_changed;
        a = attempt(&co, found, q);
        rt_fetch_changed = saved_fetch_changed;
        rt_in_route = saved_in_route;
        rt_gc_for(RT_PROGRAM);
        coro_cur = saved_coro;
    }
    if (rt_tables_go_on) rt_tables_go_on(held);
    if (!a || a->status < 200 || a->status > 599) a = json_error(500, S("internal error"));
    if (!a->kind) a->kind = S("");
    if (!a->body) a->body = S("");
    if (a->status == 204 || a->status == 304 || strEq(q->method, S("HEAD"))) a->body = S("");
    void *sent = map_new(sd, SCAN, SCAN);
    if (a->headers) {
        i64 n = map_len(a->headers);
        for (i64 i = 0, j; (j = map_next(a->headers, i, n)) >= 0; i = j + 1)
            map_set(sent, (u64)canonical((Str *)map_key(a->headers, j)), map_val(a->headers, j));
    }
    a->headers = sent;
    Str *shown = a->body->len > 0 ? trunc_body_300(a->body) : S("(no body)");
    rt_last_call = rt_sprintf("%s %s -> %d %s", method, path, a->status, shown);
    return a;
}
