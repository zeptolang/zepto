// The web server of serve(): HTTP/1.1 as Go's net/http server answers it, and the routes as
// runtime/web.go runs them. One thread, one loop of events (epoll on Linux, kqueue on macOS); a
// request is read whole before its route runs, and routes run one after the other, as the Go build
// runs those that change something. Responses are written as net/http writes them: the headers of
// the route sorted, then Date, Content-Length or chunks of 2,048 bytes, Connection.
#include "desc.h"
#include "fetch.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"
#include "wait.h"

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
i64 (*rt_data_losses)(void);
i64 (*rt_tables_changing)(void);

// --- system calls ---

#define L (rt_os == 0)
enum { EAGAIN_L = 11, EAGAIN_D = 35, EINTR_ = 4 };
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
} Route;

static Route *routes;
static i64 nroutes;

// --- a request ---

typedef struct Header {
    Str *key, *value; // the key as Go canonicalizes it
} Header;

struct Req {
    Str *method, *uri, *path, *rawpath, *rawquery, *proto, *frag;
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

static Str *header(Req *q, const char *key) {
    Str *k = str_c(key);
    for (i64 i = 0; i < q->nh; i++)
        if (strEq(q->h[i].key, k)) return q->h[i].value;
    return 0;
}

static i64 header_count(Req *q, const char *key) {
    Str *k = str_c(key);
    i64 n = 0;
    for (i64 i = 0; i < q->nh; i++) n += strEq(q->h[i].key, k);
    return n;
}

static void header_del(Req *q, const char *key) {
    Str *k = str_c(key);
    i64 w = 0;
    for (i64 i = 0; i < q->nh; i++)
        if (!strEq(q->h[i].key, k)) q->h[w++] = q->h[i];
    q->nh = w;
}

static bool has_token(Str *v, const char *tok);
static bool go_has(Str *v, const char *tok);

// httpguts.HeaderValuesContainsToken over every Connection line
static bool conn_token(Req *q, const char *tok) {
    Str *k = S("Connection");
    for (i64 i = 0; i < q->nh; i++)
        if (strEq(q->h[i].key, k) && has_token(q->h[i].value, tok)) return true;
    return false;
}

// shouldClose of net/http transfer.go (r.Close / body.closing)
static bool req_close(Req *q) {
    return q->major < 1 || conn_token(q, "close") || (q->major == 1 && q->minor == 0 && !conn_token(q, "keep-alive"));
}

// Request.wantsClose: Close of readTransfer (every line), or hasToken of the first line
static bool wants_close(Req *q) {
    return req_close(q) || go_has(header(q, "Connection"), "close");
}

// --- text helpers ---

static u8 lower(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

static bool eqfold(Str *a, const char *b) {
    i64 n = 0;
    while (b[n]) n++;
    if (a->len != n) return false;
    for (i64 i = 0; i < n; i++)
        if (lower(a->p[i]) != lower((u8)b[i])) return false;
    return true;
}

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
        if (eqfold(str_new(v->p + a, b - a), tok)) return true;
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

static bool is_tchar(u8 c) {
    if (c >= 'a' && c <= 'z') return true;
    if (c >= 'A' && c <= 'Z') return true;
    if (c >= '0' && c <= '9') return true;
    const char *t = "!#$%&'*+-.^_`|~";
    for (; *t; t++)
        if (*t == c) return true;
    return false;
}

static bool token(Str *s) {
    if (s->len == 0) return false;
    for (i64 i = 0; i < s->len; i++)
        if (!is_tchar(s->p[i])) return false;
    return true;
}

// textproto.CanonicalMIMEHeaderKey
static Str *canonical(Str *k) {
    for (i64 i = 0; i < k->len; i++)
        if (!is_tchar(k->p[i])) return k;
    u8 *b;
    Str *r = str_buf(k->len, &b);
    bool up = true;
    for (i64 i = 0; i < k->len; i++) {
        u8 c = k->p[i];
        if (up && c >= 'a' && c <= 'z') c -= 32;
        else if (!up && c >= 'A' && c <= 'Z') c += 32;
        b[i] = c;
        up = c == '-';
    }
    return r;
}

static i64 hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    c = lower(c);
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

// url.PathUnescape (plus: false) or url.QueryUnescape (plus: true); 0 on a bad escape
static Str *unescape(Str *s, bool plus) {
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

// url.ParseQuery: false on an error (a bad escape or a semicolon in a key)
static bool parse_query(Req *q) {
    q->qkeys = list_new(0, 8, SCAN), q->qvals = list_new(0, 8, SCAN);
    bool ok = true;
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
        bool seen = false;
        for (i64 j = 0; j < q->qkeys->len && !seen; j++) seen = strEq(item(q->qkeys, j), ku);
        if (!seen) list_push(q->qkeys, (u64)ku), list_push(q->qvals, (u64)vu);
    }
    return ok;
}

// --- failing with a status (runtime/web.go's failStatus) ---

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
    List *parts = split(q->body, '&');
    bool bad = false;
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
        i64 j = 0;
        while (j < keys->len && !strEq(item(keys, j), ku)) j++;
        if (j == keys->len) list_push(keys, (u64)ku), list_push(vals, (u64)list_new(0, 8, SCAN));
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

static void prepare_routes(Routes *rs) {
    nroutes = rs->n;
    routes = rt_alloc(sizeof(Route) * (nroutes + 1), SCAN);
    for (i64 i = 0; i < nroutes; i++) {
        Str *p = rs->r[i].path;
        routes[i].d = &rs->r[i];
        routes[i].parts = split(p->len && p->p[0] == '/' ? str_new(p->p + 1, p->len - 1) : p, '/');
    }
}

static Route *find_route(Req *q, List **allow) {
    Str *p = q->rawpath;
    List *parts = split(p->len && p->p[0] == '/' ? str_new(p->p + 1, p->len - 1) : p, '/');
    Route *best = 0;
    Str *score = S("");
    *allow = 0;
    for (i64 i = 0; i < nroutes; i++) {
        Route *r = &routes[i];
        if (r->parts->len != parts->len) continue;
        List *vars = list_new(0, 8, SCAN);
        Buf s = {0};
        bool ok = true;
        for (i64 j = 0; j < parts->len && ok; j++) {
            Str *pat = item(r->parts, j), *u = unescape(item(parts, j), false);
            if (pat->len && pat->p[0] == '{') {
                if (!u || u->len == 0 || !valid_utf8(u)) ok = false;
                else list_push(vars, (u64)str_new(pat->p + 1, pat->len - 2)), list_push(vars, (u64)u), buf_c(&s, "1");
            } else if (u && strEq(u, pat)) {
                buf_c(&s, "2");
            } else {
                ok = false;
            }
        }
        if (!ok) continue;
        Str *m = r->d->method;
        if (!*allow) *allow = list_new(0, 8, SCAN);
        bool have = false;
        for (i64 k = 0; k < (*allow)->len; k++) have = have || strEq(item(*allow, k), m);
        if (!have) {
            list_push(*allow, (u64)m);
            if (eqfold(m, "GET")) list_push(*allow, (u64)S("HEAD"));
        }
        Str *sc_ = buf_done(&s);
        if ((strEq(m, q->method) || (eqfold(m, "GET") && strEq(q->method, S("HEAD")))) && strCmp(sc_, score) > 0) {
            best = r, score = sc_;
            q->vars = vars;
        }
    }
    return best;
}

// --- connections, response queue, coroutines, every, events ---

typedef struct Coro Coro;
typedef struct RespQ RespQ;
typedef struct EveryState EveryState;

enum { MAX_HEADER = (1 << 20) + 4096, CHUNK_OUT = 2048 };
enum { CORO_STACK_SIZE = 4 << 20, CORO_GUARD = 1 << 16, CORO_RESERVE = 1 << 20, CORO_KEEP = 64 << 10, CORO_POOL_MAX = 64 };
enum { TAG_LISTEN = 1, TAG_WAIT = 2, TAG_SIG = 3 };
enum { CORO_ROUTE = 0, CORO_EVERY = 1 };

struct RespQ {
    RespQ *next;
    bool is_raw;
    Answer *a;
    i64 wait;
    i64 arena;
    i64 pos;
    bool head, http10, keep10;
    Str *raw;
    bool close, waitclose, waits;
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
    i64 t0;      // when the request being read began (0: none yet), for net/http's read timeouts
    i64 idle_at; // when the last answer was made
    bool body_wait; // the head has come, the body not yet
    bool isch_wait; // body_wait for a chunked body
    i64 body_need; // bytes remaining for the current body (CL: exact, chunked: hint)
    i64 scanned, nl_from, hl, hj; // how far the head of the request being read has been looked at
    bool last_post; // the last request was a POST (net/http's lastMethod)
    i64 drain;   // bytes of a body still to be read away before the connection is closed
    bool chd;    // a chunked body is read away
    i64 hold_at; // where the answer that waits for it begins in out
    i64 ch_left, ch_budget; // a chunked body read away: bytes left of its chunk (-1, -2 as Body.left), of the 100 MB
    bool hold;   // the answer waits until they are
    bool waitclose; // closeWriteAndWait of net/http: the writing side is shut, the socket closed 500 ms later
    i64 linger;  // the time in ms to close it, while it waits so (unread, out of the loop of events)
    bool pending_work; // deferred pipelined work to kick on next loop turn
    Coro *active; // active/suspended route coroutine for this connection, or 0
    RespQ *qhead, *qtail; // per-connection FIFO response queue for data_sync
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
    // Target:
    i64 kind; // CORO_ROUTE or CORO_EVERY
    bool done;
    bool suspended; // true if this coroutine ever yielded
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
    WaitSlot slots[WAIT_MAX];
};

typedef struct LoopSaved {
    TryFrame *try_top, *route_frame;
    Str *route_trace;
    u64 *trace_stop;
    i64 fail_status, fail_has, caught_status, caught_has;
    u64 stack_limit;
    u8 *stack_lo, *stack_hi;
    i64 arena;
    bool arena_on, in_route;
} LoopSaved;

// Prototype (mc-proto, mc_store.h): several worker processes, one writer at a time, readers on snapshots.
extern bool mc_on, mc_locked, mc_opt, mc_restarting;
extern i64 mc_mode, mc_me, mc_pos;
void mc_open(i64 workers, i64 huge);
void mc_begin(i64 mode);
void mc_end(void);
i64 mc_batch(i64 (*sync)(const u8 *p, i64 n));
i64 mc_append(const u8 *p, i64 n);
i64 mc_get(i64 what, i64 i);
void mc_set(i64 what, i64 i, i64 v);
bool mc_shared(const void *p);
i64 mc_conn_room(i64 mine);
void mc_orphan(void);
void mc_effect(void);
void mc_idle(bool on);
extern bool mc_trying;
Str *mc_holds(void);
enum { MC_DURABLE, MC_PIPE_R, MC_PIPE_W, MC_JPIPE_R, MC_JPIPE_W, MC_WAITING, MC_JSLEEP, MC_WORK, MC_CONNS, MC_WRITES, MC_READS, MC_RERUNS, MC_LIVE, MC_TOP, MC_PID, MC_BOX_R, MC_BOX_W, MC_GIVEN, MC_TAKEN, MC_SIGNALS };
enum { TAG_PIPE = 5, TAG_BOX = 9 };
void mc_route_on(void);
void mc_route_off(void);
bool mc_watch(i64 *stuck, i64 *n);
void mc_watch_sleeps(bool on);
i64 mc_target(bool idle_only);
void mc_conns_add(i64 i, i64 n);
void mc_moved(i64 given, i64 taken);
bool mc_ring_put(i64 i, i64 fd);
bool mc_worker_died(i64 i, bool all);
i64 mc_gen(i64 i);
static bool mc_respawn, mc_super; // a dead worker is replaced; all threads live in one child of the journal process
i64 mc_ring_get(void);
static bool mc_threads;               // the workers are threads of this process
static bool mc_move;                  // ZEPTO_MC_MOVE=1: connections leave a worker that is stuck
static volatile bool mc_may_give;     // the code of a route runs: the connections of the loop are at rest
static bool mc_show_pos, mc_arenas; // mc_arenas: request arenas for routes that change something too (0 only to measure)
static bool mc_hashes[256]; // per route: it hashes a password before it changes something, so it is always tried first
static u8 mc_score[256]; // per route that may write: high if it seldom does, then it is first tried on a snapshot

bool rt_in_route; // runtime/web.go's inRoutes: true while a route runs (checked by files.c)

static Conn **conns;
static i64 nconns, capconns;
static u64 conn_gen_seq;
static i64 listen_fd = -1, poll_fd = -1, sig_fd = -1;
static i64 max_body;
static bool shutting, stop_expired;
static i64 last_synced;
static EveryState *everys_st;
static i64 neverys;
static u8 *stack_pool[CORO_POOL_MAX];
static i64 pool_n;
static RtStack main_gc_stack;
static LoopSaved loop_saved;
static Coro *coro_all, *coro_cur;
static i64 ncoros;
#ifdef RT_ASAN
static const void *main_asan_bottom;
static size_t main_asan_size;
static void *main_asan_fake;
#endif

i64 now_ms_(void);

static i64 now_s(void) {
    i64 now_(void);
    return now_();
}

static bool conn_alive(Conn *c, u64 gen) { return c && !c->closed && c->gen == gen; }

// a struct kevent of macOS: ident, filter | flags << 16, data, udata
static void kev_u(i64 *e, i64 fd, i64 filter, i64 flags, u64 udata) {
    e[0] = fd, e[1] = (i64)((u64)(u16)filter | (u64)flags << 16), e[2] = 0, e[3] = (i64)udata;
}

static void kev(i64 *e, i64 fd, i64 filter, i64 flags) { kev_u(e, fd, filter, flags, 0); }

// Watches a connection for reading and/or writing.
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

static void conn_close_ptr(Conn *c) {
    if (!c || c->closed) return;
    c->closed = true;
    for (RespQ *q = c->qhead; q; q = q->next)
        if (!q->is_raw && q->arena >= 0) rt_arena_end(q->arena);
    c->qhead = c->qtail = 0;
    if (c->active) {
        if (c->active->is_events) c->active->write_err = true, c->active->client_gone = true, c->active->wake_now = true;
        c->active = 0;
    }
    if (c->fd >= 0) {
        sclose(c->fd);
        c->fd = -1;
    }
    i64 i = c->idx;
    if (i >= 0 && i < nconns && conns[i] == c) {
        conns[i] = conns[--nconns];
        if (i < nconns) conns[i]->idx = i;
    }
    c->idx = -1;
    if (mc_on) mc_conns_add(mc_me, -1);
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
    item->arena = -1;
    item->close = close;
    item->waitclose = waitclose;
    if (c->qtail) c->qtail->next = item;
    else c->qhead = item;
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
    item->wait = wait;
    item->arena = arena;
    item->pos = mc_pos;
    item->head = head;
    item->http10 = http10;
    item->keep10 = keep10;
    item->close = close;
    item->waitclose = waitclose;
    item->waits = waits;
    if (c->qtail) c->qtail->next = item;
    else c->qhead = item;
    c->qtail = item;
    if (close || (http10 && !keep10)) c->stop_read = true;
    rt_arena_on = was;
}

static u8 *stack_take(void) {
    if (pool_n > 0) return stack_pool[--pool_n];
    u8 *s = sys_mmap(CORO_STACK_SIZE);
    if (!s) failc("out of memory");
    sc(226, 74, (i64)s, CORO_GUARD, 0, 0, 0, 0); // mprotect(PROT_NONE) guard
    return s;
}

static void stack_give(u8 *s) {
    if (!s) return;
#ifdef RT_ASAN
    __asan_unpoison_memory_region(s + CORO_GUARD, CORO_STACK_SIZE - CORO_GUARD);
#endif
    if (pool_n < CORO_POOL_MAX) {
        sc(233, 75, (i64)(s + CORO_GUARD), (i64)(CORO_STACK_SIZE - CORO_GUARD - CORO_KEEP), 4, 0, 0, 0); // MADV_DONTNEED
        stack_pool[pool_n++] = s;
    } else {
        sys_munmap(s, CORO_STACK_SIZE);
    }
}

static void err_log(Str *s) {
    if (rt_err_log_hook) rt_err_log_hook(s->p, s->len);
    else rt_write_all(2, s->p, s->len);
}

#ifdef MC_PROF
// ZEPTO_PROF: per route the time in the code of the route, from its first to its last table operation, in the commit
// (journal line and write), and of the program in fsync.
extern u64 mc_first, mc_last;
static struct { u64 n, bind, win, commit, answer; } mc_r[256];
static u64 mc_sync_t, mc_sync_n, mc_turns;
static inline u64 mc_t(void) {
    u64 t;
    __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t));
    return t;
}
static void mc_dump(void) {
    u64 f;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
    for (i64 i = 0; i < nroutes && i < 256; i++) {
        if (!mc_r[i].n) continue;
        Str *l = rt_sprintf("PROF %s %s reads=%d n=%d bind=%d win=%d commit=%d answer=%d\n", routes[i].d->method, routes[i].d->path, routes[i].d->reads & 1, (i64)mc_r[i].n,
                            (i64)(mc_r[i].bind * 1000000000 / f / mc_r[i].n), (i64)(mc_r[i].win * 1000000000 / f / mc_r[i].n), (i64)(mc_r[i].commit * 1000000000 / f / mc_r[i].n), mc_r[i].answer / (i64)mc_r[i].n);
        rt_write_all(2, l->p, l->len);
    }
    Str *l = rt_sprintf("PROFSYNC turns=%d syncs=%d us=%d\n", (i64)mc_turns, (i64)mc_sync_n, (i64)(mc_sync_t * 1000000 / f));
    rt_write_all(2, l->p, l->len);
}
#endif

static Str *mc_own_str(Str *s) { return s && (mc_shared(s) || mc_shared(s->p)) ? str_new(s->p, s->len) : s; }

// Nothing of an answer may lie in the shared memory once the lock or the snapshot is given back.
static void mc_flatten(Answer *a) {
    if (!a) return;
    a->body = mc_own_str(a->body), a->kind = mc_own_str(a->kind);
    if (!a->headers) return;
    i64 n = *(i64 *)a->headers;
    for (i64 i = map_next(a->headers, 0, n); i >= 0; i = map_next(a->headers, i + 1, n)) {
        Str *k = (Str *)map_key(a->headers, i), *v = (Str *)map_val(a->headers, i);
        if (mc_shared(v) || mc_shared(v->p)) map_set(a->headers, (u64)k, (u64)mc_own_str(v));
    }
}

static Answer *attempt_(Coro *co, Route *r, Req *q);

extern int pw_memo;
extern i64 pw_n, pw_i;

static Answer *attempt(Coro *co, Route *r, Req *q) {
    if (!mc_on) return attempt_(co, r, q);
    i64 i = r - routes;
    bool reads = r->d->reads & ROUTE_READS; // a hint only: if it changes something after all, it runs again under the lock
    if (i >= 256) {
        mc_begin(2);
        return attempt_(co, r, q);
    }
    static u8 tries;
    if (reads || (mc_opt && (mc_hashes[i] || mc_score[i] >= 8 || (++tries & 63) == 0))) {
        mc_begin(1);
        pw_memo = 1, pw_n = 0, mc_trying = !reads;
        Answer *a = attempt_(co, r, q);
        pw_memo = 0, mc_trying = false;
        if (!mc_restarting) {
            if (mc_score[i] < 15) mc_score[i]++;
            return a;
        }
        mc_restarting = false;
        mc_end();
        mc_set(MC_RERUNS, mc_me, mc_get(MC_RERUNS, mc_me) + 1);
        mc_score[i] = pw_n ? 15 : mc_score[i] > 4 ? mc_score[i] - 4 : 0; // hashing a password belongs outside the lock
        q->inside = false;
        if (pw_n) {
            mc_hashes[i] = true;
            pw_memo = 2, pw_i = 0;
            mc_begin(2);
            a = attempt_(co, r, q);
            pw_memo = 0;
            return a;
        }
    }
    mc_begin(2);
    i64 w = mc_get(MC_WRITES, mc_me);
    Answer *a = attempt_(co, r, q);
    if (mc_opt && mc_get(MC_WRITES, mc_me) == w && mc_score[i] < 15) mc_score[i]++;
    return a;
}

static Answer *attempt_(Coro *co, Route *r, Req *q) {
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
#ifdef MC_PROF
        mc_first = mc_last = 0;
        u64 mc_0 = mc_t();
#endif
        if (mc_move) mc_route_on(), mc_may_give = true;
        Answer *got = r->d->bind(q);
        if (mc_move) mc_may_give = false, mc_route_off();
#ifdef MC_PROF
        u64 mc_1 = mc_t();
        i64 mc_i = r - routes;
        if (mc_i < 256) mc_r[mc_i].n++, mc_r[mc_i].bind += mc_1 - mc_0, mc_r[mc_i].win += mc_last - mc_first, mc_r[mc_i].answer += got->body->len;
#endif
        if (co->in_call && co->is_events && !strEq(q->method, S("HEAD"))) got->body = buf_done(&co->call_stream);
        if (!co->stream_begun && (got->status < 200 || got->status > 599)) {
            q->inside = true;
            failf("the status of an answer must be from 200 to 599, not %d", got->status);
        }
        if (mc_on && mc_locked) mc_flatten(got);
        if (rt_tx_commit) got->wait = rt_tx_commit();
#ifdef MC_PROF
        if (mc_i < 256) mc_r[mc_i].commit += mc_t() - mc_1;
#endif
        a = got;
        rt_try_leave(&f);
        rt_route_frame = saved;
        rt_trace_stop = saved_stop;
        return (Answer *)a;
    }
    if (mc_move) mc_may_give = false, mc_route_off();
    rt_route_frame = saved;
    rt_trace_stop = saved_stop;
    if (mc_restarting) return 0;
    if (rt_tx_undo) rt_tx_undo();
    if (co->stream_ended) {
        if (!co->stream_begun && co->stream_500) return json_error(500, S("internal error"));
        return co->in_call ? web_answer(200, S("text/event-stream"), buf_done(&co->call_stream), 0) : 0;
    }
    if (co->stream_begun) {
        Str *line = rt_sprintf("%s %s: %s\n", q->method, q->path, msg);
        err_log(line);
        if (rt_route_trace) err_log(rt_route_trace);
        return co->in_call ? web_answer(200, S("text/event-stream"), buf_done(&co->call_stream), 0) : 0;
    }
    Answer *err;
    if (rt_caught_has) {
        err = json_error(rt_caught_status, msg);
    } else if (!q->inside) { // a parameter could not be read
        if (msg->len >= 6 && memcmp(msg->p, "JSON: ", 6) == 0) msg = str_new(msg->p + 6, msg->len - 6);
        if (msg->len >= 1 && msg->p[0] == '.') msg = str_new(msg->p + 1, msg->len - 1);
        err = json_error(400, msg);
    } else {
        Str *line = rt_sprintf("%s %s: %s\n", q->method, q->path, msg);
        err_log(line);
        if (rt_route_trace) err_log(rt_route_trace);
        err = json_error(500, S("internal error"));
    }
    if (rt_tx_commit) err->wait = rt_tx_commit();
    return err;
}

static void coro_enter(Coro *co) {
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

    coro_cur = co;
    void *to_sp = co->gc_stack.saved_sp;
    co->gc_stack.saved_sp = 0;
    rt_gc_set_stack(co->gc_stack.hi);
#ifdef RT_ASAN
    __sanitizer_start_switch_fiber(&main_asan_fake, co->stack + CORO_GUARD, CORO_STACK_SIZE - CORO_GUARD);
#endif
    rt_coro_switch(&main_gc_stack.saved_sp, to_sp);
#ifdef RT_ASAN
    __sanitizer_finish_switch_fiber(main_asan_fake, 0, 0);
#endif

    coro_cur = 0;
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
}

static void coro_yield(Coro *co) {
    i64 mode = mc_mode;
    bool may_give = mc_may_give;
    if (mc_on) mc_end();
    if (may_give) mc_may_give = false, mc_route_off();
    co->suspended = true;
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
    if (mc_on) mc_begin(mode);
    if (may_give) mc_route_on(), mc_may_give = true;
}

static void coro_reap(Coro *co) {
    if (co->prev) co->prev->next = co->next;
    else if (coro_all == co) coro_all = co->next;
    if (co->next) co->next->prev = co->prev;
    co->prev = co->next = 0;
    ncoros--;
    stack_give(co->stack);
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
    coro_yield(co);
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

// --- `-> Events`, send(), sleep() (runtime/stream.go) ---

i64 web_events_begin(Req *q) {
    mc_may_give = false; // a stream works on connections inside of its route
    if (coro_cur) coro_cur->is_events = true;
    return strEq(q->method, S("HEAD")) ? 1 : 0;
}

_Noreturn static void stream_end(Coro *co) {
    co->stream_ended = true;
    TryFrame *f = rt_route_frame;
    rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
    rt_try_top = f->prev;
#ifdef RT_ASAN
    __asan_handle_no_return();
#endif
    rt_unwind(f, S("stream ended"));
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
        co->until_ns = rt_now() + 30000000000LL; // 30 s WriteDeadline (runtime/stream.go)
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
    co->stream_begun = true;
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
    rt_arena_on = was;
    return stream_flush(co);
}

static bool stream_write_chunk(Coro *co, const u8 *p, i64 n) {
    if (!stream_alive(co)) return false;
    if (n == 0) return true;
    Conn *c = co->conn;
    bool was = rt_arena_on;
    rt_arena_on = false;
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

static void stream_step(Coro *co, const char *what, Str *payload, i64 sleep_ns) {
    if (co->in_call) {
        if (rt_tables_changing && rt_tables_changing() > 0)
            failf("`%c` cannot run in the middle of a change to a row: compute the value first", what);
        if (rt_tx_commit) rt_tx_commit();
        co->stream_begun = true;
        if (++co->call_steps > 100) stream_end(co);
        if (payload) buf_str(&co->call_stream, payload);
        return;
    }
    if (rt_tables_changing && rt_tables_changing() > 0)
        failf("`%c` cannot run in the middle of a change to a row: compute the value first", what);
    i64 seq = rt_tx_commit ? rt_tx_commit() : 0;
    i64 losses = rt_data_losses ? rt_data_losses() : 0;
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
        if (!payload && rt_data_losses && rt_data_losses() != losses) {
            if (!co->stream_begun) co->stream_500 = true;
            stream_end(co);
        }
    }
    if (!stream_begin(co)) stream_end(co);
    if (payload) {
        if (!stream_write_chunk(co, payload->p, payload->len)) stream_end(co);
        if (rt_data_losses && rt_data_losses() != losses) stream_end(co);
        if (rt_wait(0, 0, 0) < 0 || !stream_alive(co)) stream_end(co);
    } else {
        i64 now = rt_now();
        i64 end_ns = now + sleep_ns;
        i64 hb_ns = now + 15000000000LL; // 15 s heartbeat (runtime/stream.go)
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
    if (rt_data_losses && rt_data_losses() != losses) stream_end(co);
}

void send_(Str *data, Str *event) {
    mc_effect();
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
    for (i64 i = 0; i < v->len; i++) {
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

typedef struct Body {
    Buf b;      // the body, up to max_body + 1 bytes
    i64 total;  // bytes of the body read in all
    bool done, err;
    i64 resume, left; // when more bytes are needed: where, and the bytes left of a chunk (-1: its size line, -2: the trailer)
} Body;

// Reads a chunked body from in[from, n): 1 when it is complete (or broken: err), 0 when more bytes are
// needed. *end is where the request ends, or where the body broke.
static int chunked(const u8 *p, i64 n, i64 from, Body *body, i64 limit, i64 *end) {
    i64 i = from;
    for (;;) {
        i64 j = i;
        while (j < n && p[j] != '\n') j++;
        if (j == n) return j - i > 4096 ? (body->err = true, *end = i + 4096, 1) : (body->resume = i, body->left = -1, 0);
        i64 e = j;
        if (e > i && p[e - 1] == '\r') e--;
        while (e > i && (p[e - 1] == ' ' || p[e - 1] == '\t')) e--; // trailing white space
        i64 k = i;
        while (k < e && p[k] != ';') k++; // a chunk extension
        i64 s = i, t = k;
        while (t > s && (p[t - 1] == ' ' || p[t - 1] == '\t')) t--;
        if (t == s || t - s > 16) return body->err = true, *end = i, 1;
        u64 size = 0;
        for (i64 x = s; x < t; x++) {
            i64 h = hexval(p[x]);
            if (h < 0) return body->err = true, *end = i, 1;
            size = size * 16 + (u64)h;
        }
        if (size > ((u64)1 << 62)) return body->err = true, *end = i, 1;
        i = j + 1;
        if (size == 0) { // the trailer: \r\n, or header lines up to an empty one (net/http peeks at 2 bytes first)
            if (n - i < 2) return body->resume = i, body->left = -2, 0;
            if (p[i] == '\r' && p[i + 1] == '\n') {
                body->done = true;
                *end = i + 2;
                return 1;
            }
            for (;;) {
                i64 m = i;
                while (m < n && p[m] != '\n') m++;
                if (m == n) return body->resume = i, body->left = -2, 0;
                i64 len = m - i;
                if (len > 0 && p[m - 1] == '\r') len--;
                i = m + 1;
                if (len == 0) {
                    body->done = true;
                    *end = i;
                    return 1;
                }
            }
        }
        if (n - i < (i64)size + 2) { // what has come of this chunk counts for the limit (io.ReadAll stops there)
            i64 part = n - i < (i64)size ? n - i : (i64)size;
            if (body->b.n + part > limit) part = limit - body->b.n > 0 ? limit - body->b.n : 0;
            if (part > 0) buf_add(&body->b, p + i, part);
            body->total += n - i < (i64)size ? n - i : (i64)size;
            return body->resume = i, body->left = (i64)size, 0;
        }
        i64 take = (i64)size;
        if (body->b.n + take > limit) take = limit - body->b.n > 0 ? limit - body->b.n : 0;
        if (take > 0) buf_add(&body->b, p + i, take);
        body->total += size;
        i += size;
        if (p[i] != '\r' || p[i + 1] != '\n') return body->err = true, *end = i, 1;
        i += 2;
    }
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

// The answer to a request, as net/http writes it after the handler.
static void respond_flags(Conn *c, bool head, bool http10, bool keep10, Answer *a, bool close) {
    if (a->status < 200 || a->status > 599) a = json_error(500, S("internal error"));
    // the headers of the handler: canonical keys, sorted
    Str **keys = rt_alloc(8 * 64, SCAN), **vals = rt_alloc(8 * 64, SCAN);
    i64 nk = 0, capk = 64;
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
        i64 n = *(i64 *)a->headers;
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
    if (keep10 && cl_i >= 0 && vals[cl_i]->len > 0 && conn_i >= 0 && strEq(vals[conn_i], S("keep-alive")))
        close = false;
    if (keep10 && (head || has_cl || !body_ok)) {
        if (conn_i < 0) extra_conn = "keep-alive";
    } else if (http10) {
        close = true;
    }
    if (conn_i >= 0 && strEq(vals[conn_i], S("close"))) close = true;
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
    if (has_cl && has_te && !strEq(vals[te_i], S("identity"))) {
        if (cl_i >= 0) keys[cl_i] = 0;
        auto_cl = false;
        has_cl = false;
    }
    bool chunk = false;
    if (head || !body_ok || has_cl) {
        if (te_i >= 0) keys[te_i] = 0;
    } else if (!http10) {
        if (has_te && strEq(vals[te_i], S("identity"))) {
            close = true;
            if (te_i >= 0) keys[te_i] = 0;
        } else {
            chunk = true;
            if (has_te && strEq(vals[te_i], S("chunked")) && te_i >= 0) keys[te_i] = 0;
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
    const char *st = status_text(a->status);
    const char *proto = http10 ? "HTTP/1.0" : "HTTP/1.1";
    buf_str(&b, st ? rt_sprintf("%c %d %c\r\n", proto, a->status, st) : rt_sprintf("%c %d status code %d\r\n", proto, a->status, a->status));
    for (i64 i = 0; i < nk; i++) {
        if (!keys[i] || !token(keys[i])) continue;
        Str *v = vals[i];
        u8 *p;
        Str *w = str_buf(v->len, &p);
        for (i64 k = 0; k < v->len; k++) p[k] = v->p[k] == '\n' || v->p[k] == '\r' ? ' ' : v->p[k];
        i64 x = 0, y = w->len;
        while (x < y && (w->p[x] == ' ' || w->p[x] == '\t')) x++;
        while (y > x && (w->p[y - 1] == ' ' || w->p[y - 1] == '\t')) y--;
        buf_str(&b, keys[i]);
        buf_c(&b, ": ");
        buf_add(&b, w->p + x, y - x);
        buf_c(&b, "\r\n");
    }
    if (auto_date) {
        buf_c(&b, "Date: ");
        buf_str(&b, rt_http_date());
        buf_c(&b, "\r\n");
    }
    if (mc_show_pos) buf_str(&b, rt_sprintf("X-Pos: %d\r\n", mc_pos));
    if (auto_cl) buf_str(&b, rt_sprintf("Content-Length: %d\r\n", cl_val));
    if (sniffed) buf_str(&b, rt_sprintf("Content-Type: %c\r\n", sniffed));
    if (extra_conn) buf_str(&b, rt_sprintf("Connection: %c\r\n", extra_conn));
    if (chunk) buf_c(&b, "Transfer-Encoding: chunked\r\n");
    buf_c(&b, "\r\n");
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
    Str *all = buf_done(&b);
    bool was = rt_arena_on;
    rt_arena_on = false; // the buffer of the connection outlives the request
    out_add(c, all);
    rt_arena_on = was;
    if (close || (!head && has_cl && body_ok && cl_val != written)) c->closing = true;
}

// Entry point for every route and every-block coroutine on its own stack.
static _Noreturn void coro_main(void *arg) {
#ifdef RT_ASAN
    __sanitizer_finish_switch_fiber(0, &main_asan_bottom, &main_asan_size);
#endif
    Coro *co = arg;
    if (co->kind == CORO_ROUTE) {
        i64 overflows = rt_stack_overflows;
        i64 arena = (mc_on && mc_arenas) || (co->route->d->reads & ROUTE_READS) ? rt_arena_begin() : -1;
        rt_arena_cur = arena;
        rt_arena_on = arena >= 0;
        rt_in_route = true;
        Answer *a = attempt(co, co->route, co->req);
        rt_in_route = false;
        if (shutting && stop_expired) {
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
            bool close = co->req_close || shutting;
            if (mc_on) last_synced = mc_get(MC_DURABLE, 0);
            if ((!rt_data_sync || a->wait <= last_synced) && !c->qhead) {
                c->hold_at = c->out.n;
                respond_flags(c, co->req_head, co->req_http10, co->req_keep10, a, close);
                rt_arena_on = false;
                rt_arena_end(arena);
                unread(c, co->req_waits);
            } else {
                if (mc_on) mc_flatten(a);
                queue_answer(c, a, a->wait, arena, co->req_head, co->req_http10, co->req_keep10, close, false, co->req_waits);
                rt_arena_on = false;
                rt_arena_cur = -1;
            }
        } else {
            if (conn_alive(co->conn, co->conn_gen)) co->conn->closing = true;
            rt_arena_on = false;
            rt_arena_end(arena);
        }
        if (mc_on) mc_end();
        if (rt_stack_overflows != overflows) rt_gc();
    } else if (co->kind == CORO_EVERY) {
        if (mc_on) mc_begin(2);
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
            if (rt_tx_commit) rt_tx_commit();
            rt_try_leave(&f);
            rt_route_frame = saved;
        } else {
            rt_route_frame = saved;
            if (rt_tx_undo) rt_tx_undo();
            if (!(shutting && stop_expired)) {
                Str *line = rt_sprintf("every (%s): %s\n", ej->d->at, msg);
                rt_write_all(2, line->p, line->len);
                if (rt_route_trace) rt_write_all(2, rt_route_trace->p, rt_route_trace->len);
            }
        }
        if (mc_on) mc_end();
        if (rt_stack_overflows != overflows) rt_gc();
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

// Reads one request from the connection's bytes and answers it. Returns false if more bytes are needed.
static bool serve_one(Conn *c) {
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
        c->scanned = c->nl_from = c->hl = c->hj = 0;
        c->last_post = false;
        if (k) return true; // read again from there
    }
    // the request line and the headers end with an empty line
    // (where the last call stopped is kept, so that a head that comes in small pieces is read once)
    i64 end = -1;
    for (i64 i = c->scanned; i < n; i++)
        if (p[i] == '\n' && ((i >= 1 && p[i - 1] == '\n') || (i >= 2 && p[i - 1] == '\r' && p[i - 2] == '\n'))) {
            end = i + 1;
            break;
        }
    if (end < 0) {
        c->scanned = n;
        // net/http reads the request line first and refuses a bad one before the rest has come
        i64 nl = c->nl_from;
        while (nl < n && p[nl] != '\n') nl++;
        c->nl_from = nl;
        if (nl < n && !line_ok(p, nl > 0 && p[nl - 1] == '\r' ? nl - 1 : nl)) {
            if (shutting && !c->body_wait) return c->closing = true, c->reading = false, true;
            bad_request(c, 400, 0);
            return true;
        }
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
    Str *first = 0;
    while (i < end) {
        i64 j = i;
        while (p[j] != '\n') j++;
        i64 e = j;
        if (e > i && p[e - 1] == '\r') e--;
        Str *l = str_new(p + i, e - i);
        i = j + 1;
        if (line++ == 0) {
            first = l;
            continue;
        }
        if (l->len == 0) break;
        if (l->p[0] == ' ' || l->p[0] == '\t') { // a continued line
            if (q->nh == 0) return bad_request(c, 400, 0), true;
            i64 a = 0, b = l->len;
            while (a < b && (l->p[a] == ' ' || l->p[a] == '\t')) a++;
            while (b > a && (l->p[b - 1] == ' ' || l->p[b - 1] == '\t')) b--;
            Str *t = str_new(l->p + a, b - a);
            if (!valid_field_value(t)) return bad_request(c, 400, 0), true;
            Header *h = &q->h[q->nh - 1];
            h->value = h->value->len ? rt_cat(rt_cat(h->value, S(" ")), t) : t;
            continue;
        }
        i64 colon = 0;
        while (colon < l->len && l->p[colon] != ':') colon++;
        if (colon == l->len) return bad_request(c, 400, 0), true;
        Str *k = str_new(l->p, colon);
        bool spaced = false;
        for (i64 x = 0; x < k->len; x++) {
            if (k->p[x] == ' ') spaced = true;
            else if (!is_tchar(k->p[x])) return bad_request(c, 400, 0), true;
        }
        if (k->len == 0) return bad_request(c, 400, 0), true;
        if (spaced) bad_name = true;
        i64 a = colon + 1, b = l->len;
        while (a < b && (l->p[a] == ' ' || l->p[a] == '\t')) a++;
        while (b > a && (l->p[b - 1] == ' ' || l->p[b - 1] == '\t')) b--;
        Str *v = str_new(l->p + a, b - a);
        if (!valid_field_value(v)) return bad_request(c, 400, 0), true;
        if (q->nh == caph) {
            Header *nh = rt_alloc(sizeof(Header) * caph * 2, SCAN);
            memcpy(nh, q->h, sizeof(Header) * q->nh);
            q->h = nh, caph *= 2;
        }
        q->h[q->nh].key = spaced ? k : canonical(k), q->h[q->nh].value = v, q->nh++;
    }
    // the request line: METHOD URI PROTO
    i64 s1 = 0;
    while (s1 < first->len && first->p[s1] != ' ') s1++;
    i64 s2 = s1 + 1;
    while (s2 < first->len && first->p[s2] != ' ') s2++;
    if (s1 >= first->len || s2 >= first->len) return bad_request(c, 400, 0), true;
    q->method = str_new(first->p, s1);
    q->uri = str_new(first->p + s1 + 1, s2 - s1 - 1);
    q->proto = str_new(first->p + s2 + 1, first->len - s2 - 1);
    q->major = 1;
    Str *pr = q->proto;
    if (pr->len == 8 && memcmp(pr->p, "HTTP/1.1", 8) == 0) q->minor = 1;
    else if (pr->len == 8 && memcmp(pr->p, "HTTP/1.0", 8) == 0) q->minor = 0;
    else {
        if (pr->len != 8 || memcmp(pr->p, "HTTP/", 5) || pr->p[6] != '.' || pr->p[5] < '0' || pr->p[5] > '9' || pr->p[7] < '0' || pr->p[7] > '9')
            return bad_request(c, 400, 0), true;
        q->major = pr->p[5] - '0';
        q->minor = pr->p[7] - '0';
    }
    if (!token(q->method)) return bad_request(c, 400, 0), true;
    Str *u = q->uri, *uhost = 0;
    bool conn_auth = strEq(q->method, S("CONNECT")) && u->len > 0 && u->p[0] != '/';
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
    if (v11 && nhost == 0 && !strEq(q->method, S("CONNECT"))) return bad_request(c, 400, "missing required Host header"), true;
    Str *hhost = nhost ? header(q, "Host") : S("");
    if (nhost && !valid_host(hhost)) return bad_request(c, 400, "malformed Host header"), true;
    q->host = uhost->len ? uhost : hhost;
    if (bad_name) return bad_request(c, 400, "invalid header name"), true;
    Str *expect = header(q, "Expect");
    bool cont = has_token(expect, "100-continue") && v11; // 100 Continue is sent when the route reads the body
    if (expect && expect->len && !has_token(expect, "100-continue")) { // net/http: 417 for any other expectation
        bool head = strEq(q->method, S("HEAD")); // an answer to HEAD without a body has no length in net/http
        queue_raw(c, rt_sprintf("HTTP/1.%d 417 Expectation Failed\r\nConnection: close\r\nDate: %s\r\n%c\r\n", (i64)(v11 ? 1 : 0), rt_http_date(), head ? "" : "Content-Length: 0\r\n"), true, false);
        return true;
    }
    List *allow;
    Route *r = find_route(q, &allow);
    // the body: all of it for a route (up to max_body + 1 kept), else at most 256 KB are taken in
    i64 limit = r ? max_body + 1 : 0;
    Body body = {{0}, 0, false, false, 0, 0};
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
            int done = chunked(c->in.p + c->at, n, end, &body, limit, &reqend);
            if (!done && !c->eof && !(r && body.b.n > max_body && n - end > max_body + (1 << 20))) {
                c->reading = c->body_wait = c->isch_wait = true;
                c->body_need = body.left > 0 ? body.left - (n - body.resume) : 0;
                return false;
            }
            if (!done && !c->eof) { // past the limit: answer() drains 100 MB + body.Close() drains up to 256 KB more
                reqend = body.resume;
                i64 partial = body.left > 0 ? (n - body.resume < body.left ? n - body.resume : body.left) : 0;
                c->ch_left = body.left, c->ch_budget = (i64)(100 << 20) + (256 << 10) + 1 - (body.total - partial - (max_body + 1));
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
            buf_add(&body.b, p + end, take);
            body.total = have;
            reqend = end + have;
        }
    }
    bool waits = !r && close && !c->drain && !(cont && !isch); // closeWriteAndWait of net/http after a large body that no route takes
    if (!r && clen > 0 && !isch && req_close(q))
        waits = false;
    c->at += reqend;
    c->scanned = c->nl_from = c->hl = c->hj = 0;
    c->served++;
    c->last_post = strEq(q->method, S("POST"));
    c->t0 = 0, c->idle_at = now_s(), c->body_wait = c->isch_wait = false, c->body_need = 0;
    c->reading = false;
    c->cont = false;
    // HTTP/1.0: keep-alive as wantsHttp10KeepAlive says (hasToken of the first line), close tokens or not (respond)
    if ((q->minor != 0 && wants_close(q)) || shutting) close = true;
    bool req_head = strEq(q->method, S("HEAD"));
    bool req_http10 = q->minor == 0;
    bool req_keep10 = req_http10 && go_has(header(q, "Connection"), "keep-alive");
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
    q->body = buf_done(&body.b);
    q->big = q->body->len > max_body;
    if (q->big) q->body = S("");
    q->vars = q->vars ? q->vars : list_new(0, 8, SCAN);
    q->no_query = !parse_query(q);
    Coro *co = coro_spawn(CORO_ROUTE);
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
    coro_enter(co);
    if (co->done) {
        coro_reap(co);
        return true;
    }
    // Route suspended (rt_wait / sleep / send): freeze pipelining on c until it finishes.
    return false;
}

// --- the loop ---

static void conn_new(i64 fd) {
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
    i64 one = 1;
    sc(208, 105, fd, 6, 1, (i64)&one, 4, 0); // TCP_NODELAY, as Go sets it
    if (!L) sc(0, 105, fd, 0xffff, 0x1022, (i64)&one, 4, 0); // SO_NOSIGPIPE
    poll_conn(c, true, false, true);
}

// Writes what can be written; false if the connection is finished and closed.
static bool flush_conn(Conn *c) {
    if (!c || c->closed) return false;
    if (c->hold && c->drain && !c->eof) return true;
    c->hold = false;
    while (c->sent < c->out.n) {
        // a client that went away is no SIGPIPE: MSG_NOSIGNAL on Linux, SO_NOSIGPIPE on macOS
        i64 w = L ? sc(206, 0, c->fd, (i64)(c->out.p + c->sent), c->out.n - c->sent, 0x4000, 0, 0) : sys_write(c->fd, c->out.p + c->sent, c->out.n - c->sent);
        if (w == -EINTR_) continue;
        if (again(w)) {
            poll_conn(c, c->poll_r, true, false);
            return true;
        }
        if (w <= 0) {
            conn_close_ptr(c);
            return false;
        }
        c->sent += w;
    }
    c->out.n = 0, c->sent = 0;
    if (c->out.cap > 1 << 16) c->out = (Buf){0};
    if (c->poll_w) poll_conn(c, c->poll_r, false, false);
    if (c->qhead || c->active) return true; // never close/linger while queued answers or active coroutine remain
    if (c->closing && c->drain && !c->eof) return true; // the rest of the body first
    if (c->closing && c->waitclose) { // shut the writing side, read nothing more, close after 500 ms
        sc(210, 134, c->fd, 1, 0, 0, 0, 0);
        if (L) sc(21, 0, poll_fd, 2, c->fd, 0, 0, 0); // EPOLL_CTL_DEL
        else {
            i64 e[8];
            kev(e, c->fd, -1, 2), kev(e + 4, c->fd, -2, 2); // EV_DELETE
            sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
        }
        c->linger = now_ms_() + 500, c->reading = false;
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

// --- mc-threads: connections that move to another worker ---
//
// A connection at rest (nothing read that is not answered, nothing to be written) is only a file descriptor. It may move when
// its worker is stuck in a route (the watcher sends a signal, give_signal), or when another worker has nothing to do and
// clearly fewer (give_some, from the loop). Nothing here allocates.
#ifdef __APPLE__
typedef struct MsgHdr { void *name; u32 namelen; void *iov; i32 iovlen; void *ctl; u32 ctllen; i32 flags; } MsgHdr;
typedef struct Cmsg { u32 len; i32 level, type; } Cmsg;
enum { SOL_SOCK = 0xffff, CTL_ALIGN = 4 };
#else
typedef struct MsgHdr { void *name; u32 namelen; void *iov; u64 iovlen; void *ctl; u64 ctllen; i32 flags; } MsgHdr;
typedef struct Cmsg { u64 len; i32 level, type; } Cmsg;
enum { SOL_SOCK = 1, CTL_ALIGN = 8 };
#endif
enum { GIVE_MAX = 64 };

static bool at_rest(Conn *c) {
    return !c->closed && !c->active && !c->qhead && !c->closing && !c->stop_read && !c->drain && !c->linger && !c->eof && !c->body_wait && !c->pending_work
        && !c->reading && c->in.n == c->at && c->out.n == 0 && c->served > 0;
}

static bool send_fds(i64 to, i64 *fds, i64 n) { // to the box of another process
    i32 b[1 + GIVE_MAX]; // who gives, and under which numbers: macOS may lose a descriptor that its sender closes before it has
    b[0] = (i32)(mc_me | mc_gen(mc_me) << 8); // arrived, so the taker says when (Chromium does the same)
    for (i64 i = 0; i < n; i++) b[1 + i] = (i32)fds[i];
    u64 iov[2] = {(u64)b, 4 + 4 * n};
    u64 ctl[(sizeof(Cmsg) + 4 * GIVE_MAX + 15) / 8];
    Cmsg *h = (Cmsg *)ctl;
    h->len = sizeof(Cmsg) + 4 * n, h->level = SOL_SOCK, h->type = 1; // SCM_RIGHTS
    for (i64 i = 0; i < n; i++) ((i32 *)(h + 1))[i] = (i32)fds[i];
    MsgHdr m = {0, 0, iov, 1, ctl, (sizeof(Cmsg) + 4 * n + CTL_ALIGN - 1) & ~(u64)(CTL_ALIGN - 1), 0};
    return sc(211, 28, mc_get(MC_BOX_W, to), (i64)&m, 0, 0, 0, 0) >= 0;
}

static i64 recv_fds(i64 *fds) { // from the own box, at most GIVE_MAX; 0: nothing there
    for (;;) {
        i32 b[1 + GIVE_MAX];
        u64 iov[2] = {(u64)b, sizeof b};
        u64 ctl[(sizeof(Cmsg) + 4 * GIVE_MAX + 31) / 8];
        MsgHdr m = {0, 0, iov, 1, ctl, sizeof ctl, 0};
        if (sc(212, 27, mc_get(MC_BOX_R, mc_me), (i64)&m, L ? 0x40000000 : 0, 0, 0, 0) <= 0) return 0;
        Cmsg *h = (Cmsg *)ctl;
        if (m.ctllen < sizeof *h || h->type != 1) continue;
        i64 k = ((i64)h->len - (i64)sizeof *h) / 4;
        for (i64 i = 0; i < k; i++) {
            fds[i] = ((i32 *)(h + 1))[i];
            if (!L) mc_ring_put(b[0] & 255, (i64)(b[0] >> 8) << 32 | b[1 + i]);
        }
        return k;
    }
}

static i64 give(i64 to, i64 max) {
    i64 n = 0, fds[GIVE_MAX];
    if (max > GIVE_MAX) max = GIVE_MAX;
    Conn *gone[GIVE_MAX];
    for (i64 i = nconns - 1; i >= 0 && n < max; i--)
        if (at_rest(conns[i])) gone[n] = conns[i], fds[n++] = conns[i]->fd;
    if (!n) return 0;
    if (mc_threads) {
        i64 e[4 * 2 * GIVE_MAX];
        for (i64 i = 0; i < n; i++) {
            if (L) sc(21, 0, poll_fd, 2, fds[i], 0, 0, 0); // EPOLL_CTL_DEL
            else kev(e + 8 * i, fds[i], -1, 2), kev(e + 8 * i + 4, fds[i], -2, 2);
        }
        if (!L) sc(0, 363, poll_fd, (i64)e, 2 * n, 0, 0, 0);
        i64 k = 0;
        while (k < n && mc_ring_put(to, fds[k])) k++;
        for (i64 i = k; i < n; i++) gone[i]->poll_r = false, poll_conn(gone[i], true, false, true); // the ring is full: they stay
        n = k;
        u8 b = 1;
        sys_write(mc_get(MC_PIPE_W, to), &b, 1);
    } else {
        if (!send_fds(to, fds, n)) return 0;
        i64 e[4 * 2 * GIVE_MAX];
        for (i64 i = 0; i < n; i++) {
            if (L) sc(21, 0, poll_fd, 2, fds[i], 0, 0, 0), sclose(fds[i]);
            else kev(e + 8 * i, fds[i], -1, 2), kev(e + 8 * i + 4, fds[i], -2, 2);
        }
        if (!L) sc(0, 363, poll_fd, (i64)e, 2 * n, 0, 0, 0);
    }
    for (i64 i = 0; i < n; i++) {
        Conn *c = gone[i];
        c->closed = true, c->fd = -1;
        i64 x = c->idx;
        conns[x] = conns[--nconns], conns[x]->idx = x, c->idx = -1;
    }
    mc_conns_add(to, n), mc_conns_add(mc_me, -n);
    mc_moved(n, 0);
    return n;
}

static void take_one(i64 fd) {
    conn_new(fd);
    Conn *c = conns[nconns - 1];
    c->served = 1, c->t0 = 0, c->deadline = now_s() + 120;
}

static void take(void) { // connections that others gave
    i64 n = 0, fds[GIVE_MAX];
    if (mc_threads)
        for (i64 fd; (fd = mc_ring_get()) >= 0; n++) take_one(fd);
    else
        for (i64 k; (k = recv_fds(fds)) > 0; n += k)
            for (i64 i = 0; i < k; i++) take_one(fds[i]);
    mc_moved(0, n);
}

// This worker is stuck, and connections were on their way to it: on to the next one.
static void pass_on(void) {
    i64 fds[GIVE_MAX];
    for (i64 to; (to = mc_target(false)) >= 0;) {
        i64 k = 0;
        if (mc_threads) {
            while (k < GIVE_MAX && (fds[k] = mc_ring_get()) >= 0) k++;
            i64 sent = 0;
            while (sent < k && mc_ring_put(to, fds[sent])) sent++;
            for (i64 i = sent; i < k; i++) mc_ring_put(mc_me, fds[i]); // the ring of the other one is full
            if (k && !sent) return;
            u8 b = 1;
            if (sent) sys_write(mc_get(MC_PIPE_W, to), &b, 1);
            if (!k) return;
            k = sent;
        } else {
            if (!(k = recv_fds(fds))) return;
            bool ok = send_fds(to, fds, k) || send_fds(mc_me, fds, k);
            if (L || !ok)
                for (i64 i = 0; i < k; i++) sclose(fds[i]);
        }
        mc_conns_add(to, k), mc_conns_add(mc_me, -k);
        mc_moved(k, 0);
    }
}

static void give_some(i64 ready, i64 now) { // from the loop: requests wait here for each other and another one has nothing to do
    static i64 last;
    if (ready < 2 || nconns < 4 || now - last < 20000000) return;
    i64 to = mc_target(true);
    if (to < 0) return;
    i64 d = nconns - mc_get(MC_CONNS, to);
    if (d >= 4) give(to, d / 2), last = now;
}

__attribute__((used)) static void give_signal(i64 sig, u8 *info, u8 *uc) {
    (void)sig, (void)info, (void)uc;
    if (!mc_may_give) return; // the next one comes in 2 ms
    mc_may_give = false;
    pass_on();
    for (i64 k = 0; k < 64 && nconns > 1; k++) {
        i64 to = mc_target(false);
        if (to < 0 || !give(to, 4)) break;
    }
    mc_may_give = true;
}

void rt_catch_signal(i64 sig, u64 handler);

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
            Buf nb = {0};
            buf_add(&nb, c->out.p, i + 2);
            buf_c(&nb, "Connection: close\r\n");
            buf_add(&nb, c->out.p + i + 2, c->out.n - i - 2);
            c->out = nb;
            return;
        }
}

static void work(Conn *c) {
    if (!c || c->closed || c->active) return;
    while (c->chd && c->ch_left != 0 && c->ch_budget > 0 && c->ch_left != -3) { // a chunked body (see serve_one)
        i64 avail = c->in.n - c->at;
        if (c->ch_left > 0) {
            i64 k = avail < c->ch_left ? avail : c->ch_left;
            if (k > c->ch_budget) k = c->ch_budget;
            c->at += k, c->ch_left -= k, c->ch_budget -= k;
            if (c->ch_left > 0) break;
            c->ch_left = -4; // the CR LF after the chunk
            if (c->ch_budget == 0) break;
        }
        if (c->ch_left == -4) {
            if (c->in.n - c->at < 2) break;
            bool crlf = c->in.p[c->at] == '\r' && c->in.p[c->at + 1] == '\n';
            c->at += 2;
            if (!crlf) { c->ch_left = -3; break; } // broken: closed
            c->ch_left = -1;
        }
        Body b = {{0}, 0, false, false, 0, 0};
        const u8 *q0 = c->ch_left == -2 ? (const u8 *)"0\r\n" : 0;
        i64 end = 0;
        if (q0) { // the trailer: parsed after a size line of 0
            Buf t = {0};
            buf_c(&t, "0\r\n");
            buf_add(&t, c->in.p + c->at, c->in.n - c->at);
            int r = chunked(t.p, t.n, 0, &b, 0, &end);
            if (!r) break;
            c->at += end - 3, c->ch_left = b.err ? -3 : 0;
            break;
        }
        int r = chunked(c->in.p + c->at, c->in.n - c->at, 0, &b, 0, &end);
        if (r) { c->ch_budget -= b.total, c->at += end, c->ch_left = b.err ? -3 : (c->ch_budget <= 0 ? -1 : 0); break; }
        i64 partial = b.left > 0 ? (c->in.n - c->at - b.resume < b.left ? c->in.n - c->at - b.resume : b.left) : 0;
        c->ch_budget -= b.total - partial;
        c->at += b.resume, c->ch_left = b.left;
        if (b.left == -1 && b.resume == 0) break; // a size line still to come
    }
    if (c->chd && c->ch_left != 0 && c->ch_budget > 0 && c->ch_left != -3 && !c->eof) {
        c->reading = c->body_wait = true, c->t0 = c->t0 ? c->t0 : now_s();
    } else if (c->chd) { // the chunked body is read away: the answer goes
        if (c->ch_left != 0) { // 100 MB + 256 KB (tooBig: closeWriteAndWait) or broken: the answer says Connection: close
            bool was_closing = c->closing || c->stop_read;
            if (c->qtail) c->qtail->waitclose = c->ch_left != -3, c->stop_read = true;
            else c->closing = true, c->waitclose = c->ch_left != -3;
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
    while (!c->closed && !c->closing && !c->stop_read && !c->drain && !c->active && !(mc_on && c->qhead) && serve_one(c)) { // the next request may see what waits for the disk
        if (c->out.n - c->sent > 1 << 20) break;
    }
    if (c->closed) return;
    if (c->at > 0 && (c->at == c->in.n || c->at > 1 << 16)) { // drop what was used
        i64 rest = c->in.n - c->at;
        Buf nb = {0};
        if (rest) buf_add(&nb, c->in.p + c->at, rest);
        c->in = nb, c->at = 0;
    }
    // net/http: ReadHeaderTimeout 10 s and ReadTimeout 1 min from the start of a request (the first one
    // at the accept, later ones when 4 bytes of them have come), IdleTimeout 2 min in between
    i64 now = now_s();
    if (!c->t0 && c->in.n - c->at >= 4) c->t0 = now;
    c->deadline = c->t0 ? c->t0 + (c->body_wait ? 60 : 10) : c->idle_at + 120;
    if (shutting && !c->reading && !c->active && !c->qhead && c->out.n == 0) c->closing = true;
    if (!c->active || !c->active->wait_write) flush_conn(c);
}

static void on_read_active(Conn *c, bool err_hup) {
    Coro *co = c->active;
    if (!co) return;
    if (co->is_events) {
        if (err_hup) {
            c->eof = true, co->write_err = true, co->client_gone = true, co->wake_now = true;
            poll_conn(c, false, c->poll_w, false);
            return;
        }
        u8 tmp[4096];
        for (;;) {
            i64 r = sys_read(c->fd, tmp, sizeof tmp);
            if (r == -EINTR_) continue;
            if (again(r)) break;
            if (r <= 0) {
                c->eof = true, co->client_gone = true, co->wake_now = true;
                if (r < 0) co->write_err = true;
                poll_conn(c, false, c->poll_w, false);
                return;
            }
            if (c->in.n - c->at < 65536) buf_add(&c->in, tmp, r);
            if (r < (i64)sizeof tmp) break;
        }
        return;
    }
    // Non-Events route waiting: freeze pipelining, detect disconnect cleanly.
    if (err_hup) {
        conn_close_ptr(c);
        return;
    }
    u8 tmp[4096];
    for (;;) {
        i64 have = c->in.n - c->at;
        if (have >= 65536) {
            poll_conn(c, false, c->poll_w, false);
            return;
        }
        i64 want = 65536 - have;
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
}

static void on_read(Conn *c) {
    u8 tmp[65536];
    i64 total_read = 0;
    for (;;) {
        if (c->closed || c->active) return;
        if ((c->closing || c->stop_read) && !c->drain) break;
        i64 want;
        if (c->drain && !c->chd) {
            if (c->drain < 4096) want = 4096;
            else if (c->drain < (i64)sizeof tmp + 8192) want = c->drain < 8192 ? c->drain : 8192;
            else want = (i64)sizeof tmp;
        } else if (c->chd) {
            if (c->ch_left > 0) {
                i64 lim = c->ch_left < c->ch_budget ? c->ch_left + 2 : c->ch_budget;
                want = lim < (i64)sizeof tmp ? lim : (i64)sizeof tmp;
                if (want <= 0) want = 1;
            } else {
                want = 4096;
            }
        } else if (c->body_wait) {
            if (!c->isch_wait) {
                if (c->body_need < 4096) want = 4096;
                else if (c->body_need > (i64)sizeof tmp && c->body_need < (i64)sizeof tmp + 4096) want = 32768;
                else want = c->body_need < (i64)sizeof tmp ? c->body_need : (i64)sizeof tmp;
            } else {
                want = c->body_need > 4096 ? (c->body_need < (i64)sizeof tmp ? c->body_need : (i64)sizeof tmp) : 4096;
            }
        } else {
            // Read to 4,096-byte boundaries for headers, matching net/http's bufio.Reader, so that
            // unread bytes past a rejected or closing request and the 1 MB + 4 KB read limit match Go.
            i64 have = c->in.n - c->at;
            want = 4096 - (have & 4095);
            if (have < MAX_HEADER && have + want > MAX_HEADER) want = MAX_HEADER - have;
        }
        i64 r = sys_read(c->fd, tmp, want);
        if (r == -EINTR_) continue;
        if (again(r)) break;
        if (r <= 0) {
            c->eof = true;
            work(c);
            break;
        }
        total_read += r;
        if (c->drain && !c->chd && c->in.n == c->at) {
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
        if (c->out.n - c->sent > (1 << 20)) break;
        if (r < want || total_read >= MAX_HEADER + (4 << 20)) break;
    }
    if (!c->closed && !c->active && !c->qhead && c->eof && c->out.n == 0 && !c->linger) conn_close_ptr(c);
}

static void finish_coro(Coro *co, bool run_next) {
    Conn *resume_c = (co->kind == CORO_ROUTE && conn_alive(co->conn, co->conn_gen)) ? co->conn : 0;
    coro_reap(co);
    if (!resume_c || resume_c->closed) return;
    if (!resume_c->eof && !resume_c->poll_r) poll_conn(resume_c, true, resume_c->poll_w, false);
    if (!flush_conn(resume_c)) return;
    if (!resume_c->closed && !resume_c->active && !resume_c->closing && !resume_c->stop_read && !resume_c->drain && !resume_c->qhead && resume_c->in.n > resume_c->at) {
        if (run_next) work(resume_c);
        else resume_c->pending_work = true;
    }
}

static void flush_queued(Conn *c, i64 synced, bool lost_pass, bool run_next) {
    if (!c || c->closed || !c->qhead) return;
    while (c->qhead && (lost_pass || c->qhead->wait <= synced)) {
        RespQ *q = c->qhead;
        c->qhead = q->next;
        if (!c->qhead) c->qtail = 0;
        if (q->is_raw) {
            out_add(c, q->raw);
            if (q->waitclose) c->waitclose = true;
            if (q->close) c->closing = true;
        } else {
            Answer *a = q->a;
            if (lost_pass && rt_data_lost && rt_data_lost(q->wait)) a = json_error(500, S("internal error"));
            c->hold_at = c->out.n;
            mc_pos = q->pos;
            respond_flags(c, q->head, q->http10, q->keep10, a, q->close);
            if (q->arena >= 0) rt_arena_end(q->arena);
            if (q->waitclose) c->waitclose = true;
            unread(c, q->waits);
        }
    }
    if (flush_conn(c) && !c->closed && !c->active && !c->closing && !c->stop_read && !c->drain && !c->qhead && c->in.n > c->at && !c->body_wait) {
        if (run_next) work(c);
        else c->pending_work = true;
    }
}

static void sync_and_flush(void) {
    if (!rt_data_sync) return;
#ifdef MC_PROF
    extern bool mc_dirty(void);
    bool mc_d = mc_dirty();
    u64 mc_0 = mc_t();
#endif
    i64 synced = mc_on ? mc_get(MC_DURABLE, 0) : rt_data_sync();
#ifdef MC_PROF
    mc_turns++;
    if (mc_d) mc_sync_t += mc_t() - mc_0, mc_sync_n++;
#endif
    if (synced == -1) {
        for (i64 i = nconns - 1; i >= 0; i--)
            if (i < nconns) flush_queued(conns[i], 0, true, false);
        // Before running any new route, resume every suspended coroutine (table.h & wait.h)
        Str *why = S("the data was read again from the disk while the route waited");
        for (Coro *co = coro_all, *next; co; co = next) {
            next = co->next;
            if (co->wait_sync) {
                co->sync_lost = rt_data_lost && rt_data_lost(co->sync_seq);
                co->wait_sync = false;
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
    for (i64 i = nconns - 1; i >= 0; i--)
        if (i < nconns) flush_queued(conns[i], synced, false, true);
    for (Coro *co = coro_all, *next; co; co = next) {
        next = co->next;
        if (co->wait_sync && co->sync_seq <= synced && (!conn_alive(co->conn, co->conn_gen) || !co->conn->qhead)) {
            co->wait_sync = false;
            coro_enter(co);
            if (co->done) finish_coro(co, true);
        }
    }
}

static void accept_all(void) {
    for (;;) {
        if (mc_on && !mc_conn_room(nconns)) return; // another worker has fewer
        i64 fd = L ? sc(242, 0, listen_fd, 0, 0, 0x800 | 0x80000, 0, 0) : sc(0, 30, listen_fd, 0, 0, 0, 0, 0);
        if (fd == -EINTR_) continue;
        if (fd < 0) return;
        conn_new(fd);
        if (mc_on) mc_conns_add(mc_me, 1); // only ever added to: another worker adds what it gives
    }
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

// serve_(port, data, max_body, host) with the routes and every blocks of the program
static void serve_loop(i64 workers);
static i64 mc_env(const char *name, i64 not_set);

static void listen_close(void) {
    if (listen_fd >= 0 && !mc_threads) sclose(listen_fd); // threads share it: it goes with the process
    listen_fd = -1;
}

static void watch(i64 fd, u64 tag) {
    if (L) {
        EpollEvent ev = {1, tag};
        sc(21, 0, poll_fd, 1, fd, (i64)&ev, 0, 0);
    } else {
        i64 e[4];
        kev_u(e, fd, -1, 1, tag);
        sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
    }
}

// --- mc-threads: worker threads ---
//
// A thread starts as a forked process does: with a copy of the whole state of the runtime and of the program's globals.
// The copy is the __DATA segment; x28 holds its address, and tstate.py has made every access to a changing global relative to
// x28. So the source is the same for threads and processes. What lies in the heap of the start is not copied: it is frozen.
#ifdef __APPLE__
int pthread_kill(void *t, int sig);
int pthread_create(void **t, const void *attr, void *(*f)(void *), void *arg);
int pthread_attr_init(void *a);
int pthread_attr_setstacksize(void *a, u64 n);
int pthread_attr_setdetachstate(void *a, int s);
void *pthread_self(void);
void *pthread_get_stackaddr_np(void *t);
extern u8 seg_lo[] __asm__("segment$start$__DATA"), seg_hi[] __asm__("segment$end$__DATA");
#else
static u8 *seg_lo, *seg_hi; // everything that can be written, as the program headers say
extern u8 __ehdr_start[];
__asm__(".text\n.globl _tstart\n_tstart:\n  adrp x28, .\n  b _start\n"); // tstate_elf.py puts the page of seg_lo here and makes it the entry
// A thread without a C library: clone(2), and the function runs on the new stack.
i64 mct_clone(void *top, void *arg, void *(*f)(void *));
__asm__(".text\n.globl mct_clone\nmct_clone:\n  mov x9, x1\n  mov x10, x2\n  mov x1, x0\n  mov w0, #0x0f00\n  movk w0, #0x5, lsl #16\n" // VM FS FILES SIGHAND THREAD SYSVSEM
        "  mov x2, #0\n  mov x3, #0\n  mov x4, #0\n  mov x8, #220\n  svc #0\n  cbz x0, 1f\n  ret\n"
        "1: mov x29, #0\n  mov x30, #0\n  mov x0, x9\n  blr x10\n  mov x0, #0\n  mov x8, #93\n  svc #0\n");
#endif
void rt_gc_fresh(u8 *top, u64 *lo, u64 *hi);
i64 rt_gc_arena_list(u64 *out, i64 max);
void rt_thread_state(u8 *lo, u8 *hi);
typedef struct Start {
    u8 *block;
    i64 me, workers;
    u8 *hi; // Linux: the end of its stack
} Start;
static i64 mct_alive; // only of the first thread
static i64 *mct_left; // the address of the first thread's mct_alive

static __attribute__((noinline)) void mct_run(Start *a) {
#ifdef __APPLE__
    u8 *hi = pthread_get_stackaddr_np(pthread_self());
#else
    u8 *hi = a->hi;
#endif
    rt_thread_state(hi - (16 << 20), hi);
    rt_gc_fresh(hi, 0, 0);
    mc_me = a->me;
    if (mc_me != 0) neverys = 0;
    EveryState *es = everys_st;
    if (neverys) everys_st = rt_alloc(sizeof *es * neverys, SCAN), memcpy(everys_st, es, sizeof *es * neverys);
    last_synced = mc_get(MC_DURABLE, 0);
    serve_loop(a->workers);
    __atomic_fetch_sub(mct_left, 1, __ATOMIC_SEQ_CST);
}

static __attribute__((noinline)) void *mct_entry(void *arg) {
    u64 was;
    __asm__ volatile("mov %0, x28\n\tmov x28, %1" : "=&r"(was) : "r"(((Start *)arg)->block) : "memory");
    mct_run(arg);
    __asm__ volatile("mov x28, %0" : : "r"(was) : "memory");
    return 0;
}

static void mct_start(i64 workers) {
#ifndef __APPLE__
    typedef struct Ph { u32 type, flags; u64 off, vaddr, paddr, filesz, memsz, align; } Ph;
    Ph *ph = (Ph *)(__ehdr_start + *(u64 *)(__ehdr_start + 32));
    i64 nph = *(u16 *)(__ehdr_start + 56);
    u64 lo = ~(u64)0, hi = 0;
    for (i64 i = 0; i < nph; i++)
        if (ph[i].type == 1 && ph[i].flags & 2) lo = ph[i].vaddr < lo ? ph[i].vaddr : lo, hi = ph[i].vaddr + ph[i].memsz > hi ? ph[i].vaddr + ph[i].memsz : hi;
    seg_lo = (u8 *)(lo & ~(u64)4095), seg_hi = (u8 *)hi;
#endif
    u64 x28, size = (u64)(seg_hi - seg_lo), heap[2 * 512];
    __asm__("mov %0, x28" : "=r"(x28));
    if (x28 != (u64)seg_lo) failc("this program was not built for threads (tstate.py)");
    static Start st[64];
    mc_threads = true, mct_alive = workers, mct_left = &mct_alive;
    i64 nheap = rt_gc_arena_list(heap, 2 * 512);
    if (mc_env("ZEPTO_MC_RO", 0)) // a test: who writes into what was there before the threads?
        for (i64 i = 0; i < nheap; i += 2) sc(226, 74, (i64)heap[i], (i64)heap[i + 1], 1, 0, 0, 0);
    for (i64 i = 0; i < workers; i++) {
        u8 *b = sys_mmap(size);
        if (!b) failc("out of memory");
#ifdef __APPLE__
        memcpy(b, seg_lo, size);
#else
        for (i64 k = 0; k < nph; k++) // between two of them nothing may be there
            if (ph[k].type == 1 && ph[k].flags & 2) memcpy(b + (ph[k].vaddr - (u64)seg_lo), (void *)ph[k].vaddr, ph[k].memsz);
#endif
        for (u64 *p = (u64 *)b; p < (u64 *)(b + size); p++) // addresses of globals in globals
            if (*p - (u64)seg_lo <= size && *p != 0) // also the end: the last root of the collector ends there
                *p += (u64)(b - seg_lo);
        st[i] = (Start){b, i, workers};
        *(i64 **)(b + ((u8 *)&mct_left - seg_lo)) = &mct_alive;
    }
    rt_gc_fresh(rt_stack_hi, 0, 0); // this thread too leaves the old blocks alone
    for (i64 i = 0; i < workers; i++) {
#ifndef __APPLE__
        u8 *stack = sys_mmap(16 << 20);
        if (!stack) failc("no thread");
        st[i].hi = stack + (16 << 20);
        i64 t = mct_clone(st[i].hi, &st[i], mct_entry);
        if (t < 0) failc("no thread");
#else
        u64 attr[16];
        void *t;
        pthread_attr_init(attr), pthread_attr_setstacksize(attr, 16 << 20), pthread_attr_setdetachstate(attr, 2);
        if (pthread_create(&t, attr, mct_entry, &st[i])) failc("no thread");
#endif
        mc_set(MC_PID, i, (i64)t);
    }
}

static void mc_pipe(i64 what, i64 i) {
#ifdef __APPLE__
    int pipe(int *);
#endif
    i32 p[2] = {-1, -1};
#ifdef __APPLE__
    pipe(p);
#else
    sc(59, 0, (i64)p, 0, 0, 0, 0, 0);
#endif
    if (p[0] < 0) failc("no pipe");
    nonblock(p[0]), nonblock(p[1]);
    mc_set(what, i, p[0]), mc_set(what + 1, i, p[1]);
}

// The process that was started: it keeps the journal, passes signals on and ends when the workers have.
#ifdef __APPLE__
int usleep(unsigned);
#else
i64 usleep(u32 us);
#endif
static i64 mc_fork(void) {
#ifdef __APPLE__
    int fork(void);
    return fork();
#else
    return sc(220, 0, 17, 0, 0, 0, 0, 0);
#endif
}

static i64 mc_parent(i64 *pids, i64 n, bool stats) { // -1: the service has ended; else this is a new process for worker i
    poll_fd = L ? sc(20, 0, 0x80000, 0, 0, 0, 0, 0) : sc(0, 362, 0, 0, 0, 0, 0, 0);
    sigs();
    watch(mc_get(MC_JPIPE_R, 0), TAG_PIPE);
    i64 alive = mc_super ? 1 : n, quiet = 0;
    for (u64 turn = 0; mc_threads ? __atomic_load_n(&mct_alive, __ATOMIC_SEQ_CST) > 0 : alive > 0;) {
        i64 did = mc_batch(mc_append);
        if (did < 0) {
            rt_write_all(2, (const u8 *)"cannot store the data (prototype: stop)\n", 40);
            for (i64 i = 0; i < n; i++) sc(129, 37, pids[i], 9, 1, 0, 0, 0);
            sys_exit(1);
        }
        bool busy = false;
        if (mc_move && !mc_super) {
            i64 stuck[64], k;
            busy = mc_watch(stuck, &k);
            for (i64 i = 0; i < k; i++) {
#ifdef __APPLE__
                if (mc_threads) pthread_kill((void *)mc_get(MC_PID, stuck[i]), 16);
                else
#else
                if (mc_threads) sc(131, 0, sc(172, 0, 0, 0, 0, 0, 0, 0), mc_get(MC_PID, stuck[i]), 23, 0, 0, 0); // tgkill
                else
#endif
                    sc(129, 37, mc_get(MC_PID, stuck[i]), L ? 23 : 16, 1, 0, 0, 0);
            }
            quiet = busy ? 0 : quiet + 1;
            if (quiet == 5) mc_watch_sleeps(true); // 10 ms without a route: from now on the next route wakes the watcher
            if (quiet && quiet < 5) busy = true;
        }
        if (did && (++turn & 63)) continue;
        i64 evs[64], k;
        if (!did) mc_set(MC_JSLEEP, 0, 1);
        i64 ms = did || mc_get(MC_WORK, 0) ? 0 : busy ? 2 : mc_threads && shutting ? 5 : mc_respawn ? 10 : 200;
        if (L) k = sc(22, 0, poll_fd, (i64)evs, 16, ms, 0, 8);
        else {
            i64 ts[2] = {0, ms * 1000000};
            k = sc(0, 363, poll_fd, 0, 0, (i64)evs, 16, (i64)ts);
        }
        mc_set(MC_JSLEEP, 0, 0);
        for (i64 i = 0; i < k; i++) {
            bool sig = L ? ((EpollEvent *)evs + i)->data == TAG_SIG : (short)(evs[4 * i + 1] & 0xffff) == -6;
            u8 b[128];
            if (!sig) {
                sys_read(mc_get(MC_JPIPE_R, 0), b, sizeof b);
                continue;
            }
            if (L) sys_read(sig_fd, b, sizeof b);
            for (i64 j = 0; j < n; j++)
                if (pids[j]) sc(129, 37, pids[j], 15, 1, 0, 0, 0);
                else if (L && mc_threads && !shutting) sc(131, 0, sc(172, 0, 0, 0, 0, 0, 0, 0), mc_get(MC_PID, j), 15, 0, 0, 0); // each thread its own
            shutting = true;
        }
        for (i64 i = 0; i < n; i++) {
            i32 st = 0;
            if (!pids[i] || sc(260, 7, pids[i], (i64)&st, 1, 0, 0, 0) != pids[i]) continue;
            pids[i] = 0, alive--;
            if (st == 0 && shutting) continue;
            Str *l = rt_sprintf("worker %d ended with status %d\n", i, (i64)st);
            rt_write_all(2, l->p, l->len);
            if (mc_respawn && !shutting && mc_worker_died(i, mc_super)) {
                i64 pid = mc_fork();
                if (pid == 0) {
                    sclose(poll_fd), poll_fd = -1;
                    if (L) sclose(sig_fd), sig_fd = -1;
                    return i;
                }
                pids[i] = pid, alive++;
                mc_set(MC_PID, i, pid);
                continue;
            }
            for (i64 j = 0; j < n; j++)
                if (pids[j]) sc(129, 37, pids[j], 9, 1, 0, 0, 0);
            sys_exit(1);
        }
    }
    while (mc_batch(mc_append) > 0) {}
    if (stats) {
        Str *h = mc_holds();
        rt_write_all(2, h->p, h->len);
    }
    if (stats)
        for (i64 i = 0; i < n; i++) {
            Str *l = rt_sprintf("worker %d: gave %d connections, took %d, signals %d\n", i, mc_get(MC_GIVEN, i), mc_get(MC_TAKEN, i), mc_get(MC_SIGNALS, i));
            rt_write_all(2, l->p, l->len);
            l = rt_sprintf("worker %d: reads %d writes %d reruns %d; shared memory: %d live, %d taken\n", i, mc_get(MC_READS, i), mc_get(MC_WRITES, i), mc_get(MC_RERUNS, i), mc_get(MC_LIVE, 0), mc_get(MC_TOP, 0));
            rt_write_all(2, l->p, l->len);
        }
    return -1;
}

static i64 mc_env(const char *name, i64 not_set) {
    extern char **rt_envp;
    i64 n = 0;
    while (name[n]) n++;
    for (char **e = rt_envp; e && *e; e++)
        if (memcmp(*e, name, n) == 0 && (*e)[n] == '=') {
            i64 v = 0;
            for (char *c = *e + n + 1; *c >= '0' && *c <= '9'; c++) v = v * 10 + (*c - '0');
            return v;
        }
    return not_set;
}

void web_serve(i64 port, Str *data, i64 maxBody, Str *host, Routes *rs, Everys *es) {
    if (rt_in_test) failc("serve() does not run in a test: reach the routes with call(method, path)");
    conns = 0, nconns = capconns = 0;
    coro_all = 0, coro_cur = 0, ncoros = 0;
    everys_st = 0, neverys = 0;
    shutting = false, stop_expired = false, last_synced = 0;
    listen_fd = -1, poll_fd = -1, sig_fd = -1;
    if (rt_data_open) rt_data_open(data);
    else make_dir(data);
    start_everys(es);
    flushOut();
    prepare_routes(rs);
    call_routes_src = rs;
    max_body = maxBody;
    i64 workers = mc_env("ZEPTO_THREADS", 0);
    if (workers > 64) workers = 64;
    if (workers) {
        mc_show_pos = mc_env("ZEPTO_MC_POS", 0);
        mc_opt = mc_env("ZEPTO_MC_OPT", 1);
        mc_arenas = mc_env("ZEPTO_MC_ARENA", 1);
        for (i64 i = 0; i < 256; i++) mc_score[i] = 8;
        listen_on(port, host);
        mc_open(workers, mc_env("ZEPTO_MC_HUGE", 0));
        mc_pipe(MC_JPIPE_R, 0);
        for (i64 i = 0; i < workers; i++) mc_pipe(MC_PIPE_R, i);
        mc_respawn = mc_env("ZEPTO_MC_RESPAWN", 0);
        mc_super = mc_env("ZEPTO_MC_THREADS", 0) && mc_env("ZEPTO_MC_SUPER", 0);
        mc_move = mc_env("ZEPTO_MC_MOVE", 0) && workers > 1;
        if (mc_move && !mc_env("ZEPTO_MC_THREADS", 0))
            for (i64 i = 0; i < workers; i++) {
                i32 p[2] = {-1, -1};
                i64 big = 1 << 18;
                if (sc(199, 135, 1, 2, 0, (i64)p, 0, 0) < 0) failc("no sockets"); // socketpair(AF_UNIX, SOCK_DGRAM)
                for (i64 k = 0; k < 2; k++) nonblock(p[k]), sc(208, 105, p[k], SOL_SOCK, L ? 7 : 0x1001, (i64)&big, 4, 0), sc(208, 105, p[k], SOL_SOCK, L ? 8 : 0x1002, (i64)&big, 4, 0);
                mc_set(MC_BOX_R, i, p[0]), mc_set(MC_BOX_W, i, p[1]);
            }
        i64 pids[64] = {0};
        u32 m = (1 << (2 - 1)) | (1 << (15 - 1));
        u64 mask = m;
        L ? sc(135, 0, 0, (i64)&mask, 0, 8, 0, 0) : sc(0, 48, 1, (i64)&m, 0, 0, 0, 0);
        if (mc_env("ZEPTO_MC_THREADS", 0) && !mc_super) {
            mct_start(workers);
            mc_parent(pids, workers, mc_env("ZEPTO_MC_STATS", 0));
            if (rt_data_close) rt_data_close();
            return;
        }
        for (i64 i = 0; i < (mc_super ? 1 : workers); i++) {
            pids[i] = mc_fork();
            if (pids[i] < 0) failc("no process");
            if (pids[i]) mc_set(MC_PID, i, pids[i]);
            if (pids[i] == 0) {
                mc_me = i;
                break;
            }
        }
        if (mc_me < 0) {
            if (!mc_respawn) sclose(listen_fd), listen_fd = -1;
            mc_me = mc_parent(pids, workers, mc_env("ZEPTO_MC_STATS", 0));
            if (mc_me < 0) {
                if (rt_data_close) rt_data_close();
                return;
            }
        }
        if (mc_super) { // the child with all the threads; its first one only waits for them
            mc_me = -1;
            mct_start(workers);
            while (__atomic_load_n(&mct_alive, __ATOMIC_SEQ_CST) > 0) {
                usleep(20000);
                for (i64 i = 0; L && i < workers && __atomic_load_n(&mct_alive, __ATOMIC_SEQ_CST) < workers; i++) // one of them got the signal to stop: all get it
                    sc(131, 0, sc(172, 0, 0, 0, 0, 0, 0, 0), mc_get(MC_PID, i), 15, 0, 0, 0);
                if (sc(173, 39, 0, 0, 0, 0, 0, 0) == 1) sys_exit(1);
            }
            sys_exit(0);
        }
        sclose(mc_get(MC_JPIPE_R, 0));
        for (i64 i = 0; i < workers; i++) { // only the journal process may hold the other ends: then their end is seen when it dies
            sclose(mc_get(MC_PIPE_W, i));
            if (i != mc_me) sclose(mc_get(MC_PIPE_R, i));
        }
        if (mc_me != 0) neverys = 0;
        last_synced = mc_get(MC_DURABLE, 0);
        if (mc_env("ZEPTO_MC_FRESH", 0)) { // as the threads do: the heap of the start is left as it is, the collector of this worker never visits it
            rt_gc_fresh(rt_stack_hi, 0, 0);
            EveryState *es = everys_st;
            if (neverys) everys_st = rt_alloc(sizeof *es * neverys, SCAN), memcpy(everys_st, es, sizeof *es * neverys);
        }
    }
    if (!workers) listen_on(port, host);
    serve_loop(workers);
}

static void serve_loop(i64 workers) {
    poll_fd = L ? sc(20, 0, 0x80000, 0, 0, 0, 0, 0) : sc(0, 362, 0, 0, 0, 0, 0, 0);
    if (workers) watch(mc_get(MC_PIPE_R, mc_me), TAG_PIPE);
    if (mc_move) {
        if (!mc_threads) watch(mc_get(MC_BOX_R, mc_me), TAG_BOX);
        u64 h;
        CPU_ADDR(h, give_signal);
        rt_catch_signal(L ? 23 : 16, h); // SIGURG
    }
    sigs();
    if (L) {
        EpollEvent ev = {1, TAG_LISTEN};
        sc(21, 0, poll_fd, 1, listen_fd, (i64)&ev, 0, 0);
    } else {
        i64 e[4];
        kev_u(e, listen_fd, -1, 1, TAG_LISTEN);
        sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
    }
    main_gc_stack.hi = rt_stack_hi;
    main_gc_stack.saved_sp = 0;
    rt_gc_stack_add(&main_gc_stack);
    i64 (*saved_wait_loop)(FdWait *, i64, i64) = rt_wait_loop;
    i64 (*saved_fetch_changed)(void) = rt_fetch_changed;
    rt_wait_loop = web_wait;
    rt_fetch_changed = web_fetch_changed;
    i64 stop_at_ns = 0;
    for (;;) {
        i64 now_ns = rt_now();
        if (shutting) {
            bool busy = ncoros > 0;
            for (i64 i = 0; i < nconns && !busy; i++)
                busy = conns[i]->reading || conns[i]->out.n > 0 || conns[i]->active != 0 || conns[i]->qhead != 0;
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
        i64 wait_ns = 1000000000LL;
        i64 ms_now = now_ms_();
        bool mc_waits = false;
        for (i64 i = 0; i < nconns; i++) {
            Conn *c = conns[i];
            if ((c->qhead && !mc_on) || c->pending_work) { wait_ns = 0; break; }
            mc_waits = mc_waits || c->qhead;
            if (c->linger) {
                i64 rem = (c->linger - ms_now) * 1000000LL;
                if (rem < wait_ns) wait_ns = rem;
            }
        }
        if (shutting) {
            i64 rem = stop_at_ns - now_ns;
            if (rem < wait_ns) wait_ns = rem;
        }
        for (Coro *co = coro_all; co && wait_ns > 0; co = co->next) {
            if (co->wait_sync && mc_on) {
                mc_waits = true;
            } else if (co->wake_now || co->wait_sync) {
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
        if (mc_waits) {
            mc_set(MC_WAITING, mc_me, 1);
            if (mc_get(MC_DURABLE, 0) > last_synced) wait_ns = 0;
        }
        if (wait_ns < 0) wait_ns = 0;
        i64 evs[256 * 4];
        i64 n;
        if (mc_on) mc_idle(true);
        if (L) {
            i64 tms = wait_ns == 0 ? 0 : (wait_ns + 999999) / 1000000;
            if (tms > 1000) tms = 1000;
            n = sc(22, 0, poll_fd, (i64)evs, 256, tms, 0, 8); // epoll_pwait
        } else {
            i64 ts[2] = {wait_ns / 1000000000LL, wait_ns % 1000000000LL};
            n = sc(0, 363, poll_fd, 0, 0, (i64)evs, 256, (i64)ts);
        }
        if (mc_on) mc_idle(false);
        if (mc_move && !shutting) give_some(n, now_ns);
        if (mc_move && !mc_threads && !L)
            for (i64 fd; (fd = mc_ring_get()) >= 0;)
                if (fd >> 32 == mc_gen(mc_me)) sclose(fd & 0xffffffff);
        if (mc_on && n == 0 && !mc_threads) mc_orphan();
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
                }
                if (!shutting) {
                    if (L && mc_threads) { // only one thread gets a signal to the process: the first one tells the others
                        i64 pid = sc(172, 0, 0, 0, 0, 0, 0, 0);
                        sc(131, 0, pid, pid, 15, 0, 0, 0);
                    }
                    shutting = true;
                    stop_at_ns = rt_now() + 1000000000LL;
                    listen_close();
                    // End `-> Events` streams immediately on SIGTERM (runtime/web.go's closeStream)
                    for (Coro *co = coro_all; co; co = co->next)
                        if (co->is_events) co->wake_now = true;
                    for (i64 i = nconns - 1; i >= 0; i--)
                        if (!conns[i]->reading && conns[i]->out.n == 0 && !conns[i]->active && !conns[i]->qhead) conn_close_ptr(conns[i]);
                }
                continue;
            }
            if (tag == TAG_PIPE) {
                u8 b[64];
                if (sys_read(mc_get(MC_PIPE_R, mc_me), b, sizeof b) == 0) sys_exit(1); // the journal process has died
                if (mc_threads && mc_move) take();
                continue;
            }
            if (tag == TAG_BOX) {
                take();
                continue;
            }
            if (tag == TAG_LISTEN) {
                if (!shutting) accept_all();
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
                    if (flush_conn(c) && !c->closed && !c->active && c->out.n == 0 && !c->qhead && c->in.n > c->at && !c->body_wait && !c->drain) work(c);
                }
            }
            if (rd && !c->closed) {
                if (c->active) on_read_active(c, err_hup);
                else on_read(c);
            }
        }
        // Kick any deferred pipelined work (e.g., after data_sync == -1 finished resuming paused coroutines)
        for (i64 i = nconns - 1; i >= 0; i--) {
            if (i >= nconns) continue;
            Conn *c = conns[i];
            if (c->pending_work) {
                c->pending_work = false;
                if (!c->closed && !c->active && !c->closing && !c->stop_read && !c->drain && !c->qhead) work(c);
            }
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
                    Coro *co = coro_spawn(CORO_EVERY);
                    co->every = ej;
                    ej->started_ns = now_ns;
                    ej->active = co;
                    coro_enter(co);
                    if (co->done) coro_reap(co);
                }
            }
        }
        // Sync journal writes and flush ready queued answers (and handle data_sync == -1)
        sync_and_flush();
        // Check idle/read/linger timeouts (disabled while a route coroutine or queued answer is pending)
        i64 now = now_s(), ms = now_ms_();
        for (i64 i = nconns - 1; i >= 0; i--) {
            if (i >= nconns) continue;
            Conn *c = conns[i];
            if (c->active || c->qhead) continue;
            if (c->linger ? ms >= c->linger : now > c->deadline) conn_close_ptr(c);
        }
    }
    sync_and_flush();
    while (nconns > 0) conn_close_ptr(conns[nconns - 1]);
    listen_close();
    if (sig_fd >= 0) sclose(sig_fd), sig_fd = -1;
    if (poll_fd >= 0) sclose(poll_fd), poll_fd = -1;
    while (pool_n > 0) sys_munmap(stack_pool[--pool_n], CORO_STACK_SIZE);
    rt_wait_loop = saved_wait_loop;
    rt_fetch_changed = saved_fetch_changed;
    rt_gc_stack_del(&main_gc_stack);
    if (workers) {
        flushOut();
        if (mc_threads) return;
        sys_exit(0);
    }
    if (rt_data_close) rt_data_close();
#ifdef MC_PROF
    mc_dump();
#endif
}

// --- in-process call() for `zepto test` and programs that call routes directly ---

Str *rt_go_quote(Str *s);

void web_call_reset(void) {
    coro_cur = 0;
    rt_in_route = false;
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
    q->proto = S("HTTP/1.1");
    q->major = 1, q->minor = 1;
    q->host = S("localhost");
    q->is_call = true;
    i64 hcap = 0;
    if (kind && kind->len > 0) call_set_header(q, &hcap, S("Content-Type"), kind);
    if (token_s && token_s->len > 0) call_set_header(q, &hcap, S("Authorization"), rt_cat(S("Bearer "), token_s));
    if (headers) {
        i64 n = *(i64 *)headers;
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
        Coro *saved_coro = coro_cur;
        bool saved_in_route = rt_in_route;
        i64 (*saved_fetch_changed)(void) = rt_fetch_changed;
        coro_cur = &co;
        rt_in_route = true;
        rt_fetch_changed = web_fetch_changed;
        a = attempt(&co, found, q);
        rt_fetch_changed = saved_fetch_changed;
        rt_in_route = saved_in_route;
        coro_cur = saved_coro;
    }
    if (!a || a->status < 200 || a->status > 599) a = json_error(500, S("internal error"));
    if (!a->kind) a->kind = S("");
    if (!a->body) a->body = S("");
    if (a->status == 204 || a->status == 304 || strEq(q->method, S("HEAD"))) a->body = S("");
    void *sent = map_new(sd, SCAN, SCAN);
    if (a->headers) {
        i64 n = *(i64 *)a->headers;
        for (i64 i = 0, j; (j = map_next(a->headers, i, n)) >= 0; i = j + 1)
            map_set(sent, (u64)canonical((Str *)map_key(a->headers, j)), map_val(a->headers, j));
    }
    a->headers = sent;
    Str *shown = a->body->len > 0 ? trunc_body_300(a->body) : S("(no body)");
    rt_last_call = rt_sprintf("%s %s -> %d %s", method, path, a->status, shown);
    return a;
}
