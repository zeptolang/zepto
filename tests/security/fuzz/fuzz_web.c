// Fuzzer of the HTTP server: web.c, form.c, json.c, html.c and what they use, on a simulated network (host.c).
// An input is a byte of options and then what one client sends. It is served twice: with all bytes there at once,
// and cut into pieces. The answers must be the same (but for the time in Date), nothing may be used after its
// request is over (ASan), the loop must not spin, and the server must stay small.
//   options: bits 0-2 how it is cut (0: every byte alone, else a pseudorandom size up to 2^(bits*2)),
//   bit 3 the client ends its side, bit 4 the client takes its answers slowly
#include "web.c"

#include "host.h"
#include <stdio.h>
#include <stdlib.h>

enum { MAX_BODY = 600 }; // max_body of the service, small so that inputs pass it

Str *cookie_(void *headers, Str *name);
void set_cookie_(void *headers, Str *name, Str *value, i64 *maxAge);
Str *address(i64 list, Str *s);
Str *escapeHTML(Str *s);
u64 json_conv(void *n, Desc *d);
Str *json_write(Desc *d, u64 v, i64 indent);
Str *quote_url_(Str *s);

static Str *named(const char *s) { return str_c(s); }

static u64 no_text(void) { return (u64)S(""); }
static u64 zero(void) { return 0; }
static u64 no_list(void) { return (u64)list_new(0, 8, ATOMIC); }
static u64 no_items(void) { return (u64)list_new(0, 8, SCAN); }
static u64 no_map(void) {
    static const Desc sd = {K_STR, 0};
    return (u64)map_new((Desc *)&sd, SCAN, SCAN);
}
static Str *short_text(u64 v) { return ((Str *)v)->len > 40 ? S("is too long") : 0; }

// struct Item { a: str = "", n: int = 0, f: float?, l: [int], m: {str: str}, b: bool, kids: [Item] }
static Desc *item_desc(void) {
    static const i64 kinds[] = {K_STR, K_INT, K_OPT, K_LIST, K_MAP, K_BOOL, K_LIST};
    static const char *names[] = {"a", "n", "f", "l", "m", "b", "kids"};
    enum { N = 7 };
    static Desc str_ = {K_STR, 0}, int_ = {K_INT, 0}, float_ = {K_FLOAT, 0};
    u64 *d = rt_alloc((3 + 4 * N) * 8, SCAN);
    d[0] = K_STRUCT, d[1] = N, d[2] = (u64)named("Item");
    for (int i = 0; i < N; i++) {
        u64 *t = rt_alloc(4 * 8, SCAN);
        t[0] = (u64)kinds[i];
        if (kinds[i] == K_OPT) t[1] = 1, t[2] = (u64)&float_;
        if (kinds[i] == K_LIST) t[1] = 1, t[2] = i == 6 ? (u64)d : (u64)&int_;
        if (kinds[i] == K_MAP) t[1] = 2, t[2] = (u64)&str_, t[3] = (u64)&str_;
        d[3 + 2 * i] = (u64)named(names[i]), d[4 + 2 * i] = (u64)t;
    }
    u64 *defaults = d + 3 + 2 * N, *checks = defaults + N;
    defaults[0] = (u64)no_text, defaults[1] = defaults[2] = defaults[5] = (u64)zero, defaults[3] = (u64)no_list, defaults[4] = (u64)no_map, defaults[6] = (u64)no_items;
    checks[0] = (u64)short_text;
    return (Desc *)d;
}

static void show(Buf *b, const char *what, Str *s) {
    buf_c(b, what);
    if (s) buf_str(b, quote_json(s));
    buf_c(b, "\n");
}

// Everything a route can ask of a request, in the order in which generated code asks.
static Answer *ask_all(Req *q) {
    static const Desc sd = {K_STR, 0};
    Buf b = {0};
    void *vars = web_request(q, (Desc *)&sd);
    u64 *r = vars;
    show(&b, "method ", (Str *)r[0]), show(&b, "path ", (Str *)r[1]), show(&b, "url ", (Str *)r[2]);
    void *h = (void *)r[3];
    i64 n = *(i64 *)h;
    for (i64 i = map_next(h, 0, n); i >= 0; i = map_next(h, i + 1, n)) show(&b, "header ", (Str *)map_key(h, i)), show(&b, " = ", (Str *)map_val(h, i));
    void *headers = map_new((Desc *)&sd, SCAN, SCAN);
    Str *c = cookie_(h, S("s"));
    show(&b, "cookie ", c);
    show(&b, "id ", web_path_str(q, S("id")));
    Str *x = web_param(q, S("q"));
    show(&b, "q ", x);
    if (x) {
        show(&b, "link ", address(0, x)), show(&b, "text ", escapeHTML(x)), show(&b, "quoted ", quote_url_(x));
        map_set(headers, (u64)S("X-Back"), (u64)x);
    }
    if ((x = web_param(q, S("n")))) show(&b, "n ", showInt(web_query_int(S("n"), x)));
    if ((x = web_param(q, S("f")))) show(&b, "f ", showFloat(bits_float(web_query_float(S("f"), x))));
    if ((x = web_param(q, S("c")))) set_cookie_(headers, S("s"), x, 0);
    return web_answer(200, S("text/plain; charset=utf-8"), buf_done(&b), headers);
}
static Answer *whole(Req *q) {
    web_inside(q, 1);
    return web_answer(200, S("text/plain"), web_body(q), 0);
}
static Answer *body(Req *q) {
    Desc *d = item_desc();
    u64 v = json_conv(web_object(q), d);
    web_inside(q, 1);
    return web_answer(200, S("application/json"), json_write(d, v, 0), 0);
}
static Answer *upload(Req *q) {
    u64 *u = (u64 *)web_upload(q, S("f"), 0);
    Buf b = {0};
    show(&b, "name ", (Str *)u[0]), show(&b, "type ", (Str *)u[1]), show(&b, "data ", (Str *)u[2]);
    web_inside(q, 1);
    return web_answer(200, S("text/plain"), buf_done(&b), 0);
}
static Answer *failing(Req *q) {
    web_inside(q, 1);
    failc("a route that fails");
}

// Routes that wait: the end of the body, the next requests and the client's end come meanwhile.
static Answer *waiting(Req *q) {
    web_inside(q, 1);
    rt_wait(0, 0, 5);
    Str *n = web_param(q, S("n"));
    static u8 text[3000];
    memset(text, 'z', sizeof text);
    return web_answer(200, S("text/plain"), str_new(text, n && n->len < 5 ? 10 : 3000), 0);
}
static Answer *events(Req *q) {
    web_inside(q, 1);
    if (!web_events_begin(q))
        for (int i = 0; i < 3; i++) send_(S("some text"), S("")), sleep_(0.002);
    return web_answer(200, S("text/event-stream"), S(""), 0);
}

static Routes *the_routes(bool ends) {
    static const struct { const char *method, *path; Bind bind; i64 kind; } list[] = {
        {"GET", "/", ask_all}, {"GET", "/a/{id}", ask_all}, {"POST", "/w", whole}, {"PUT", "/w", whole},
        {"POST", "/j", body}, {"POST", "/u", upload}, {"GET", "/x", failing},
        {"GET", "/z", waiting}, {"POST", "/z", waiting}, {"GET", "/e", events, ROUTE_EVENTS},
    };
    enum { ALL = sizeof list / sizeof *list };
    int N = ALL - ends; // a client that ends its side ends an event stream, sooner or later: not the same twice
    Routes *rs = rt_alloc(8 + N * sizeof(RouteDef), SCAN);
    rs->n = N;
    for (int i = 0; i < N; i++) rs->r[i] = (RouteDef){named(list[i].method), named(list[i].path), list[i].bind, ROUTE_READS | list[i].kind};
    return rs;
}

// --- the client, as the loop of the server sees it through epoll ---

static int cut;
static u32 pieces;
static i64 quiet, turns, after;
static bool told;

static i64 next_piece(void) {
    if (cut < 0) return client.n;
    if (cut == 0) return 1;
    pieces = pieces * 1664525 + 1013904223;
    return 1 + (pieces >> 8) % (1u << 2 * cut);
}

// The counters of what clients have sent (count_in) are the sums over the connections.
static void check_counters(void) {
    i64 sum = 0, few = 0, waits = 0, whole = 0;
    for (i64 i = 0; i < nconns; i++)
        if (conns[i]->kept_in) *(conns[i]->kept_in == &behind ? &waits : conns[i]->kept_in == &little ? &few : &sum) += conns[i]->kept, whole += conns[i]->whole;
    if (sum != unfinished || few != little || waits != behind || whole != bodies) host_bug("a counter of what clients have sent is wrong");
}

static i64 poll_client(void *events, i64 max, i64 ms) {
    (void)max;
    EpollEvent *e = events;
    check_counters();
    if (++turns > 4 * client.n + 4000) host_bug("the loop of the server spins");
    if (turns == 1) return e->events = 1, e->data = TAG_LISTEN, 1;
    if (client.closed) { // SIGTERM, once: serve ends
        if (!told) return told = true, e->events = 1, e->data = TAG_SIG, 1;
        if (++after > 50) host_bug("the server does not stop");
        return sim_ns += (ms < 1 ? 1 : ms) * 1000000, 0;
    }
    if (client.arrived < client.n) {
        client.arrived += next_piece();
        if (client.arrived > client.n) client.arrived = client.n;
        sim_ns += 1000;
    }
    if (client.accepts) client.room = client.accepts;
    u32 ready = 0;
    if (client.arrived > client.taken) ready |= 1;
    if (client.taken == client.n && client.ends) ready |= 1 | 0x2000;
    if (!client.accepts || client.room) ready |= 4;
    ready &= sim_interest;
    if (ready) return quiet = 0, e->events = ready, e->data = sim_tag, 1;
    if (client.arrived < client.n) return 0;
    if (++quiet > 1000) host_bug("a quiet connection is never closed");
    sim_ns += (ms < 1 ? 1 : ms) * 1000000;
    return 0;
}

static void serve(void *arg) {
    (void)arg;
    sim_poll = poll_client;
    web_serve(8080, S("data"), MAX_BODY, S("127.0.0.1"), the_routes(client.ends), 0);
}

static void run(const u8 *p, i64 n, int how, bool ends, bool slow, u8 **out, i64 *nout) {
    client = (Client){.data = p, .n = n, .ends = ends, .accepts = slow ? 700 : 0};
    cut = how, pieces = 12345, quiet = turns = after = 0, told = false, sim_interest = 0, sim_ns = 1000000000;
    pool_n = 0;
    Str *msg = host_run(serve, 0);
    if (msg) fprintf(stderr, "serve failed: %.*s\n", (int)msg->len, msg->p), host_bug("serve failed");
    if (host_peak > (u64)200 << 20) host_bug("more than 200 MB for one client");
    if (unfinished || little || behind) host_bug("something is counted when all clients are gone");
    for (i64 i = 0; i + 34 < client.nout; i++) // the time may differ
        if (memcmp(client.out + i, "\r\nDate: ", 8) == 0) memset(client.out + i + 8, 'D', 25);
    *out = client.out, *nout = client.nout;
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    if (size < 1 || size > 1 << 17) return 0;
    u8 o = data[0], *a, *b;
    u8 *copy = malloc(size); // red zones on both sides
    memcpy(copy, data + 1, size - 1);
    i64 na, nb;
    run(copy, (i64)size - 1, -1, o & 8, false, &a, &na);
    run(copy, (i64)size - 1, o & 7, o & 8, o & 16, &b, &nb);
#ifdef CROWD // with so little room, the way the bytes come decides who gets a 503
    na = nb = 0;
#endif
    if (na != nb || memcmp(a, b, na)) {
        fprintf(stderr, "--- at once\n%.*s\n--- in pieces\n%.*s\n---\n", (int)na, a, (int)nb, b);
        host_bug("the answers depend on how the request arrives");
    }
    if (getenv("SHOW")) fwrite(a, 1, na, stdout); // to look at one input
    free(a), free(b), free(copy);
    return 0;
}
