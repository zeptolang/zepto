// The part of web.c for a service with several processes (workers.h): which requests a reader answers itself, and how a connection moves
// from one process to another. Included by web.c before web_serve.

void rt_err_str(Str *s);
extern bool (*rt_err_keeps)(const u8 *p, i64 n); // core.c: true if what goes to the log is kept for now
static i64 turn_events; // how much there was to do in this turn of the loop

static void poll_reads(i64 fd, u64 tag) { // as long as the service runs; fd < 0: nothing
    EpollEvent ev = {1, tag};
    i64 e[4];
    if (fd < 0) return;
    if (L) sc(21, 0, poll_fd, 1, fd, (i64)&ev, 0, 0);
    else kev_u(e, fd, -1, 1, tag), sc(0, 363, poll_fd, (i64)e, 1, 0, 0, 0);
}

// Watches the socket to another process.
static void poll_peer(i64 i, bool add) {
    static bool writes[WORKERS_MOST];
    bool w = peer_waits(i);
    if (peer_fd(i) < 0 || (!add && w == writes[i])) return;
    writes[i] = w;
    u64 tag = TAG_PEER | (u64)i << 8;
    if (L) {
        EpollEvent ev = {w ? 5 : 1, tag};
        sc(21, 0, poll_fd, add ? 1 : 3, peer_fd(i), (i64)&ev, 0, 0);
    } else {
        i64 e[8];
        kev_u(e, peer_fd(i), -1, 1, tag), kev_u(e + 4, peer_fd(i), -2, w ? 1 | 4 : 1 | 8, tag); // EVFILT_READ, EVFILT_WRITE; EV_ADD, EV_ENABLE, EV_DISABLE
        sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
    }
}

static void poll_peers(void) { // what could not be sent whole goes on when there is room, whoever sent it
    for (i64 i = 0; i < (worker_me ? 1 : workers_n); i++)
        if (peer_fd(i) >= 0 && peer_waits(i)) poll_peer(i, false);
}

// The run goes on in main, from its start. Nobody has seen anything of this one: a reader's routes change nothing, and what they write is kept.
static _Noreturn void web_not_here(bool room) {
    said.n = 0;
    coro_cur->left = coro_cur->not_here = true, coro_cur->no_room = room;
    leave_route();
}

static bool always(void) { // in tests: every request that a reader may answer goes to one, also if others could not answer such a one
#ifdef ZEPTO_RUNTIME_TESTS
    static i64 on;
    if (!on) on = env_(S("ZEPTO_TEST_PASS")) ? 1 : -1;
    return on > 0;
#else
    return false;
#endif
}

// A route for which readers had no memory twice a moment ago: only when there is as much as one request may hold. Else it would fail there again, and
// what it takes meanwhile is missing here. Not for good: the next request of this route may need little.
static bool too_large(Route *r) { return r->large && rt_held + rt_limit_one > rt_limit && rt_now() < r->large; }

// Of a request whose head has come: does another process answer it? Then c->pass says which one (from 1 on).
static bool elsewhere(Conn *c, Route *r, bool body) {
    if (!r && !body) return false;
    bool reads = r && (r->d->reads & ROUTE_READS) && !body;
    if (worker_me) {
        // A route that has been left three times in a row goes to main at once, but for one try in 64
        if (reads && !too_large(r) && (r->left < 3 || !(++r->skipped & 63) || always())) return false;
        c->pass = 1, c->must = reads;
        return true;
    }
    if (c->must) { // a reader could not
        if (r && c->no_room) had_no_room(r);
        else if (r) r->here = 64;
        c->must = c->no_room = false;
        return false;
    }
    // Main answers itself what is there when it has nothing else to do: that is cheaper than giving it away. But no change and nobody else would
    // get a turn while it runs a long route.
    bool is_long = reads && workers_long(r - routes);
    if (!reads || shutting || c->qhead || c->out.n || (turn_events < 2 && !is_long && !always())) return false;
    if (r->here && !always()) return r->here--, false;
    if (too_large(r)) return false;
    i64 to = workers_reader(is_long);
    if (to) c->pass = 1 + to;
    return to != 0;
}

// Its answers are written: the connection goes to the other process, with what has been read of the next request.
static void pass_on(Conn *c) {
    Msg m = {.kind = MSG_CONN, .n = c->in.n - c->at, .served = c->served, .t0 = c->t0,
             .flags = (c->last_post ? CONN_POSTED : 0) | (c->must ? CONN_MUST : 0) | (c->no_room ? CONN_ROOM : 0)};
    if (L) sc(21, 0, poll_fd, 2, c->fd, 0, 0, 0); // EPOLL_CTL_DEL
    else {
        i64 e[8];
        kev(e, c->fd, -1, 2), kev(e + 4, c->fd, -2, 2); // EV_DELETE
        sc(0, 363, poll_fd, (i64)e, 2, 0, 0, 0);
    }
    i64 fd = c->fd, to = c->pass - 1;
    workers_did(DID_PASS);
    c->fd = -1; // it belongs to the message
    peer_send(to, &m, fd, c->in.p + c->at);
    poll_peer(to, false);
    conn_close_ptr(c);
}

typedef struct Taken {
    const Msg *m;
    const u8 *p;
} Taken;
static Taken taken_now;

static void conn_filled(void *p) {
    Conn *c = p;
    const Msg *m = taken_now.m;
    c->served = m->served, c->t0 = m->t0;
    c->last_post = m->flags & CONN_POSTED, c->must = m->flags & CONN_MUST, c->no_room = m->flags & CONN_ROOM;
    c->reading = c->body_wait = true; // the head of its request has come, so it is answered also when the service stops
    buf_add(&c->in, taken_now.p, m->n);
}

static void conn_taken(const Msg *m, i64 fd, const u8 *p) {
    i64 before = nconns;
    static bool said;
    if (fd >= 0) conn_new(fd);
    else if (!said) said = true, rt_err_str(S("this process may not have more open files (ulimit -n): connections that come from another one break\n"));
    if (worker_me) workers_came(nconns);
    if (nconns == before) return; // there was no memory for it
    Conn *c = conns[nconns - 1];
    taken_now = (Taken){m, p};
    guarded(c, conn_filled);
    taken_now = (Taken){0}; // or the collector would keep what it points to
    if (!c->closed) go_on(c);
}

static void stop_serving(void);
static void on_peer(i64 i, bool writes);

static void reader_new(i64 i, i64 fd) {
    on_peer(i, false); // what the one before has still sent
    if (fd < 0) return; // nobody else has this socket: the reader finds it closed and ends, and another one is started
    peer_new(i, fd);
    if (shutting) peer_send(i, &(Msg){.kind = MSG_STOP}, -1, 0);
    poll_peer(i, true);
}

static void on_peer(i64 i, bool writes) {
    if (peer_fd(i) < 0) return;
    if (writes) peer_flush(i);
    bool there = peer_read(i);
    Msg m;
    i64 fd;
    for (const u8 *p; peer_next(i, &m, &fd, &p);) {
        if (m.kind == MSG_CONN) conn_taken(&m, fd, p);
        else if (m.kind == MSG_STOP) stop_serving();
        else if (m.kind == MSG_READER) reader_new(m.who, fd);
    }
    if (there) return poll_peer(i, false);
    if (worker_me) sys_exit(0); // main has ended. The template says nothing about a reader that ends like this
    peer_gone(i); // a reader: the template starts another one, and takes back what this one held
    if (i == 0 && !shutting) rt_err_str(S("the process that starts readers has ended: none of them is replaced from here on\n"));
    for (i64 k = 1; peer_fd(0) < 0 && k < workers_n; k++) reader_alone(k);
}

// In each process that serves beside main, first of all.
static void beside_main(void) {
    if (rt_data_not_mine) rt_data_not_mine();
    if (L) sclose(poll_fd), sclose(sig_fd); // macOS gives a child no kqueue
    poll_fd = sig_fd = -1;
    rt_data_sync = 0, rt_data_lost = 0, rt_data_in_doubt = 0, rt_data_losses = 0, rt_data_fd = 0;
    rt_data_rest = 0, rt_data_news = 0, rt_data_settle = 0, rt_data_close = 0;
    neverys = 0;
    rt_err_keeps = say_later;
}
