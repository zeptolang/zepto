// The server's side of recordings (record.h); a part of web.c, which includes it before web_serve.

static i64 play_flags, play_no; // of the request that play_request gives to serve_one

// Called by serve_one when a request has been read. Recording: writes it into the log. Played back: puts what the
// recorded connection knew in the place of what this one does not (the body went on, or broke off).
static i64 web_rec(Conn *c, Req *q, Route *r, const u8 *p, i64 end, i64 n, i64 clen, bool isch, Body *body, bool *close) {
    if (rec_on == REC_PLAY) {
        body->err = (play_flags & REC_ERR) != 0;
        *close = (play_flags & REC_CLOSE) != 0;
        c->drain = 0, c->hold = c->chd = false;
        Str *route = r ? rt_cat(rt_cat(r->d->method, S(" ")), r->d->path) : 0;
        play_req_info(play_no, q->method, q->path, route);
        return play_no;
    }
    bool big = r && body->b.n > max_body;
    i64 flags = (*close ? REC_CLOSE : 0) | (body->err ? REC_ERR : 0) | (isch ? REC_CHUNKED : 0) | (big ? REC_BIG : 0);
    const u8 *b = body->b.p;
    i64 k = big || body->err ? 0 : body->b.n;
    if (!r && !isch) b = p + end, k = n - end < clen ? n - end : clen, k = k > 1 << 16 ? 0 : k; // read by no route
    return rec_req(c->gen, p, end, b, k, flags);
}

static void play_wait(void) {
    Coro *co = coro_cur;
    if (!co) rec_finish(), sys_exit(0);
    coro_yield(co);
}

static void play_run(Coro *co) {
    coro_enter(co);
    if (!co->done) return;
    Conn *c = co->kind == CORO_ROUTE ? co->conn : 0;
    coro_reap(co);
    if (c && !c->qhead) conn_close_ptr(c);
}

// A recorded request becomes a connection of its own, without a socket, that holds just this request.
static void play_request(PlayStep *s) {
    bool was = rt_arena_on;
    rt_arena_on = false;
    Str *want = str_new(s->head, s->nhead);
    Buf in = {0};
    buf_str(&in, want);
    i64 fill = max_body + 1; // a body that was over the limit was not recorded: only its size matters
    if (s->flags & REC_CHUNKED) {
        i64 k = s->flags & REC_BIG ? fill : s->nbody;
        if (k) buf_str(&in, rt_sprintf("%s\r\n", hex(k)->p[1] == 'x' ? str_new(hex(k)->p + 2, hex(k)->len - 2) : hex(k)));
        if (s->flags & REC_BIG)
            for (i64 i = 0; i < k; i++) buf_add(&in, (const u8 *)"x", 1);
        else buf_add(&in, s->body, k);
        buf_c(&in, k ? "\r\n0\r\n\r\n" : "0\r\n\r\n");
    } else {
        buf_add(&in, s->body, s->nbody);
        // Content-Length may promise more; serve_one waits for it, so something has to stand there
        i64 clen = 0, i = 0;
        for (; i + 15 < s->nhead; i++)
            if (s->head[i] == '\n' && eqfold(str_new(s->head + i + 1, 15), "Content-Length:")) {
                for (i += 16; i < s->nhead && (s->head[i] == ' ' || s->head[i] == '\t'); i++) {}
                for (; i < s->nhead && s->head[i] >= '0' && s->head[i] <= '9' && clen < (i64)1 << 40; i++) clen = clen * 10 + s->head[i] - '0';
                break;
            }
        i64 most = fill > (256 << 10) + 1 ? fill : (256 << 10) + 1;
        if (clen > most) clen = most;
        for (i64 k = s->nbody; k < clen; k++) buf_add(&in, (const u8 *)"x", 1);
    }
    i64 before = nconns;
    conn_new(-1);
    if (nconns == before) fail(S("out of memory"));
    Conn *c = conns[nconns - 1];
    c->in = in, c->served = 1, c->body_wait = true;
    play_flags = s->flags, play_no = s->run;
    rt_arena_on = was;
    serve_one(c);
    if (c->closed) return;
    if (c->active) return;
    if (!c->qhead) conn_close_ptr(c);
}

static void play_sync(void) {
    sync_and_flush();
    for (i64 i = nconns - 1; i >= 0; i--)
        if (i < nconns && !conns[i]->qhead && !conns[i]->active) conn_close_ptr(conns[i]);
}

static bool play_stuck(void) { // does something wait for a sync that the recording does not know?
    for (i64 i = 0; i < nconns; i++)
        for (RespQ *q = conns[i]->qhead; q; q = q->next)
            if (!q->is_raw && play_unsynced(q->rec, true)) return true;
    for (Coro *co = coro_all; co; co = co->next)
        if (co->wait_sync && play_unsynced(co->rec, false)) return true;
    return false;
}

// The loop of web_serve, with the recording in the place of the kernel.
static void web_play(void) {
    main_gc_stack.hi = rt_stack_hi;
    main_gc_stack.saved_sp = 0;
    rt_gc_stack_add(&main_gc_stack);
    rt_wait_loop = web_wait;
    rt_fetch_changed = web_fetch_changed;
    play_yield = play_wait;
    for (;;) {
        PlayStep s;
        for (i64 i = 0; i < 100 && play_stuck(); i++) play_sync(); // (what goes on then may store more)
        play_next(&s);
        if (s.kind == PLAY_END) rec_finish(), sys_exit(0); // killed, or still running: nothing of the program goes on
        if (s.kind == PLAY_LOOP_END) break;
        if (s.kind == PLAY_STOP) shutting = true;
        if (s.kind == PLAY_REQ) play_request(&s);
        if (s.kind == PLAY_SYNC) play_sync();
        if (s.kind == PLAY_EVERY) {
            if (s.index < 0 || s.index >= neverys) continue; // another program, with fewer of them
            Coro *co = coro_spawn(CORO_EVERY);
            co->rec = co->rec_now = s.run;
            co->every = &everys_st[s.index];
            co->every->active = co;
            play_run(co);
        }
        if (s.kind == PLAY_RESUME && play_ready(s.run)) {
            for (Coro *co = coro_all; co; co = co->next)
                if (co->rec == s.run) {
                    play_run(co);
                    break;
                }
        }
    }
    rt_wait_loop = 0;
    rt_fetch_changed = 0;
    play_yield = 0;
    rt_gc_stack_del(&main_gc_stack);
    rec_loop_end();
    if (rt_data_close) rt_data_close();
}
