// Native test runner (`zepto test --native`): assert formatting with nearDifference, stdout and
// route-error capture, global/table/fetch isolation, per-test timeouts, same-failure collapsing,
// and exactly the output of version 0.2.7 and before.
#include "start.h"
#include "desc.h"
#include "record.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;

__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
void rt_write_all(i64 fd, const u8 *p, i64 n);
void rt_gc(void);
Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);
Str *env_(Str *name);

extern i64 rt_argc;
extern char **rt_argv, **rt_envp;
extern TryFrame *rt_try_top, *rt_route_frame;
extern Str *rt_route_trace;
extern u64 *rt_trace_stop;
extern i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;
extern void (*rt_tx_undo)(void);

// --- exported hooks (zero-initialized: no relocations) ---

bool rt_in_test;
void (*rt_tables_reset)(void);
void (*rt_fetch_reset)(void);
void (*rt_err_log_hook)(const u8 *p, i64 n);
Str *rt_last_call;

// --- Go strconv.Quote ---

Str *rt_go_quote(Str *s) {
    static const char hx[] = "0123456789abcdef";
    Buf b = {0};
    buf_c(&b, "\"");
    const u8 *p = s->p;
    for (i64 i = 0; i < s->len;) {
        u8 c = p[i];
        if (c == '\\') {
            buf_c(&b, "\\\\");
            i++;
        } else if (c == '"') {
            buf_c(&b, "\\\"");
            i++;
        } else if (c == '\a') {
            buf_c(&b, "\\a");
            i++;
        } else if (c == '\b') {
            buf_c(&b, "\\b");
            i++;
        } else if (c == '\f') {
            buf_c(&b, "\\f");
            i++;
        } else if (c == '\n') {
            buf_c(&b, "\\n");
            i++;
        } else if (c == '\r') {
            buf_c(&b, "\\r");
            i++;
        } else if (c == '\t') {
            buf_c(&b, "\\t");
            i++;
        } else if (c == '\v') {
            buf_c(&b, "\\v");
            i++;
        } else if (c >= 0x20 && c < 0x7f) {
            buf_add(&b, &c, 1);
            i++;
        } else if (c >= 0x80) {
            i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
            bool ok = need > 0 && i + need <= s->len;
            if (ok) {
                u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80;
                u8 hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
                ok = p[i + 1] >= lo && p[i + 1] <= hi;
                for (i64 k = 2; k < need && ok; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
            }
            if (ok) {
                buf_add(&b, p + i, need);
                i += need;
            } else {
                u8 e[4] = {'\\', 'x', (u8)hx[c >> 4], (u8)hx[c & 15]};
                buf_add(&b, e, 4);
                i++;
            }
        } else {
            u8 e[4] = {'\\', 'x', (u8)hx[c >> 4], (u8)hx[c & 15]};
            buf_add(&b, e, 4);
            i++;
        }
    }
    buf_c(&b, "\"");
    return buf_done(&b);
}

// --- assertFail with nearDifference ---

static i64 decode_runes(Str *s, u32 **out) {
    u32 *r = rt_alloc((u64)(s->len + 1) * sizeof(u32), ATOMIC);
    i64 n = 0;
    const u8 *p = s->p;
    for (i64 i = 0; i < s->len;) {
        u8 c = p[i];
        if (c < 0x80) {
            r[n++] = c;
            i++;
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        bool ok = need > 0 && i + need <= s->len;
        if (ok) {
            u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80;
            u8 hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
            ok = p[i + 1] >= lo && p[i + 1] <= hi;
            for (i64 k = 2; k < need && ok; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
        }
        if (!ok) {
            r[n++] = 0xFFFD;
            i++;
            continue;
        }
        u32 cp = 0;
        if (need == 2) cp = ((u32)(c & 0x1F) << 6) | (u32)(p[i + 1] & 0x3F);
        else if (need == 3) cp = ((u32)(c & 0x0F) << 12) | ((u32)(p[i + 1] & 0x3F) << 6) | (u32)(p[i + 2] & 0x3F);
        else cp = ((u32)(c & 0x07) << 18) | ((u32)(p[i + 1] & 0x3F) << 12) | ((u32)(p[i + 2] & 0x3F) << 6) | (u32)(p[i + 3] & 0x3F);
        r[n++] = cp;
        i += need;
    }
    *out = r;
    return n;
}

static void encode_rune(Buf *b, u32 cp) {
    u8 e[4];
    if (cp < 0x80) {
        e[0] = (u8)cp;
        buf_add(b, e, 1);
    } else if (cp < 0x800) {
        e[0] = (u8)(0xC0 | (cp >> 6));
        e[1] = (u8)(0x80 | (cp & 0x3F));
        buf_add(b, e, 2);
    } else if (cp < 0x10000) {
        e[0] = (u8)(0xE0 | (cp >> 12));
        e[1] = (u8)(0x80 | ((cp >> 6) & 0x3F));
        e[2] = (u8)(0x80 | (cp & 0x3F));
        buf_add(b, e, 3);
    } else {
        e[0] = (u8)(0xF0 | (cp >> 18));
        e[1] = (u8)(0x80 | ((cp >> 12) & 0x3F));
        e[2] = (u8)(0x80 | ((cp >> 6) & 0x3F));
        e[3] = (u8)(0x80 | (cp & 0x3F));
        buf_add(b, e, 4);
    }
}

static Str *cut_runes(const u32 *x, i64 n, i64 from, i64 most) {
    Buf b = {0};
    i64 end = from + most < n ? from + most : n;
    if (from > 0) buf_c(&b, "...");
    for (i64 i = from; i < end; i++) encode_rune(&b, x[i]);
    if (end < n) buf_c(&b, "...");
    return buf_done(&b);
}

static void near_difference(Str *left, Str *right, Str **out_l, Str **out_r, Str **out_where) {
    enum { MOST = 200 };
    u32 *a, *b;
    i64 na = decode_runes(left, &a), nb = decode_runes(right, &b);
    if ((na <= MOST && nb <= MOST) || strEq(left, right)) {
        *out_l = left, *out_r = right, *out_where = S("");
        return;
    }
    i64 d = 0;
    while (d < na && d < nb && a[d] == b[d]) d++;
    i64 from = d > MOST / 4 ? d - MOST / 4 : 0;
    *out_l = cut_runes(a, na, from, MOST);
    *out_r = cut_runes(b, nb, from, MOST);
    *out_where = rt_sprintf("\n    first difference at character %d", d + 1);
}

_Noreturn void rt_assert_fail(Str *text, Str *msg, i64 sides, Str *left, Str *right, i64 structs) {
    Buf b = {0};
    buf_str(&b, text);
    if (msg->len > 0) {
        buf_c(&b, "\n    message: ");
        buf_str(&b, msg);
    }
    if (sides) {
        Str *l, *r, *where;
        near_difference(left, right, &l, &r, &where);
        buf_c(&b, "\n    left:  ");
        buf_str(&b, l);
        buf_c(&b, "\n    right: ");
        buf_str(&b, r);
        buf_str(&b, where);
    }
    if (structs && strEq(left, right))
        buf_c(&b, "\n    help: `==` on structs asks whether both are the same object; compare `to_json(a) == to_json(b)`");
    rt_fail_assert = 1;
    fail(buf_done(&b));
}

// --- mmap capture buffers (independent of GC so async SIGALRM can read them safely) ---

typedef struct CapBuf {
    u8 *p;
    i64 len, cap;
} CapBuf;

static CapBuf test_out_cap, test_err_cap;

static void cap_append(CapBuf *c, const u8 *p, i64 n) {
    if (n <= 0) return;
    if (c->len + n > c->cap) {
        i64 nc = c->cap ? c->cap * 2 : (64 << 10);
        while (nc < c->len + n) nc *= 2;
        u8 *np = sys_mmap((u64)nc);
        if (!np) return;
        if (c->len > 0) memcpy(np, c->p, (size_t)c->len);
        u8 *old = c->p;
        i64 old_cap = c->cap;
        c->p = np, c->cap = nc;
        if (old) sys_munmap(old, (u64)old_cap);
    }
    memcpy(c->p + c->len, p, (size_t)n);
    c->len += n;
}

static void capture_out(const u8 *p, i64 n) { cap_append(&test_out_cap, p, n); }
static void capture_err(const u8 *p, i64 n) { cap_append(&test_err_cap, p, n); }

// --- syscalls for timeouts and resume ---

static void set_alarm(i64 secs) {
    i64 tv[4] = {0, 0, secs, 0};
    sys_call(103, 83, 0, (i64)tv, 0, 0, 0, 0); // setitimer(ITIMER_REAL)
}

static i64 my_pid(void) { return sys_call(172, 20, 0, 0, 0, 0, 0, 0); }

static void write_c(const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    rt_write_all(1, (const u8 *)s, n);
}

static void write_i64(i64 v) {
    u8 b[24];
    i64 n = 0;
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    do b[23 - n++] = (u8)('0' + u % 10), u /= 10;
    while (u);
    if (v < 0) b[23 - n++] = '-';
    rt_write_all(1, b + 24 - n, n);
}

static void write_printed_raw(const u8 *p, i64 n) {
    if (n > 0 && p[n - 1] == '\n') n--;
    if (n <= 0) return;
    write_c("    > ");
    i64 a = 0;
    for (i64 i = 0; i < n; i++) {
        if (p[i] == '\n') {
            if (i > a) rt_write_all(1, p + a, i - a);
            write_c("\n    > ");
            a = i + 1;
        }
    }
    if (n > a) rt_write_all(1, p + a, n - a);
    write_c("\n");
}

static Str *format_printed(const u8 *p, i64 n) {
    if (n > 0 && p[n - 1] == '\n') n--;
    if (n <= 0) return S("");
    Buf b = {0};
    buf_c(&b, "    > ");
    i64 a = 0;
    for (i64 i = 0; i < n; i++) {
        if (p[i] == '\n') {
            if (i > a) buf_add(&b, p + a, i - a);
            buf_c(&b, "\n    > ");
            a = i + 1;
        }
    }
    if (n > a) buf_add(&b, p + a, n - a);
    buf_c(&b, "\n");
    return buf_done(&b);
}

static Str *plural_str(i64 n, const char *word) {
    if (n == 1) return rt_sprintf("1 %c", word);
    return rt_sprintf("%d %cs", n, word);
}

// --- test descriptors and runner ---

typedef struct TestDef {
    Str *name;
    Str *at;
    void (*run)(void);
} TestDef;

typedef struct Tests {
    i64 n;
    i64 hooks;
    void (*init)(void);
    TestDef t[];
} Tests;

typedef struct Result {
    Str *line;
    Str *same_msg; // pre-formatted "    same failure as \"...\"\n"
    Str *same;
    Str *why;
    Str *printed;
} Result;

static Result *row_buf;
static i64 row_n, row_cap;

static void row_flush(void) {
    for (i64 i = 0; i < row_n; i++) {
        rt_write_all(1, row_buf[i].line->p, row_buf[i].line->len);
        if (row_n >= 5 && i > 0) rt_write_all(1, row_buf[0].same_msg->p, row_buf[0].same_msg->len);
        else rt_write_all(1, row_buf[i].why->p, row_buf[i].why->len);
        rt_write_all(1, row_buf[i].printed->p, row_buf[i].printed->len);
    }
    row_n = 0;
}

static void row_push(Result r) {
    if (row_n == row_cap) {
        i64 nc = row_cap ? row_cap * 2 : 16;
        Result *nb = rt_alloc((u64)nc * sizeof(Result), SCAN);
        if (row_n > 0) memcpy(nb, row_buf, (size_t)row_n * sizeof(Result));
        row_buf = nb, row_cap = nc;
    }
    row_buf[row_n++] = r;
}

static bool parse_pos_int(Str *s, i64 *out) {
    if (!s || s->len == 0) return false;
    u64 v = 0;
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c < '0' || c > '9' || v > ((u64)1 << 60)) return false;
        v = v * 10 + (u64)(c - '0');
    }
    if (v == 0) return false;
    *out = (i64)v;
    return true;
}

static bool parse_resume(Str *s, i64 *from, i64 *failed, i64 *pid) {
    if (!s || s->len == 0) return false;
    i64 vals[3] = {0, 0, 0};
    i64 i = 0;
    for (int k = 0; k < 3; k++) {
        while (i < s->len && (s->p[i] == ' ' || s->p[i] == '\t')) i++;
        if (i >= s->len || s->p[i] < '0' || s->p[i] > '9') return false;
        u64 v = 0;
        while (i < s->len && s->p[i] >= '0' && s->p[i] <= '9') {
            if (v > ((u64)1 << 60)) return false;
            v = v * 10 + (u64)(s->p[i++] - '0');
        }
        vals[k] = (i64)v;
    }
    *from = vals[0], *failed = vals[1], *pid = vals[2];
    return true;
}

void rt_gc_leave(void); // gc.c
static char *resume_envp[4096];
static char resume_var[128];

static char *put_dec(char *p, i64 v) {
    char tmp[24];
    i64 n = 0;
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    do tmp[n++] = (char)('0' + u % 10), u /= 10;
    while (u);
    if (v < 0) *p++ = '-';
    while (n > 0) *p++ = tmp[--n];
    return p;
}

static _Noreturn void resume_exec(i64 next_i, i64 failed, i64 pid) {
    const char *pfx = "ZEPTO_TEST_RESUME=";
    char *p = resume_var;
    while (*pfx) *p++ = *pfx++;
    p = put_dec(p, next_i);
    *p++ = ' ';
    p = put_dec(p, failed);
    *p++ = ' ';
    p = put_dec(p, pid);
    *p = 0;
    i64 n = 0;
    for (char **e = rt_envp; e && *e && n < 4094; e++) {
        const char *s = *e, *q = "ZEPTO_TEST_RESUME=";
        while (*q && *s == *q) s++, q++;
        if (!*q) continue;
        resume_envp[n++] = *e;
    }
    resume_envp[n++] = resume_var;
    resume_envp[n] = 0;
    // A program that zc started in memory (start.c) has no file and begins again in its place.
    const Again *g = (const Again *)rt_argv[0];
    if (rt_os != 0 && g && !memcmp(g->mark, AGAIN_MARK, 4) && !memcmp(g->mark, AGAIN_MARK, sizeof g->mark)) {
        rt_gc_leave();
        g->begin(resume_envp, resume_var);
    }
    sys_call(221, 59, (i64)rt_argv[0], (i64)rt_argv, (i64)resume_envp, 0, 0, 0); // execve
    sys_exit(1);
}

static Str *same_key(Str *why) {
    if (why->len == 0) return S("");
    Buf b = {0};
    i64 a = 0;
    for (i64 i = 0; i < why->len; i++) {
        if (why->p[i] == '\n' || i + 1 == why->len) {
            i64 end = i + 1;
            i64 len = end - a;
            if (!(len >= 11 && memcmp(why->p + a, "        at ", 11) == 0)) buf_add(&b, why->p + a, len);
            a = end;
        }
    }
    return buf_done(&b);
}

static Str *run_one(void (*init_fn)(void), void (*test_fn)(void), i64 limit, bool *stuck_out) {
    *stuck_out = false;
    test_out_cap.len = 0;
    test_err_cap.len = 0;
    rt_last_call = 0;
    web_call_reset();
    rt_arena_on = false;
    if (rt_arena_cur >= 0) {
        rt_arena_end(rt_arena_cur);
        rt_arena_cur = -1;
    }
    rt_out_hook = capture_out;
    rt_err_log_hook = capture_err;
    i64 overflows = rt_stack_overflows;

    TryFrame f;
    rt_route_frame = &f;
    rt_test_frame = &f;
    rt_test_timed_out = 0;
    rt_trace_stop = __builtin_frame_address(0);
    rt_route_trace = 0;
    rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
    rt_fail_assert = rt_caught_assert = 0;
    set_alarm(limit);
    Str *msg = rt_try_enter(&f);
    if (!msg) {
        if (rt_tables_reset) rt_tables_reset();
        if (rt_tx_undo) rt_tx_undo();
        if (rt_fetch_reset) rt_fetch_reset();
        rt_globals_zero();
        if (init_fn) init_fn();
        test_err_cap.len = 0;
        rt_last_call = 0;
        test_fn();
        set_alarm(0);
        rt_test_frame = 0;
        rt_route_frame = 0;
        rt_try_leave(&f);
        rt_out_hook = 0;
        rt_err_log_hook = 0;
        web_call_reset();
        rt_arena_on = false;
        if (rt_arena_cur >= 0) {
            rt_arena_end(rt_arena_cur);
            rt_arena_cur = -1;
        }
        if (rt_stack_overflows != overflows) rt_gc();
        return S("");
    }
    set_alarm(0);
    rt_test_frame = 0;
    rt_route_frame = 0;
    rt_out_hook = 0;
    rt_err_log_hook = 0;
    web_call_reset();
    rt_arena_on = false;
    if (rt_arena_cur >= 0) {
        rt_arena_end(rt_arena_cur);
        rt_arena_cur = -1;
    }
    if (rt_test_timed_out) {
        *stuck_out = true;
        return 0;
    }
    if (rt_stack_overflows != overflows) rt_gc();

    Str *text;
    if (rt_caught_assert) text = msg;
    else if (rt_caught_has) text = rt_sprintf("failed with status %d: %s (nothing caught it)", rt_caught_status, msg);
    else text = rt_cat(S("runtime error: "), msg);

    // Trim trailing newline from rt_route_trace and split into `at` lines.
    const u8 *tp = rt_route_trace ? rt_route_trace->p : (const u8 *)"";
    i64 tn = rt_route_trace ? rt_route_trace->len : 0;
    if (tn > 0 && tp[tn - 1] == '\n') tn--;
    const u8 *at0 = 0;
    i64 at0_n = 0, at_rest = tn;
    if (tn > 0) {
        i64 nl = 0;
        while (nl < tn && tp[nl] != '\n') nl++;
        at0 = tp, at0_n = nl;
        at_rest = nl < tn ? nl + 1 : tn;
    }

    Buf why = {0};
    // First line of text, prefixed with innermost `at` location if present.
    i64 nl0 = 0;
    while (nl0 < text->len && text->p[nl0] != '\n') nl0++;
    buf_c(&why, "    ");
    if (at0 && at0_n > 0) {
        if (at0_n >= 7 && memcmp(at0, "    at ", 7) == 0) buf_add(&why, at0 + 7, at0_n - 7);
        else buf_add(&why, at0, at0_n);
        buf_c(&why, ": ");
    }
    buf_add(&why, text->p, nl0);
    buf_c(&why, "\n");
    // Remaining lines of text.
    if (nl0 < text->len) {
        i64 a = nl0 + 1;
        for (;;) {
            i64 e = a;
            while (e < text->len && text->p[e] != '\n') e++;
            buf_c(&why, "    ");
            if (e > a) buf_add(&why, text->p + a, e - a);
            buf_c(&why, "\n");
            if (e >= text->len) break;
            a = e + 1;
        }
    }
    // Remaining trace lines (at[1:]).
    if (at_rest < tn) {
        i64 a = at_rest;
        for (;;) {
            i64 e = a;
            while (e < tn && tp[e] != '\n') e++;
            buf_c(&why, "    ");
            if (e > a) buf_add(&why, tp + a, e - a);
            buf_c(&why, "\n");
            if (e >= tn) break;
            a = e + 1;
        }
    }
    if (rt_last_call && rt_last_call->len > 0) {
        buf_c(&why, "    last call: ");
        buf_str(&why, rt_last_call);
        buf_c(&why, "\n");
    }
    if (test_err_cap.len > 0) {
        i64 en = test_err_cap.len;
        if (en > 0 && test_err_cap.p[en - 1] == '\n') en--;
        i64 a = 0;
        while (a < en) {
            i64 e = a;
            while (e < en && test_err_cap.p[e] != '\n') e++;
            if (e > a) {
                buf_c(&why, "    ");
                buf_add(&why, test_err_cap.p + a, e - a);
                buf_c(&why, "\n");
            }
            a = e + 1;
        }
    }
    return buf_done(&why);
}

static Str *format_header_line(bool ok, i64 width, Str *at, Str *name) {
    Buf b = {0};
    buf_c(&b, ok ? "ok    " : "FAIL  ");
    buf_str(&b, at);
    for (i64 k = at->len; k < width; k++) buf_c(&b, " ");
    buf_c(&b, "  ");
    buf_str(&b, name);
    buf_c(&b, "\n");
    return buf_done(&b);
}

static void write_header_raw(i64 width, Str *at, Str *name) {
    write_c("FAIL  ");
    rt_write_all(1, at->p, at->len);
    for (i64 k = at->len; k < width; k++) write_c(" ");
    write_c("  ");
    rt_write_all(1, name->p, name->len);
    write_c("\n");
}

static bool ends_with_c(Str *s, const char *suf) {
    i64 n = 0;
    while (suf[n]) n++;
    return s && s->len >= n && memcmp(s->p + s->len - n, suf, (size_t)n) == 0;
}

_Noreturn void rt_run_tests(Tests *tests) {
    rt_in_test = true;
    rec_on = rec_run = 0; // tests are not recorded
    rt_catch_alrm();
    Str *filter = rt_argc > 1 ? str_c(rt_argv[1]) : S("");
    i64 limit = 30;
    if (tests->hooks) {
        i64 n;
        if (parse_pos_int(env_(S("ZEPTO_TEST_SECONDS")), &n)) limit = n;
    }
    TestDef **sel = rt_alloc((u64)(tests->n + 1) * sizeof(TestDef *), SCAN);
    i64 nsel = 0, width = 0;
    for (i64 i = 0; i < tests->n; i++) {
        if (strHas(tests->t[i].name, filter)) {
            sel[nsel++] = &tests->t[i];
            if (tests->t[i].at->len > width) width = tests->t[i].at->len;
        }
    }
    i64 from = 0, failed = 0, pid = my_pid();
    {
        i64 rf = 0, rfail = 0, rpid = 0;
        if (parse_resume(env_(S("ZEPTO_TEST_RESUME")), &rf, &rfail, &rpid) && rpid == pid && rf >= 0 && rf <= nsel && rfail >= 0) {
            from = rf, failed = rfail;
        }
    }
    row_buf = 0, row_n = row_cap = 0;
    for (i64 i = from; i < nsel; i++) {
        TestDef *t = sel[i];
        bool stuck = false;
        Str *why = run_one(tests->init, t->run, limit, &stuck);
        if (stuck) {
            failed++;
            row_flush(); // zero-alloc flush of any prior consecutive failures
            write_header_raw(width, t->at, t->name);
            write_c("    still running after ");
            write_i64(limit);
            write_c(limit == 1 ? " second\n" : " seconds\n");
            if (rt_last_call && rt_last_call->len > 0) {
                if (ends_with_c(rt_last_call, " (no answer yet)")) write_c("    waiting for: ");
                else write_c("    last call: ");
                rt_write_all(1, rt_last_call->p, rt_last_call->len);
                write_c("\n");
            }
            write_printed_raw(test_out_cap.p, test_out_cap.len);
            if (i + 1 < nsel) resume_exec(i + 1, failed, pid);
            // Last test timed out: write summary without heap allocation and exit 1.
            write_i64(nsel);
            write_c(nsel == 1 ? " test, " : " tests, ");
            write_i64(failed);
            write_c(" failed\n");
            sys_exit(1);
        }
        bool ok = why->len == 0;
        if (!ok) failed++;
        Result r;
        r.line = format_header_line(ok, width, t->at, t->name);
        r.why = why;
        r.same = same_key(why);
        r.same_msg = ok ? S("") : rt_sprintf("    same failure as %s\n", rt_go_quote(t->name));
        r.printed = format_printed(test_out_cap.p, test_out_cap.len);
        if (row_n > 0 && (r.same->len == 0 || !strEq(r.same, row_buf[0].same))) row_flush();
        row_push(r);
        if (r.same->len == 0) row_flush();
    }
    row_flush();
    if (tests->n == 0) {
        write_c("0 tests: the program has no `test \"name\" { ... }`\n");
    } else if (nsel == 0) {
        Str *note = env_(S("ZEPTO_TEST_NOTE"));
        Str *msg = rt_sprintf("0 tests: no test has %s in its name%s\n", rt_go_quote(filter), note ? note : S(""));
        rt_write_all(1, msg->p, msg->len);
        failed++;
    } else {
        Str *msg = rt_sprintf("%s, %d failed\n", plural_str(nsel, "test"), failed);
        rt_write_all(1, msg->p, msg->len);
    }
    sys_exit(failed > 0 ? 1 : 0);
}
