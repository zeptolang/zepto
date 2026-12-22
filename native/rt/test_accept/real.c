// The whole runtime as it is, on a real system, under the operations of acc.c:
//   real serve DIR [arena]     transactions from stdin, one per line; after each the answer and, if it begins with a space, no dump
//   real once DIR              prints the rows as GET /dump of acc.zepto does, and ends
//   real script FILE [arena]   tables in memory only: the output that model.py check reads
//   real many N ROWS [arena]   N transactions on ROWS rows, and how much memory they need
//   real big DIR N             N rows: time to add, find, change, restart
#include "acc.h"
#include "sys.h"
extern unsigned char __data_start[], _end[];
void rt_gc_init(u8 *, u8 *, u8 *, u8 *, void *);
void rt_gc(void);
extern i64 rt_argc;
extern char **rt_argv, **rt_envp;
_Noreturn void exit_(i64 code);
void rt_out_str(Str *s);
void flushOut(void);
void rt_err_str(Str *s);
Str *read_file(Str *path);
Str *env_(Str *name);
extern i64 acc_stress; // gc.c as build_real.sh changes it: a collection at every n-th allocation

static Str *arg(i64 i) { return i < rt_argc ? str_c(rt_argv[i]) : S(""); }
static void tables_as_go(void) {
    for (i64 i = 0; i < 4; i++) {
        Buf b = {0};
        i64 pos = 0, n = 0;
        buf_c(&b, "[");
        for (Row r; (r = table_next(acc_table(i), &pos));) buf_c(&b, n++ ? ", " : ""), json_add(&b, acc_table(i)->row, (u64)r, false);
        buf_c(&b, "]\n");
        rt_out_str(buf_done(&b));
    }
}
static i64 ms(void) { i64 t[2]; sys_linux(113, 1, (i64)t, 0, 0, 0, 0); return t[0] * 1000 + t[1] / 1000000; }
static i64 rss(void) { // kB, /proc/self/statm
    static u8 b[256];
    i64 fd = sys_linux(56, -100, (i64)"/proc/self/statm", 0, 0, 0, 0), n = sys_read(fd, b, 255), i = 0, v = 0;
    sys_linux(57, fd, 0, 0, 0, 0, 0);
    while (i < n && b[i] != ' ') i++;
    for (i++; i < n && b[i] >= '0' && b[i] <= '9'; i++) v = v * 10 + b[i] - '0';
    return v * 4;
}
static i64 stored(void) { // with ZEPTO_WORKERS another process writes: wait for it
    i64 n = tables_sync();
    if (n >= 0 && data_fd() >= 0) data_settle(), n = tables_sync();
    return n;
}
static void answer(Str *line, bool script) {
    Answer a;
    acc_route(line, &a);
    rt_out_str(showInt(a.status)), rt_out_str(S(" ")), rt_out_str(a.text), rt_out_str(S("\n"));
    if (stored() < a.wait) failc("data_sync");
    if (!script) return;
    Str *ix = acc_check_indexes();
    rt_out_str(acc_dump()), rt_out_str(S("\n"));
    if (ix) rt_out_str(S("FOUND: ")), rt_out_str(ix), rt_out_str(S("\n"));
}
static __attribute__((noinline)) void go(void) { // in a frame of its own, below what main tells the collector
    if (env_(S("ACC_STRESS"))) acc_stress = strToInt(env_(S("ACC_STRESS")));
    acc_declare();
    acc_arena = strEq(arg(rt_argc - 1), S("arena"));
    if (strEq(arg(1), S("once"))) { data_open(arg(2)), tables_as_go(), exit_(0); }
    if (strEq(arg(1), S("script"))) {
        tables_opened();
        Str *t = read_file(arg(2));
        for (i64 at = 0, i = 0; i < t->len; i++)
            if (t->p[i] == '\n') answer(str_new(t->p + at, i - at), true), at = i + 1;
        exit_(0);
    }
    if (strEq(arg(1), S("many"))) {
        tables_opened();
        i64 n = strToInt(arg(2)), rows = strToInt(arg(3)), t0 = ms();
        Answer a;
        for (i64 i = 0; i < rows; i++) {
            acc_route(rt_sprintf("[{\"k\": \"add\", \"t\": \"Team\", \"v\": {\"name\": \"t%d\", \"note\": \"n%d\"}}]", i, i % 7), &a);
            if (a.status != 200) failc("add");
        }
        for (i64 i = 0; i < n; i++) {
            i64 id = i * 7919 % rows + 1;
            if (i % 4 == 0) acc_route(rt_sprintf("[{\"k\": \"set\", \"t\": \"Team\", \"id\": %d, \"c\": \"note\", \"v\": \"note %d\"}, {\"k\": \"set\", \"t\": \"Team\", \"id\": %d, \"c\": \"name\", \"v\": \"x%d\"}]", id, i, id, i), &a);
            else if (i % 4 == 1) acc_route(rt_sprintf("[{\"k\": \"add\", \"t\": \"Wide\", \"v\": {\"f\": %d.5, \"g\": %d, \"b\": true, \"lb\": [true], \"si\": [1, 2], \"of\": 1.5, \"tt\": null, \"mi\": {\"1\": \"a\"}, \"oo\": [1, null], \"os\": null, \"ls\": [[\"a\"]], \"mj\": {}}}]", i, i), &a);
            else if (i % 4 == 2) acc_route(rt_sprintf("[{\"k\": \"del\", \"t\": \"Wide\", \"id\": %d}]", i / 4 + 1), &a);
            else acc_route(rt_sprintf("[{\"k\": \"set\", \"t\": \"Team\", \"id\": %d, \"c\": \"name\", \"v\": \"y%d\"}, {\"k\": \"fail\"}]", id, i), &a);
            if (a.status != (i % 4 == 3 ? 418 : 200)) failf("transaction %d: %d %s", i, a.status, a.text);
            if (i % (n / 8) == n / 8 - 1) rt_gc(), rt_err_str(rt_sprintf("%d transactions, %d ms, %d kB\n", i + 1, ms() - t0, rss()));
        }
        exit_(0);
    }
    if (strEq(arg(1), S("big"))) { // one row per transaction, 1000 transactions per fsync
        i64 n = strToInt(arg(3)), t0 = ms();
        TableDecl *t = acc_table(0);
        data_open(arg(2));
        rt_err_str(rt_sprintf("open with %d rows: %d ms, %d kB\n", table_size(t), ms() - t0, rss())), t0 = ms();
        for (i64 i = table_size(t); i < n; i++) {
            u64 r[3] = {0, (u64)rt_sprintf("team number %d", i), (u64)rt_sprintf("note %d", i % 1000)};
            table_add(t, r), tx_commit();
            if (i % 1000 == 999) stored();
        }
        stored();
        rt_err_str(rt_sprintf("add up to %d rows: %d ms, %d kB\n", n, ms() - t0, rss())), t0 = ms();
        i64 sum = 0;
        for (i64 i = 0; i < n; i++) {
            u64 c[2] = {1, (u64)rt_sprintf("team number %d", i * 7919 % n)};
            sum += (i64)table_find(t, 1, c)[0];
        }
        rt_err_str(rt_sprintf("%d finds: %d ms (%d)\n", n, ms() - t0, sum)), t0 = ms();
        for (i64 i = 0; i < 100000; i++) {
            Row r = table_get(t, i * 7919 % n + 1);
            Str *v = rt_sprintf("changed %d", i);
            table_before(t, r), r[2] = (u64)v, table_after(t, r), tx_commit();
            if (i % 1000 == 999) stored();
        }
        rt_err_str(rt_sprintf("100000 changes: %d ms, %d kB\n", ms() - t0, rss())), t0 = ms();
        for (i64 i = 0; i < 1000; i++) table_delete(t, table_get(t, i + 1)), tx_commit();
        stored();
        rt_err_str(rt_sprintf("1000 deletes at the beginning: %d ms\n", ms() - t0));
        data_close(), exit_(0);
    }
    data_open(arg(2));
    rt_out_str(S("ready\n")), flushOut();
    static u8 *in;
    i64 cap = 1 << 16, n = 0;
    in = rt_alloc(cap, ATOMIC);
    for (;;) {
        i64 at = 0;
        for (i64 i = 0; i < n; i++)
            if (in[i] == '\n') {
                Str *l = str_new(in + at, i - at);
                if (strEq(l, S("@dump"))) tables_as_go();
                else if (strEq(l, S("@stop"))) data_close(), exit_(0);
                else answer(l, false);
                at = i + 1, flushOut();
            }
        memmove(in, in + at, n - at), n -= at;
        if (n == cap) {
            u8 *b = rt_alloc(cap * 2, ATOMIC);
            memcpy(b, in, n), in = b, cap *= 2;
        }
        i64 r = sys_read(0, in + n, cap - n);
        if (r <= 0) exit_(0);
        n += r;
    }
}
int main(int argc, char **argv, char **envp) {
    rt_gc_init(0, 0, __data_start, _end, __builtin_frame_address(0));
    rt_argc = argc, rt_argv = argv, rt_envp = envp;
    go();
}
