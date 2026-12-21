// Input, arguments and the environment, as in runtime/rt.go and runtime/files.go.
#include "record.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"

extern i64 rt_argc;
extern char **rt_argv, **rt_envp;

static const u8 *in_p; // what is left of stdin
static i64 in_n;
static bool in_read;

static void rest(void) {
    if (in_read) return;
    in_read = true;
    extern bool rt_arena_on;
    bool was = rt_arena_on; // stdin is kept for the whole program, not for a request
    rt_arena_on = false;
    Str *known = rec_run ? rec_known(REC_STDIN) : 0;
    if (known || rec_on == REC_PLAY) {
        if (known) in_p = known->p, in_n = known->len;
        rt_arena_on = was;
        return;
    }
    i64 cap = 1 << 16, n = 0;
    u8 *b = rt_alloc(cap, ATOMIC);
    for (;;) {
        if (n == cap) {
            u8 *nb = rt_alloc(cap * 2, ATOMIC);
            memcpy(nb, b, n);
            b = nb, cap *= 2;
        }
        i64 r = sys_read(0, b + n, cap - n);
        if (r == -4) continue; // EINTR
        if (r <= 0) break;
        n += r;
    }
    in_p = b, in_n = n;
    if (rec_run) rec_text(REC_STDIN, str_new(b, n));
    rt_arena_on = was;
}

static Str *text(const u8 *p, i64 n) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    s->p = p, s->len = n;
    return s;
}

Str *read_all_(void) {
    rest();
    Str *s = text(in_p, in_n);
    in_p += in_n, in_n = 0;
    return s;
}

List *read_lines_(void) { return str_splitlines(read_all_()); }

Str *read_line_(void) { // a str?: 0 at the end of input
    rest();
    if (in_n == 0) return 0;
    i64 i = 0;
    while (i < in_n && in_p[i] != '\n') i++;
    i64 len = i;
    if (len > 0 && in_p[len - 1] == '\r') len--;
    Str *s = text(in_p, len);
    if (i < in_n) i++;
    in_p += i, in_n -= i;
    return s;
}

Str *input_(void) {
    Str *s = read_line_();
    if (!s) failc("end of input");
    return s;
}

List *args_(void) {
    if (rec_on == REC_PLAY) return rec_args();
    List *l = list_new(0, 8, SCAN);
    for (i64 i = 1; i < rt_argc; i++) list_push(l, (u64)str_c(rt_argv[i]));
    return l;
}

static Str *env_get(Str *name) {
    for (i64 i = 0; i < name->len; i++)
        if (name->p[i] == '=' || name->p[i] == 0) return 0; // no name of the environment holds these
    if (name->len == 0) return 0;
    for (char **e = rt_envp; e && *e; e++) {
        const u8 *v = (const u8 *)*e;
        i64 i = 0;
        while (i < name->len && v[i] == name->p[i]) i++;
        if (i == name->len && v[i] == '=') return v[i + 1] ? str_c((const char *)v + i + 1) : 0;
    }
    return 0;
}

Str *env_(Str *name) { // a str?: 0 if the variable is missing or empty
    Str *v;
    if (rec_run && rec_env(name, &v)) return v;
    v = env_get(name);
    if (rec_run) rec_env_put(name, v);
    return v;
}

// strConcatN joins the parts of an f-string.
Str *strConcatN(Str **parts, i64 n) {
    i64 len = 0;
    for (i64 i = 0; i < n; i++) len += parts[i]->len;
    u8 *b;
    Str *s = str_buf(len, &b);
    for (i64 i = 0; i < n; i++) {
        memcpy(b, parts[i]->p, parts[i]->len);
        b += parts[i]->len;
    }
    return s;
}

i64 rt_none_check(u64 v) {
    if (v == 0) failc("the value is none");
    return (i64)v;
}
