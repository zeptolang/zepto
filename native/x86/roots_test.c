// Exercises native-tls's roots.c (readlinkat / readlink alias filtering, SSL_CERT_DIR, SSL_CERT_FILE)
// on Linux and macOS, x86-64 and ARM64 (roots_test.sh). Arguments: MODE BASE_DIR.
#define ZEPTO_RT_VISIBLE
#include "../rt/rt.h"
#include "../rt/sys.h"

typedef struct { void (*main)(void); void (*init)(void); u8 *globals, *globals_end, *rtdata, *rtdata_end; i64 os; u8 *text, *lines; } ProgInfo;
_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);
void rt_out_str(Str *s);
void rt_err_str(Str *s);
void flushOut(void);
extern i64 rt_argc;
extern char **rt_argv;

// From native-tls/native/rt/roots.c.
i64 roots_read(bool (*add)(const u8 *der, i64 n), Str **why);
u64 roots_stamp(void);
bool roots_system(void);

static u64 bss[64];

static i64 cstr_len(const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    return n;
}

static bool cstr_eq(const char *a, const char *b) {
    i64 na = cstr_len(a), nb = cstr_len(b);
    return na == nb && memcmp(a, b, (size_t)na) == 0;
}

static void join2(char *out, i64 cap, const char *a, const char *b) {
    i64 na = cstr_len(a), nb = cstr_len(b);
    if (na + 1 + nb + 1 > cap) {
        rt_err_str(S("FAIL: path too long\n"));
        sys_exit(1);
    }
    memcpy(out, a, (size_t)na);
    out[na] = '/';
    memcpy(out + na + 1, b, (size_t)nb + 1);
}

static _Noreturn void die(Str *msg) {
    flushOut();
    rt_err_str(S("FAIL: "));
    rt_err_str(msg);
    rt_err_str(S("\n"));
    sys_exit(1);
}

enum { DER_MAX = 16384 };
typedef struct {
    u8 buf[DER_MAX];
    i64 len;
    i64 hits;
} ExpectDer;

static ExpectDer exp_cert, exp_other, exp_single;
static i64 unknown_hits;

static void load_der(ExpectDer *dst, const char *base, const char *rel) {
    char path[4096];
    join2(path, (i64)sizeof path, base, rel);
    i64 fd = rt_os == 0 ? sys_call(56, 0, -100, (i64)path, 0, 0, 0, 0) : sys_call(0, 5, (i64)path, 0, 0, 0, 0, 0);
    if (fd < 0) die(rt_sprintf("cannot open %c (err %d)", path, fd));
    i64 n = 0;
    for (;;) {
        i64 r = sys_read(fd, dst->buf + n, DER_MAX - n);
        if (r == -4) continue;
        if (r < 0) die(rt_sprintf("cannot read %c (err %d)", path, r));
        if (r == 0) break;
        n += r;
        if (n == DER_MAX) die(rt_sprintf("der too large: %c", path));
    }
    sys_call(57, 6, fd, 0, 0, 0, 0, 0);
    if (n <= 0 || dst->buf[0] != 0x30) die(rt_sprintf("invalid der %c (len %d)", path, n));
    dst->len = n;
    dst->hits = 0;
}

static bool match_der(ExpectDer *e, const u8 *der, i64 n) {
    return n == e->len && memcmp(der, e->buf, (size_t)n) == 0;
}

static bool collect_cert(const u8 *der, i64 n) {
    if (n <= 0 || der[0] != 0x30) return false;
    if (match_der(&exp_cert, der, n)) exp_cert.hits++;
    else if (match_der(&exp_other, der, n)) exp_other.hits++;
    else if (match_der(&exp_single, der, n)) exp_single.hits++;
    else unknown_hits++;
    return true;
}

// Same syscall invocation as roots.c:is_alias (Linux arm64 #78 -> x86-64 #267 readlinkat; macOS #58 readlink).
static i64 do_readlink(const char *path, u8 *buf, i64 cap) {
    return rt_os == 0 ? sys_call(78, 0, -100, (i64)path, (i64)buf, cap, 0, 0) : sys_call(0, 58, (i64)path, (i64)buf, cap, 0, 0, 0);
}

static void check_readlink(const char *base) {
#ifdef __x86_64__
    if (sys_x86_number(78) != 267) die(rt_sprintf("sys_x86_number(78) = %d, want 267", sys_x86_number(78)));
#endif
    char path[4096];
    u8 buf[4096];

    join2(path, (i64)sizeof path, base, "certs/a1b2c3d4.0");
    i64 n = do_readlink(path, buf, (i64)sizeof buf);
    if (n != 8 || memcmp(buf, "cert.pem", 8) != 0)
        die(rt_sprintf("readlink(a1b2c3d4.0) = %d, want 8 (cert.pem)", n));

    join2(path, (i64)sizeof path, base, "certs/ext.pem");
    n = do_readlink(path, buf, (i64)sizeof buf);
    if (n != 18 || memcmp(buf, "../other/other.pem", 18) != 0)
        die(rt_sprintf("readlink(ext.pem) = %d, want 18 (../other/other.pem)", n));

    join2(path, (i64)sizeof path, base, "certs/cert.pem");
    n = do_readlink(path, buf, (i64)sizeof buf);
    if (n != -22) die(rt_sprintf("readlink(regular file) = %d, want -22 (-EINVAL)", n));

    join2(path, (i64)sizeof path, base, "certs/does-not-exist");
    n = do_readlink(path, buf, (i64)sizeof buf);
    if (n != -2) die(rt_sprintf("readlink(missing) = %d, want -2 (-ENOENT)", n));

    rt_out_str(S("readlink: ok\n"));
}

static void check_roots(const char *mode, const char *base) {
    load_der(&exp_cert, base, "der/cert.der");
    load_der(&exp_other, base, "der/other.der");
    load_der(&exp_single, base, "der/single.der");
    unknown_hits = 0;

    if (roots_system()) die(S("roots_system() returned true with SSL_CERT_* set"));

    Str *why = 0;
    i64 n = roots_read(collect_cert, &why);

    if (cstr_eq(mode, "dir-only")) {
        if (n != 2 || exp_cert.hits != 1 || exp_other.hits != 1 || exp_single.hits != 0 || unknown_hits != 0)
            die(rt_sprintf("dir-only: n=%d cert=%d other=%d single=%d unknown=%d (want 2, 1, 1, 0, 0)",
                           n, exp_cert.hits, exp_other.hits, exp_single.hits, unknown_hits));
        u64 s1 = roots_stamp(), s2 = roots_stamp();
        if (s1 == 0 || s1 != s2) die(S("dir-only: roots_stamp() unstable or zero"));
        rt_out_str(S("dir-only: ok\n"));
    } else if (cstr_eq(mode, "dir-env")) {
        if (n < 2 || exp_cert.hits != 1 || exp_other.hits != 1 || exp_single.hits != 0)
            die(rt_sprintf("dir-env: n=%d cert=%d other=%d single=%d (want >=2, 1, 1, 0)",
                           n, exp_cert.hits, exp_other.hits, exp_single.hits));
        rt_out_str(S("dir-env: ok\n"));
    } else if (cstr_eq(mode, "file")) {
        if (n != 1 || exp_cert.hits != 0 || exp_other.hits != 0 || exp_single.hits != 1 || unknown_hits != 0)
            die(rt_sprintf("file: n=%d cert=%d other=%d single=%d unknown=%d (want 1, 0, 0, 1, 0)",
                           n, exp_cert.hits, exp_other.hits, exp_single.hits, unknown_hits));
        rt_out_str(S("file: ok\n"));
    } else if (cstr_eq(mode, "file-and-dir")) {
        if (n != 3 || exp_cert.hits != 1 || exp_other.hits != 1 || exp_single.hits != 1 || unknown_hits != 0)
            die(rt_sprintf("file-and-dir: n=%d cert=%d other=%d single=%d unknown=%d (want 3, 1, 1, 1, 0)",
                           n, exp_cert.hits, exp_other.hits, exp_single.hits, unknown_hits));
        rt_out_str(S("file-and-dir: ok\n"));
    } else if (cstr_eq(mode, "empty")) {
        if (n != -1 || !why || why->len <= 0)
            die(rt_sprintf("empty: n=%d why_len=%d (want -1 and non-empty message)", n, why ? why->len : -1));
        rt_out_str(S("empty: ok\n"));
    } else {
        die(rt_sprintf("unknown mode %c", mode));
    }
}

static void program(void) {
    if (rt_argc < 3) die(S("usage: roots_test MODE BASE_DIR"));
    const char *mode = rt_argv[1], *base = rt_argv[2];
    if (cstr_eq(mode, "readlink")) check_readlink(base);
    else check_roots(mode, base);
}

static void init(void) {}

#ifdef __APPLE__
extern char from[] __asm__("segment$start$__DATA"), to[] __asm__("segment$end$__DATA");
#else
extern char __data_start[], _end[];
#define from __data_start
#define to _end
#endif

int main(int argc, char **argv, char **envp) {
    static ProgInfo info;
    info.main = program, info.init = init;
    info.globals = (u8 *)bss, info.globals_end = (u8 *)(bss + 64);
    info.rtdata = (u8 *)from, info.rtdata_end = (u8 *)to;
#ifdef __APPLE__
    info.os = 1;
#endif
    rt_start(argc, argv, envp, &info);
}
