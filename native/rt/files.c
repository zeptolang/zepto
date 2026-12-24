// Files, with the results and the messages of version 0.2.7 and before ("notes.txt: no such file or
// directory"): these are made of the path and the text of the errno (errno.h). Each function
// takes the steps of Go's os package in the same order, so that the error it reports is the same.
#include "desc.h"
#include "errno.h"
#include "files.h"
#include "record.h"
#include "rt.h"
#include "strings.h"
#include "sys.h"
#include "workers.h"

enum { E_NAMETOOLONG_L = 36, E_NAMETOOLONG_D = 63 }; // Linux/macOS errno values
enum { S_IFMT_ = 0xF000, S_IFDIR_ = 0x4000, S_IFREG_ = 0x8000, MAX_RW = 1 << 30 };

const char *rt_errno_name(i64 e) { // "" if it has none
    const char *t = "";
    if (rt_os == 0 && e > 0 && e < (i64)(sizeof errno_linux / sizeof errno_linux[0])) t = errno_linux[e];
    if (rt_os != 0 && e > 0 && e < (i64)(sizeof errno_darwin / sizeof errno_darwin[0])) t = errno_darwin[e];
    return t;
}

// The text of an errno as Go's syscall.Errno.Error gives it.
static Str *errno_text(i64 e) {
    const char *t = rt_errno_name(e);
    if (!*t) return rt_sprintf("errno %d", e);
    return str_c(t);
}

Str *rt_errno_text(i64 e) { return errno_text(e); }

extern bool rt_in_route; // web.c: true while a route runs
_Noreturn void failStatus(i64 status, Str *msg);

// An error with a file (path_fail): "path: text", or 400 in a route for names no file can have.
static int rec_op;   // record.c: what the program does with files, and with which path
static Str *rec_path;
static bool replayed(int op, Str *path, Str *text, u64 *known) {
    if (rec_file(op, path, text, known)) return true;
    rec_op = op, rec_path = path;
    return false;
}

static _Noreturn void path_fail(Str *path, i64 e) {
    if (rec_run && rec_path) rec_file_put(rec_op, rec_path, e, path == rec_path ? 0 : path, 0);
    if (rt_in_route) {
        if (e == (rt_os == 0 ? E_NAMETOOLONG_L : E_NAMETOOLONG_D))
            failStatus(400, S("the file name is too long"));
        for (i64 i = 0; i < path->len; i++)
            if (path->p[i] == 0) failStatus(400, S("the file name has a character with the code 0"));
    }
    failf("%s: %s", path, errno_text(e));
}

_Noreturn void rec_path_fail(Str *path, i64 e) { path_fail(path, e); }

// A copy of the path with a NUL at the end, or 0 if the path holds a NUL (Go: EINVAL).
const char *cpath(Str *p) {
    for (i64 i = 0; i < p->len; i++)
        if (p->p[i] == 0) return 0;
    char *c = rt_alloc(p->len + 1, ATOMIC);
    memcpy(c, p->p, p->len);
    return c;
}

i64 sys_open(const char *p, i64 flags, i64 mode) {
    i64 r;
    do {
        if (rt_os == 0) r = sys_call(56, 0, -100, (i64)p, flags, mode, 0, 0);
        else r = sys_call(0, 5, (i64)p, flags, mode, 0, 0, 0);
    } while (r == -E_INTR);
    return r;
}

void sys_close(i64 fd) { sys_call(57, 6, fd, 0, 0, 0, 0, 0); }

// stat (follow) or lstat: 0 and the file type bits in *mode, or a negative errno.
static i64 sys_stat(const char *p, bool follow, u32 *mode) {
    u64 buf[32]; // struct stat is 128 bytes on Linux arm64, 144 on x86-64 and macOS (stat64)
    i64 r;
    do {
        if (rt_os == 0) r = sys_call(79, 0, -100, (i64)p, (i64)buf, follow ? 0 : 0x100, 0, 0); // newfstatat, AT_SYMLINK_NOFOLLOW
        else r = sys_call(0, follow ? 338 : 340, (i64)p, (i64)buf, 0, 0, 0, 0);       // stat64, lstat64
    } while (r == -E_INTR);
    if (r < 0) return r;
    u8 *b = (u8 *)buf;
    *mode = rt_os == 0 ? *(u32 *)(b + STAT_MODE_LINUX) : *(u16 *)(b + 4);
    return 0;
}

static i64 retry(i64 linux_n, i64 darwin_n, i64 a, i64 b, i64 c, i64 d) {
    i64 r;
    do r = sys_call(linux_n, darwin_n, a, b, c, d, 0, 0);
    while (r == -E_INTR);
    return r;
}

static i64 sys_mkdir(const char *p, i64 mode) { return rt_os == 0 ? retry(34, 0, -100, (i64)p, mode, 0) : retry(0, 136, (i64)p, mode, 0, 0); }
i64 sys_unlink(const char *p) { return rt_os == 0 ? retry(35, 0, -100, (i64)p, 0, 0) : retry(0, 10, (i64)p, 0, 0, 0); }
i64 sys_rmdir(const char *p) { return rt_os == 0 ? retry(35, 0, -100, (i64)p, 0x200, 0) : retry(0, 137, (i64)p, 0, 0, 0); }
static i64 sys_chmod(const char *p, i64 mode) { return rt_os == 0 ? retry(53, 0, -100, (i64)p, mode, 0) : retry(0, 15, (i64)p, mode, 0, 0); }

// --- reading and writing ---

// How many bytes a file has, or -1 for what is no file or does not say.
static i64 size_of(i64 fd) {
    u64 buf[32]; // as in sys_stat
    if (retry(80, 339, fd, (i64)buf, 0, 0) < 0) return -1; // fstat, fstat64
    u8 *b = (u8 *)buf;
    u32 mode = rt_os == 0 ? *(u32 *)(b + STAT_MODE_LINUX) : *(u16 *)(b + 4);
    i64 size = *(i64 *)(b + (rt_os == 0 ? 48 : 96));
    return (mode & S_IFMT_) == S_IFREG_ && size > 0 && size < (i64)1 << 40 ? size : -1;
}

// Everything that fd still gives, up to an error if there is one. A file is read to where its text stays, into a block for its size and one
// byte more, which finds the end. For everything else the block grows, from first bytes on.
Str *rt_read_to_end(i64 fd, i64 first, i64 *e) {
    i64 size = size_of(fd), cap = size >= 0 ? size + 1 : first, n = 0;
    u8 *b;
    Str *s = str_buf(cap, &b);
    for (;;) {
        if (n == cap) {
            u8 *nb;
            Str *t = str_buf(cap * 2, &nb);
            memcpy(nb, b, n);
            rt_free(s, sizeof(Str) + (u64)cap);
            s = t, b = nb, cap *= 2;
        }
        i64 chunk = cap - n;
        if (chunk > MAX_RW) chunk = MAX_RW;
        i64 r = sys_read(fd, b + n, chunk);
        if (r == -E_INTR) continue;
        if (r < 0) *e = -r;
        if (r <= 0) break;
        n += r;
    }
    if (n < 2 || (n <= 1 << 16 && n < cap - cap / 4)) { // little in a block for much more
        Str *t = str_new(b, n);
        rt_free(s, sizeof(Str) + (u64)cap);
        return t;
    }
    s->len = n;
    return s;
}

Str *read_file(Str *path) {
    only_in_main();
    u64 known;
    if (rec_run && replayed(REC_READ, path, 0, &known)) return (Str *)known;
    const char *p = cpath(path);
    if (!p) path_fail(path, E_INVAL);
    u32 mode;
    if (rt_in_route && !rt_seen && sys_stat(p, true, &mode) == 0 && (mode & S_IFMT_) != S_IFREG_) rt_seen = true; // what a pipe gives is gone
    i64 fd = sys_open(p, oflags(L_CLOEXEC, D_CLOEXEC), 0);
    if (fd < 0) path_fail(path, -fd);
    i64 e = 0;
    Str *s = rt_read_to_end(fd, 512, &e);
    sys_close(fd);
    if (e) path_fail(path, e);
    if (rec_run) rec_file_put(REC_READ, path, 0, s, 0);
    return s;
}

static void write_to(Str *path, Str *text, i64 flags) {
    const char *p = cpath(path);
    if (!p) path_fail(path, E_INVAL);
    rt_seen = true;
    i64 fd = sys_open(p, flags, 0644);
    if (fd < 0) path_fail(path, -fd);
    const u8 *q = text->p;
    i64 n = text->len;
    while (n > 0) {
        i64 w = sys_write(fd, q, n < MAX_RW ? n : MAX_RW);
        if (w == -E_INTR) continue;
        if (w < 0) {
            sys_close(fd);
            path_fail(path, -w);
        }
        if (w == 0) {
            sys_close(fd);
            failf("%s: unexpected EOF", path);
        }
        q += w, n -= w;
    }
    sys_close(fd);
}

void write_file(Str *path, Str *text) {
    u64 known;
    if (rec_run && replayed(REC_WRITE_FILE, path, text, &known)) return;
    write_to(path, text, oflags(L_WRONLY | L_CREAT | L_TRUNC | L_CLOEXEC, D_WRONLY | D_CREAT | D_TRUNC | D_CLOEXEC));
    if (rec_run) rec_file_put(REC_WRITE_FILE, path, 0, text, 0);
}

void append_file(Str *path, Str *text) {
    u64 known;
    if (rec_run && replayed(REC_APPEND, path, text, &known)) return;
    write_to(path, text, oflags(L_WRONLY | L_CREAT | L_APPEND | L_CLOEXEC, D_WRONLY | D_CREAT | D_APPEND | D_CLOEXEC));
    if (rec_run) rec_file_put(REC_APPEND, path, 0, text, 0);
}

// --- asking ---

i64 file_exists(Str *path) {
    only_in_main();
    u64 known;
    if (rec_run && replayed(REC_EXISTS, path, 0, &known)) return (i64)known;
    const char *p = cpath(path);
    u32 mode;
    bool there = p && sys_stat(p, true, &mode) == 0;
    if (rec_run) rec_file_put(REC_EXISTS, path, 0, 0, there);
    return there;
}

i64 is_dir(Str *path) {
    only_in_main();
    u64 known;
    if (rec_run && replayed(REC_ISDIR, path, 0, &known)) return (i64)known;
    const char *p = cpath(path);
    u32 mode;
    bool dir = p && sys_stat(p, true, &mode) == 0 && (mode & S_IFMT_) == S_IFDIR_;
    if (rec_run) rec_file_put(REC_ISDIR, path, 0, 0, dir);
    return dir;
}

// os.ReadDir: the names without . and .., sorted by their bytes.
void sortList(List *l, Desc *d, i64 rev);

List *list_dir(Str *path) {
    only_in_main();
    u64 known;
    if (rec_run && !rec_opening && replayed(REC_LIST, path, 0, &known)) { // the names, each with a NUL behind it
        List *l = list_new(0, 8, SCAN);
        Str *all = (Str *)known;
        for (i64 i = 0, k; i < all->len; i = k + 1) {
            for (k = i; k < all->len && all->p[k]; k++) {}
            list_push(l, (u64)str_new(all->p + i, k - i));
        }
        return l;
    }
    const char *p = cpath(path);
    if (!p) path_fail(path, E_INVAL);
    i64 fd = sys_open(p, oflags(L_CLOEXEC, D_CLOEXEC), 0);
    if (fd < 0) path_fail(path, -fd);
    if (rt_os != 0) { // Go reads a folder on macOS through fdopendir, which refuses a file first
        u64 st[32];
        if (sys_call(0, 339, fd, (i64)st, 0, 0, 0, 0) == 0 && (*(u16 *)((u8 *)st + 4) & S_IFMT_) != S_IFDIR_) {
            sys_close(fd);
            path_fail(path, E_NOTDIR);
        }
    }
    List *l = list_new(0, 8, SCAN);
    i64 cap = 8192;
    u8 *buf = rt_alloc(cap, ATOMIC);
    for (;;) {
        i64 r;
        i64 base = 0;
        if (rt_os == 0) r = sys_call(61, 0, fd, (i64)buf, cap, 0, 0, 0); // getdents64
        else r = sys_call(0, 344, fd, (i64)buf, cap, (i64)&base, 0, 0); // getdirentries64
        if (r == -E_INTR) continue;
        if (r < 0) {
            sys_close(fd);
            path_fail(path, -r);
        }
        if (r == 0) break;
        for (i64 at = 0; at < r;) {
            u8 *e = buf + at;
            const char *name;
            i64 len, reclen;
            if (rt_os == 0) { // struct linux_dirent64: ino 8, off 8, reclen 2, type 1, name
                reclen = *(u16 *)(e + 16);
                name = (const char *)e + 19;
                len = 0;
                while (len < reclen - 19 && name[len]) len++;
            } else { // struct direntry: ino 8, seekoff 8, reclen 2, namlen 2, type 1, name
                reclen = *(u16 *)(e + 16);
                len = *(u16 *)(e + 18);
                name = (const char *)e + 21;
            }
            if (reclen <= 0) break;
            at += reclen;
            if ((len == 1 && name[0] == '.') || (len == 2 && name[0] == '.' && name[1] == '.')) continue;
            list_push(l, (u64)str_new((const u8 *)name, len));
        }
    }
    sys_close(fd);
    static const Desc str_desc = {K_STR, 0};
    sortList(l, (Desc *)&str_desc, 0);
    if (rec_run && !rec_opening) {
        Buf b = {0};
        for (i64 i = 0; i < l->len; i++) buf_str(&b, (Str *)list_get(l, i)), buf_add(&b, (const u8 *)"", 1);
        rec_file_put(REC_LIST, path, 0, buf_done(&b), 0);
    }
    return l;
}

// --- changing ---

// os.MkdirAll, step by step.
static i64 mkdir_all(Str *path, i64 perm, Str **bad) {
    const char *p = cpath(path);
    u32 mode;
    if (p && sys_stat(p, true, &mode) == 0) {
        if ((mode & S_IFMT_) == S_IFDIR_) return 0;
        *bad = path;
        return E_NOTDIR;
    }
    i64 i = path->len - 1;
    while (i >= 0 && path->p[i] == '/') i--;
    while (i >= 0 && path->p[i] != '/') i--;
    if (i < 0) i = 0;
    if (i > 0) {
        Str *parent = str_new(path->p, i);
        i64 e = mkdir_all(parent, perm, bad);
        if (e) return e;
    }
    i64 r = p ? sys_mkdir(p, perm) : -E_INVAL;
    if (r < 0) {
        if (p && sys_stat(p, false, &mode) == 0 && (mode & S_IFMT_) == S_IFDIR_) return 0;
        *bad = path;
        return -r;
    }
    return 0;
}

void make_dirs(Str *path, i64 mode) { // of the data; make_dir is for programs
    rec_path = 0;
    rt_seen = true;
    Str *bad = path;
    i64 e = mkdir_all(path, mode, &bad);
    if (e) path_fail(bad, e);
}

void make_dir(Str *path) {
    u64 known;
    if (rec_run && replayed(REC_MKDIR, path, 0, &known)) return;
    rt_seen = true;
    Str *bad = path;
    i64 e = mkdir_all(path, 0755, &bad);
    if (e) path_fail(bad, e);
    if (rec_run) rec_file_put(REC_MKDIR, path, 0, 0, 0);
}

// os.Remove: unlink, else rmdir, and the error of rmdir unless it is ENOTDIR.
void remove_file(Str *path) {
    u64 known;
    if (rec_run && replayed(REC_REMOVE, path, 0, &known)) return;
    const char *p = cpath(path);
    if (!p) path_fail(path, E_INVAL);
    rt_seen = true;
    i64 e = sys_unlink(p), e1 = e == 0 ? 0 : sys_rmdir(p);
    if (e1 == 0) {
        if (rec_run) rec_file_put(REC_REMOVE, path, 0, 0, 0);
        return;
    }
    if (-e1 != E_NOTDIR) e = e1;
    path_fail(path, -e);
}

void make_executable(Str *path) {
    u64 known;
    if (rec_run && replayed(REC_CHMOD, path, 0, &known)) return;
    const char *p = cpath(path);
    if (!p) path_fail(path, E_INVAL);
    rt_seen = true;
    i64 r = sys_chmod(p, 0755);
    if (r < 0) path_fail(path, -r);
    if (rec_run) rec_file_put(REC_CHMOD, path, 0, 0, 0);
}
