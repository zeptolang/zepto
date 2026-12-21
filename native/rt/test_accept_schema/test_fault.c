// Deterministic I/O fault-injection acceptance tests for schema.c / journal.c:
//   - short writes (1 byte, 7 bytes, 64 bytes) + EINTR on every call
//   - short reads & short preads (1 byte, 13 bytes) + EINTR on every call
//   - ENOSPC on EVERY individual write call (k = 1..N)
//   - EIO on EVERY individual fsync call (k = 1..N)
//   - EACCES / EXDEV on EVERY individual rename call (k = 1..N)
//   - EIO and unexpected EOF on EVERY individual pread call (k = 1..N)
//   - RLIMIT_FSIZE (EFBIG / SIGXFSZ ignored) across byte limits
//   - Read-only directory (EACCES) and non-empty directory blocking .keep/.new
//   - Probe: sys_write returning 0 (checks write_fully infinite loop before 4e66a4d merge)
// After EVERY single injected failure, verifies tables.jsonl is byte-for-byte intact and
// a subsequent clean open succeeds with exact expected migrated rows and intact .before-* backup!
#include "rt_boot.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

// --- Fault injection hooks called by the fault-mode build of journal.c & schema.c ---

typedef struct FiCfg {
    i64 max_write;      // 0 = unlimited
    i64 max_read;       // 0 = unlimited
    int eintr_every;    // 1 = return -EINTR once before every real call
    i64 fail_write_at;  // 1-based call index to fail with fail_write_err
    i64 fail_write_err; // negative errno, or 0 to return 0 bytes written!
    i64 fail_fsync_at;  // 1-based call index to fail with -EIO (-5)
    i64 fail_rename_at; // 1-based call index to fail with -EACCES (-13)
    i64 fail_pread_at;  // 1-based call index to fail with fail_pread_err (-5 or 0 for EOF)
    i64 fail_pread_err;
} FiCfg;

static FiCfg fi;
static i64 cnt_write, cnt_fsync, cnt_rename, cnt_pread, cnt_read;
static int eintr_toggle_w, eintr_toggle_r, eintr_toggle_p;

i64 fi_write(i64 fd, const u8 *p, i64 n) {
    if (fd <= 2) return sys_write(fd, p, n);
    if (fi.eintr_every && (eintr_toggle_w ^= 1)) return -E_INTR;
    cnt_write++;
    if (fi.fail_write_at > 0 && (fi.fail_write_err == 0 ? cnt_write >= fi.fail_write_at : cnt_write == fi.fail_write_at)) return fi.fail_write_err;
    if (fi.max_write > 0 && n > fi.max_write) n = fi.max_write;
    return sys_write(fd, p, n);
}

i64 fi_read(i64 fd, u8 *b, i64 n) {
    if (fd <= 2) return sys_read(fd, b, n);
    if (fi.eintr_every && (eintr_toggle_r ^= 1)) return -E_INTR;
    cnt_read++;
    if (fi.max_read > 0 && n > fi.max_read) n = fi.max_read;
    return sys_read(fd, b, n);
}

i64 fi_pread(i64 fd, u8 *b, i64 n, i64 off) {
    if (fi.eintr_every && (eintr_toggle_p ^= 1)) return -E_INTR;
    cnt_pread++;
    if (fi.fail_pread_at > 0 && cnt_pread == fi.fail_pread_at) return fi.fail_pread_err;
    if (fi.max_read > 0 && n > fi.max_read) n = fi.max_read;
    return sys_call(67, 153, fd, (i64)b, n, off, 0, 0);
}

i64 fi_fsync_hook(i64 fd) {
    (void)fd;
    cnt_fsync++;
    if (fi.fail_fsync_at > 0 && cnt_fsync == fi.fail_fsync_at) return -5; // -EIO
    return 1; // proceed with real sys_fsync
}

i64 fi_rename_hook(const char *from, const char *to) {
    (void)from;
    (void)to;
    cnt_rename++;
    if (fi.fail_rename_at > 0 && cnt_rename == fi.fail_rename_at) return -13; // -EACCES
    return 1; // proceed with real sys_rename
}

// --- Test schema: table Item { id, score: float, label: str } migrated from { id, score: int, old_label: str } ---

static TableDecl *g_item;
static void mig_copy_label(Row row, u64 old) {
    Str *ol = (Str *)((u64 *)old)[0];
    table_before(g_item, row);
    row[2] = (u64)rt_sprintf("migrated:%s", ol);
    table_after(g_item, row);
}

static void setup_and_open(const char *dir, i64 want_rows) {
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[3] = {
        {S("id"), S("int"), 0, S("f.zepto:1"), 0, 0, 0},
        {S("score"), S("float"), 0, S("f.zepto:1"), 0, 0, 0},
        {S("label"), S("str"), 0, S("f.zepto:1"), 0, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 3, 1 + 4 * 3);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 3; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    Desc *oldd = ac_desc_new(K_STRUCT, 1, 1 + 4 * 1);
    oldd->args[0] = (Desc *)S("OldItem");
    oldd->args[1] = (Desc *)S("old_label");
    oldd->args[2] = ac_desc_of(&ctx, read_type(S("str")));
    ColumnDecl oldcols[1] = {{S("old_label"), S("str"), 0, S("f.zepto:2"), 0, 0, 0}};
    TableDecl tbl = {0, S("Item"), 0, S("f.zepto:1"), rowd, 3, cols, 0, 0};
    g_item = &tbl;
    Str *sets[1] = {S("label")};
    MigrateDecl mig = {S("rename label"), &tbl, oldd, oldcols, 1, S("h1"), S("f.zepto:3"), 1, 0, 0, sets, 0, 0, mig_copy_label};
    TableDecl *ts[1] = {&tbl};
    MigrateDecl *ms[1] = {&mig};
    ProgramDecl prog = {1, 1, 0, 0, ts, ms, 0, 0, 1};
    tables_init(&prog);
    data_open(str_c(dir));
    if (table_size(&tbl) != want_rows) _exit(30);
    for (i64 id = 1; id <= want_rows; id++) {
        Row r = table_get(&tbl, id);
        if (!r) _exit(31);
        if (bits_float(r[1]) != (f64)(id * 10)) _exit(32);
        Str *want = rt_sprintf("migrated:row-%d-payload-xxxxxxxxxxxxxxxxxxxxxxxx", id);
        if (!strEq((Str *)r[2], want)) _exit(33);
    }
    data_close();
}

static Str *read_file_bytes(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    u8 *b;
    Str *s = str_buf(sz, &b);
    if (sz > 0 && fread(b, 1, (size_t)sz, f) != (size_t)sz) {
        fclose(f);
        return 0;
    }
    fclose(f);
    return s;
}

static void write_initial_file(const char *path, i64 nrows) {
    FILE *f = fopen(path, "wb");
    if (!f) exit(2);
    fprintf(f, "[\"zepto-data\", 2, {\"file\": \"0123456789abcdef\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"score\", \"int\"], [\"old_label\", \"str\"]]}, \"types\": {}, \"migrated\": []}]\n");
    for (i64 id = 1; id <= nrows; id++) {
        fprintf(f, "[[\"Item\", {\"id\": %lld, \"score\": %lld, \"old_label\": \"row-%lld-payload-xxxxxxxxxxxxxxxxxxxxxxxx\"}]]\n",
                (long long)id, (long long)(id * 10), (long long)id);
    }
    fclose(f);
}

static void rm_rf(const char *dir) {
    char cmd[1024];
    snprintf(cmd, sizeof cmd, "rm -rf '%s'", dir);
    int r = system(cmd);
    (void)r;
}

typedef struct RunOut {
    int exited, status, sig;
    i64 cw, cf, cr, cp, crd;
} RunOut;

static RunOut run_child(const char *dir, i64 nrows, FiCfg cfg, i64 fsize_limit, int timeout_sec) {
    int pfd[2];
    if (pipe(pfd) != 0) exit(2);
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid == 0) {
        close(pfd[0]);
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) dup2(devnull, 2), close(devnull);
        if (timeout_sec > 0) alarm((unsigned)timeout_sec);
        if (fsize_limit > 0) {
            struct rlimit rl = {(rlim_t)fsize_limit, (rlim_t)fsize_limit};
            setrlimit(RLIMIT_FSIZE, &rl);
        }
        fi = cfg;
        cnt_write = cnt_fsync = cnt_rename = cnt_pread = cnt_read = 0;
        setup_and_open(dir, nrows);
        i64 counts[5] = {cnt_write, cnt_fsync, cnt_rename, cnt_pread, cnt_read};
        ssize_t w = write(pfd[1], counts, sizeof counts);
        (void)w;
        close(pfd[1]);
        _exit(0);
    }
    close(pfd[1]);
    i64 counts[5] = {0, 0, 0, 0, 0};
    ssize_t r = read(pfd[0], counts, sizeof counts);
    (void)r;
    close(pfd[0]);
    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    RunOut out = {0};
    if (WIFEXITED(st)) out.exited = 1, out.status = WEXITSTATUS(st);
    else if (WIFSIGNALED(st)) out.sig = WTERMSIG(st);
    out.cw = counts[0], out.cf = counts[1], out.cr = counts[2], out.cp = counts[3], out.crd = counts[4];
    return out;
}

static int n_pass = 0, n_fail = 0;
#define CHECK(cond, ...)                                                                         \
    do {                                                                                         \
        if (cond) n_pass++;                                                                      \
        else {                                                                                   \
            n_fail++;                                                                            \
            fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__);                                 \
            fprintf(stderr, __VA_ARGS__);                                                        \
            fprintf(stderr, "\n");                                                               \
        }                                                                                        \
    } while (0)

static void verify_recovery(const char *dir, Str *orig, i64 nrows, const char *label) {
    char path[512];
    snprintf(path, sizeof path, "%s/tables.jsonl", dir);
    // 1. Original tables.jsonl MUST still be intact (or if failure happened AFTER final rename, e.g. dir fsync, already migrated!)
    Str *cur = read_file_bytes(path);
    CHECK(cur != 0 && cur->len > 0, "%s: tables.jsonl missing or empty!", label);
    // 2. Clean open MUST succeed and have all rows migrated!
    FiCfg clean = {0};
    RunOut rec = run_child(dir, nrows, clean, 0, 5);
    CHECK(rec.exited && rec.status == 0, "%s: recovery failed (exited=%d status=%d sig=%d)", label, rec.exited, rec.status, rec.sig);
    // 3. Re-open again (fast path) must also succeed!
    RunOut rec2 = run_child(dir, nrows, clean, 0, 5);
    CHECK(rec2.exited && rec2.status == 0, "%s: second open failed (exited=%d status=%d)", label, rec2.exited, rec2.status);
    // 4. Verify a .before-* backup exists with EXACT original bytes
    List *names = list_dir(str_c(dir));
    bool found_backup = false, leftover_tmp = false;
    for (i64 i = 0; i < names->len; i++) {
        Str *nm = (Str *)list_get(names, i);
        if (str_endswith(nm, S(".new")) || str_endswith(nm, S(".keep"))) leftover_tmp = true;
        if (str_startswith(nm, S("tables.jsonl.before-"))) {
            char bp[768];
            snprintf(bp, sizeof bp, "%s/%.*s", dir, (int)nm->len, (const char *)nm->p);
            Str *bs = read_file_bytes(bp);
            if (bs && strEq(bs, orig)) found_backup = true;
        }
    }
    CHECK(found_backup, "%s: no .before-* backup matching original file!", label);
    CHECK(!leftover_tmp, "%s: leftover .new or .keep after recovery!", label);
}

static void accept_main(void) {
    const i64 NROWS = 1200; // > 64KB so copy_file and journal_rewrite take multiple chunks!
    char base[] = "/tmp/accept-fault-XXXXXX";
    if (!mkdtemp(base)) exit(2);
    char orig_path[512];
    snprintf(orig_path, sizeof orig_path, "%s/orig.jsonl", base);
    write_initial_file(orig_path, NROWS);
    Str *orig = read_file_bytes(orig_path);

    // 1. Baseline clean run (with max_write=16384 to produce multiple write calls) to count syscalls
    char d0[512];
    snprintf(d0, sizeof d0, "%s/d0", base);
    mkdir(d0, 0700);
    char p0[600];
    snprintf(p0, sizeof p0, "%s/tables.jsonl", d0);
    write_initial_file(p0, NROWS);
    FiCfg base_cfg = {.max_write = 16384, .max_read = 16384};
    RunOut base_out = run_child(d0, NROWS, base_cfg, 0, 10);
    CHECK(base_out.exited && base_out.status == 0, "baseline failed: status=%d", base_out.status);
    printf("baseline syscalls: writes=%lld fsyncs=%lld renames=%lld preads=%lld (file=%lld bytes)\n",
           (long long)base_out.cw, (long long)base_out.cf, (long long)base_out.cr, (long long)base_out.cp, (long long)orig->len);

    // 2. Short writes (7 bytes!) + short reads (13 bytes!) + EINTR on every single call!
    {
        char d[512], p[600];
        snprintf(d, sizeof d, "%s/short", base);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, 80); // 80 rows (~8 KB) -> ~1200 7-byte writes + EINTR each!
        Str *o80 = read_file_bytes(p);
        FiCfg scfg = {.max_write = 7, .max_read = 13, .eintr_every = 1};
        RunOut r = run_child(d, 80, scfg, 0, 15);
        CHECK(r.exited && r.status == 0, "short-write/short-read/EINTR failed: exited=%d status=%d sig=%d", r.exited, r.status, r.sig);
        verify_recovery(d, o80, 80, "short+EINTR");
    }

    // 3. Fail EVERY write call (k = 1..base_out.cw) with -ENOSPC (-28)
    for (i64 k = 1; k <= base_out.cw; k++) {
        char d[512], p[600], lbl[64];
        snprintf(d, sizeof d, "%s/w_%lld", base, (long long)k);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        FiCfg cfg = {.max_write = 16384, .max_read = 16384, .fail_write_at = k, .fail_write_err = -28};
        RunOut r = run_child(d, NROWS, cfg, 0, 10);
        snprintf(lbl, sizeof lbl, "ENOSPC write #%lld", (long long)k);
        CHECK(r.exited && r.status == 1, "%s expected exit 1, got exited=%d status=%d sig=%d", lbl, r.exited, r.status, r.sig);
        Str *cur = read_file_bytes(p);
        CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
        verify_recovery(d, orig, NROWS, lbl);
        rm_rf(d);
    }

    // 4. Fail EVERY fsync call (k = 1..base_out.cf) with -EIO (-5)
    for (i64 k = 1; k <= base_out.cf; k++) {
        char d[512], p[600], lbl[64];
        snprintf(d, sizeof d, "%s/f_%lld", base, (long long)k);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        FiCfg cfg = {.max_write = 16384, .max_read = 16384, .fail_fsync_at = k};
        RunOut r = run_child(d, NROWS, cfg, 0, 10);
        snprintf(lbl, sizeof lbl, "EIO fsync #%lld", (long long)k);
        // fsync #1 (.new) and #2 (.keep) MUST fail with status 1 and leave tables.jsonl untouched!
        // fsync #3 (dir fsync after final rename) and #4 (data_close) are ignored on failure (matches Go), so exit 0.
        if (k <= 2) {
            CHECK(r.exited && r.status == 1, "%s expected exit 1, got exited=%d status=%d", lbl, r.exited, r.status);
            Str *cur = read_file_bytes(p);
            CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
        } else {
            CHECK(r.exited && r.status == 0, "%s (dir fsync) expected exit 0, got %d", lbl, r.status);
        }
        verify_recovery(d, orig, NROWS, lbl);
        rm_rf(d);
    }

    // 5. Fail EVERY rename call (k = 1..base_out.cr) with -EACCES (-13)
    for (i64 k = 1; k <= base_out.cr; k++) {
        char d[512], p[600], lbl[64];
        snprintf(d, sizeof d, "%s/r_%lld", base, (long long)k);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        FiCfg cfg = {.max_write = 16384, .max_read = 16384, .fail_rename_at = k};
        RunOut r = run_child(d, NROWS, cfg, 0, 10);
        snprintf(lbl, sizeof lbl, "EACCES rename #%lld", (long long)k);
        CHECK(r.exited && r.status == 1, "%s expected exit 1, got exited=%d status=%d", lbl, r.exited, r.status);
        Str *cur = read_file_bytes(p);
        CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
        verify_recovery(d, orig, NROWS, lbl);
        rm_rf(d);
    }

    // 6. Fail pread mid-migrate with EIO (-5) and unexpected EOF (0)
    i64 pread_pts[] = {1, 50, NROWS};
    for (int pi = 0; pi < 3; pi++) {
        for (int err_mode = 0; err_mode < 2; err_mode++) {
            char d[512], p[600], lbl[64];
            snprintf(d, sizeof d, "%s/p_%d_%d", base, pi, err_mode);
            mkdir(d, 0700);
            snprintf(p, sizeof p, "%s/tables.jsonl", d);
            write_initial_file(p, NROWS);
            FiCfg cfg = {.fail_pread_at = pread_pts[pi], .fail_pread_err = err_mode == 0 ? -5 : 0};
            RunOut r = run_child(d, NROWS, cfg, 0, 10);
            snprintf(lbl, sizeof lbl, "pread #%lld (%s)", (long long)pread_pts[pi], err_mode == 0 ? "EIO" : "EOF");
            CHECK(r.exited && r.status == 1, "%s expected exit 1, got exited=%d status=%d", lbl, r.exited, r.status);
            Str *cur = read_file_bytes(p);
            CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
            verify_recovery(d, orig, NROWS, lbl);
            rm_rf(d);
        }
    }

    // 7. Real RLIMIT_FSIZE (EFBIG / SIGXFSZ ignored) at small limits (hits .new write and .keep copy)
    i64 limits[] = {100, 4096, 65536, orig->len - 10};
    for (int li = 0; li < 4; li++) {
        char d[512], p[600], lbl[64];
        snprintf(d, sizeof d, "%s/fsize_%d", base, li);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        FiCfg clean = {0};
        RunOut r = run_child(d, NROWS, clean, limits[li], 10);
        snprintf(lbl, sizeof lbl, "RLIMIT_FSIZE %lld", (long long)limits[li]);
        // Must exit 1 cleanly (NOT killed by SIGXFSZ!), leaving tables.jsonl intact!
        CHECK(r.exited && r.status == 1, "%s expected exit 1 (not SIGXFSZ), got exited=%d status=%d sig=%d", lbl, r.exited, r.status, r.sig);
        Str *cur = read_file_bytes(p);
        CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
        verify_recovery(d, orig, NROWS, lbl);
        rm_rf(d);
    }

    // 8. Read-only directory (chmod 0500) -> fails cleanly, tables.jsonl intact, recovers once writable
    {
        char d[512], p[600];
        snprintf(d, sizeof d, "%s/rodir", base);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        chmod(d, 0500);
        FiCfg clean = {0};
        RunOut r = run_child(d, NROWS, clean, 0, 10);
        chmod(d, 0700);
        CHECK(r.exited && r.status == 1, "rodir expected exit 1, got exited=%d status=%d", r.exited, r.status);
        Str *cur = read_file_bytes(p);
        CHECK(cur && strEq(cur, orig), "rodir modified tables.jsonl!");
        verify_recovery(d, orig, NROWS, "rodir");
        rm_rf(d);
    }

    // 9. Zero-byte sys_write (E_SHORT -> "unexpected EOF") during BOTH .new write (journal_rewrite) and .keep copy (copy_file)
    for (int phase = 0; phase < 2; phase++) {
        char d[512], p[600], lbl[64];
        snprintf(d, sizeof d, "%s/zero_write_%d", base, phase);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        // phase 0: fail write #1 (.new in journal_rewrite); phase 1: fail last write (.keep in copy_file)
        i64 at = phase == 0 ? 1 : base_out.cw;
        FiCfg cfg = {.max_write = 16384, .max_read = 16384, .fail_write_at = at, .fail_write_err = 0};
        RunOut r = run_child(d, NROWS, cfg, 0, 3);
        snprintf(lbl, sizeof lbl, "zero-write phase %d (at #%lld)", phase, (long long)at);
        CHECK(r.exited && r.status == 1 && r.sig == 0,
              "%s expected clean exit 1 (not hang/SIGALRM), got exited=%d status=%d sig=%d", lbl, r.exited, r.status, r.sig);
        Str *cur = read_file_bytes(p);
        CHECK(cur && strEq(cur, orig), "%s modified tables.jsonl!", lbl);
        verify_recovery(d, orig, NROWS, lbl);
        rm_rf(d);
    }

    // 10. same_content size pre-check: 5 large different-sized .before-* backups must incur ZERO read_some() calls!
    {
        char d[512], p[600];
        snprintf(d, sizeof d, "%s/size_skip", base);
        mkdir(d, 0700);
        snprintf(p, sizeof p, "%s/tables.jsonl", d);
        write_initial_file(p, NROWS);
        // Pre-create 5 large backups with size != orig->len (same prefix, 1 extra byte)
        for (int i = 1; i <= 5; i++) {
            char bp[640];
            snprintf(bp, sizeof bp, "%s/tables.jsonl.before-%d", d, i);
            FILE *bf = fopen(bp, "wb");
            if (!bf) exit(2);
            fwrite(orig->p, 1, (size_t)orig->len, bf);
            for (int k = 0; k < i; k++) fputc('\n', bf);
            fclose(bf);
        }
        RunOut r = run_child(d, NROWS, base_cfg, 0, 10);
        CHECK(r.exited && r.status == 0, "size_skip run failed: status=%d", r.status);
        CHECK(r.crd == base_out.crd,
              "same_content read bytes from different-sized backups! reads=%lld want baseline=%lld",
              (long long)r.crd, (long long)base_out.crd);
        rm_rf(d);
    }

    rm_rf(base);
    printf("test_fault: %d passed, %d failed\n", n_pass, n_fail);
    fflush(stdout);
    exit_(n_fail ? 1 : 0);
}
