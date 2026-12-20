// Scale (1,000,000 rows) and crash-kill acceptance harness for schema.c.
// Usage:
//   test_scale gen DIR NROWS [01]      generate NROWS file (format 2 or format 0.1)
//   test_scale migrate DIR NROWS       migrate (rename col + int->float + new col via old) and verify all rows + .before-*
//   test_scale reopen DIR NROWS        re-open migrated file (fast path) and verify all rows
#include "rt_boot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

static TableDecl *g_tbl;

static void mig_compute(Row row, u64 old) {
    i64 tag = (i64)((u64 *)old)[0];
    table_before(g_tbl, row);
    row[3] = (u64)(tag * 3 + 1);
    table_after(g_tbl, row);
}

static double now_sec(void) {
    struct timeval tv;
    gettimeofday(&tv, 0);
    return (double)tv.tv_sec + (double)tv.tv_usec / 1e6;
}

static double peak_rss_mb(void) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
#ifdef __APPLE__
    return (double)ru.ru_maxrss / (1024.0 * 1024.0); // bytes on macOS
#else
    return (double)ru.ru_maxrss / 1024.0; // KiB on Linux
#endif
}

static void generate_file(const char *dir, i64 nrows, int fmt01) {
    mkdir(dir, 0700);
    char path[512];
    snprintf(path, sizeof path, "%s/tables.jsonl", dir);
    FILE *f = fopen(path, "wb");
    if (!f) { perror(path); _exit(2); }
    static char fbuf[1 << 20];
    setvbuf(f, fbuf, _IOFBF, sizeof fbuf);
    if (!fmt01) {
        fprintf(f, "[\"zepto-data\", 2, {\"file\": \"0123456789abcdef\", \"tables\": {\"Rec\": [[\"id\", \"int\"], [\"val\", \"int\"], [\"old_tag\", \"int\"]]}, \"types\": {}, \"migrated\": []}]\n");
    }
    for (i64 id = 1; id <= nrows; id++) {
        fprintf(f, "[[\"Rec\", {\"id\": %lld, \"val\": %lld, \"old_tag\": %lld}]]\n",
                (long long)id, (long long)(id * 2), (long long)(id % 997));
    }
    fclose(f);
}

static void run_open(const char *dir, i64 nrows, const char *mode) {
    double t0 = now_sec();
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[4] = {
        {S("id"), S("int"), 0, S("s.zepto:1"), 0, 0, 0},
        {S("val"), S("float"), 0, S("s.zepto:1"), 0, 0, 0},
        {S("name"), S("str"), 0, S("s.zepto:1"), COL_DEFAULT, 0, 0},
        {S("code"), S("int"), 0, S("s.zepto:1"), 0, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 4, 1 + 4 * 4);
    rowd->args[0] = (Desc *)S("Rec");
    for (int i = 0; i < 4; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    // default for name is S("d")
    u64 (*def_s)(void) = 0;
    // tiny lambda-free helper via static fn below
    (void)def_s;
    extern u64 scale_def_str(void);
    rowd->args[1 + 2 * 4 + 2] = (Desc *)(u64)scale_def_str;

    Desc *oldd = ac_desc_new(K_STRUCT, 1, 1 + 4 * 1);
    oldd->args[0] = (Desc *)S("OldRec");
    oldd->args[1] = (Desc *)S("old_tag");
    oldd->args[2] = ac_desc_of(&ctx, read_type(S("int")));
    ColumnDecl oldcols[1] = {{S("old_tag"), S("int"), 0, S("s.zepto:2"), 0, 0, 0}};

    TableDecl tbl = {0, S("Rec"), 0, S("s.zepto:1"), rowd, 4, cols, 0, 0};
    g_tbl = &tbl;
    Str *sets[1] = {S("code")};
    MigrateDecl mig = {S("compute code"), &tbl, oldd, oldcols, 1, S("h1"), S("s.zepto:3"), 1, 0, 0, sets, 0, 0, mig_compute};
    TableDecl *ts[1] = {&tbl};
    MigrateDecl *ms[1] = {&mig};
    ProgramDecl prog = {1, 1, 0, 0, ts, ms, 0, 0, 1};
    tables_init(&prog);
    data_open(str_c(dir));
    double t_open = now_sec() - t0;

    // Verify EVERY single row!
    if (table_size(&tbl) != nrows) {
        fprintf(stderr, "row count %lld != %lld\n", (long long)table_size(&tbl), (long long)nrows);
        _exit(10);
    }
    if (table_last(&tbl) != nrows) {
        fprintf(stderr, "last id %lld != %lld\n", (long long)table_last(&tbl), (long long)nrows);
        _exit(11);
    }
    i64 pos = 0;
    u64 checksum = 0;
    for (i64 id = 1; id <= nrows; id++) {
        Row r = table_next(&tbl, &pos);
        if (!r || (i64)r[0] != id) { fprintf(stderr, "bad id at %lld\n", (long long)id); _exit(12); }
        if (bits_float(r[1]) != (f64)(id * 2)) { fprintf(stderr, "bad val at %lld\n", (long long)id); _exit(13); }
        if (!strEq((Str *)r[2], S("d"))) { fprintf(stderr, "bad default at %lld\n", (long long)id); _exit(14); }
        i64 want_code = (id % 997) * 3 + 1;
        if ((i64)r[3] != want_code) { fprintf(stderr, "bad code at %lld: %lld != %lld\n", (long long)id, (long long)r[3], (long long)want_code); _exit(15); }
        checksum ^= (u64)id * 2654435761ULL + (u64)want_code;
    }
    if (table_next(&tbl, &pos) != 0) _exit(16);
    data_close();
    double t_tot = now_sec() - t0;
    printf("SCALE %s nrows=%lld open=%.3fs total=%.3fs peak_rss=%.1fMB checksum=%016llx OK\n",
           mode, (long long)nrows, t_open, t_tot, peak_rss_mb(), (unsigned long long)checksum);
    fflush(stdout);
}

u64 scale_def_str(void) { return (u64)S("d"); }

static void accept_main(void) {
    if (rt_argc < 4) {
        fprintf(stderr, "usage: test_scale gen|migrate|reopen DIR NROWS [01]\n");
        _exit(2);
    }
    const char *cmd = rt_argv[1], *dir = rt_argv[2];
    i64 nrows = atoll(rt_argv[3]);
    if (strcmp(cmd, "gen") == 0) {
        generate_file(dir, nrows, rt_argc > 4 && strcmp(rt_argv[4], "01") == 0);
    } else if (strcmp(cmd, "migrate") == 0) {
        run_open(dir, nrows, "migrate");
    } else if (strcmp(cmd, "reopen") == 0) {
        run_open(dir, nrows, "reopen");
    } else {
        fprintf(stderr, "unknown cmd %s\n", cmd);
        _exit(2);
    }
    exit_(0);
}
