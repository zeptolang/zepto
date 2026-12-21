// Independent adversarial unit & edge-case acceptance tests for schema.c and schema_types.c.
#include "rt_boot.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int n_pass = 0, n_fail = 0;

#define CHECK(cond, ...)                                                                         \
    do {                                                                                         \
        if (cond) {                                                                              \
            n_pass++;                                                                            \
        } else {                                                                                 \
            n_fail++;                                                                            \
            fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__);                                 \
            fprintf(stderr, __VA_ARGS__);                                                        \
            fprintf(stderr, "\n");                                                               \
        }                                                                                        \
    } while (0)

static Str *read_os_file(const char *path) {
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

static void write_os_file(const char *path, const char *data, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) {
        perror(path);
        exit(2);
    }
    if (len > 0 && fwrite(data, 1, len, f) != len) {
        perror("fwrite");
        exit(2);
    }
    fclose(f);
}

static void rm_rf(const char *dir) {
    char cmd[1024];
    snprintf(cmd, sizeof cmd, "rm -rf '%s'", dir);
    int r = system(cmd);
    (void)r;
}

static JNode *parse_json_str(const char *s) {
    Parser p = {(const u8 *)s, (i64)strlen(s), 0, 0};
    return json_value(&p, S(""));
}

// Run a child function in a fork, capturing exit status and stderr text.
typedef struct ChildRes {
    int exited;
    int status;
    int sig;
    char err[16384];
} ChildRes;

static ChildRes run_forked(void (*fn)(void *), void *arg) {
    int pfd[2];
    if (pipe(pfd) != 0) exit(2);
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid == 0) {
        close(pfd[0]);
        dup2(pfd[1], 2);
        close(pfd[1]);
        fn(arg);
        flushOut();
        _exit(0);
    }
    close(pfd[1]);
    ChildRes res = {0};
    size_t tot = 0;
    for (;;) {
        ssize_t r = read(pfd[0], res.err + tot, sizeof(res.err) - 1 - tot);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) break;
        tot += (size_t)r;
    }
    res.err[tot] = 0;
    close(pfd[0]);
    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (WIFEXITED(st)) res.exited = 1, res.status = WEXITSTATUS(st);
    else if (WIFSIGNALED(st)) res.sig = WTERMSIG(st);
    return res;
}

// =========================================================================
// 1. schema_types.c: st_carries, st_inexact, st_fits, st_infer, st_empty
// =========================================================================

static void test_types_carries(void) {
    TypeEnv ea = {0}, eb = {0};
    env_add(&ea, S("Json"), S("json"));
    env_add(&eb, S("Json"), S("json"));
    env_add(&ea, S("Pt"), S("struct{x: int, y: int}"));
    env_add(&eb, S("Pt"), S("struct{x: float, y: int, z: str =}"));
    env_add(&ea, S("PtBad"), S("struct{x: int}"));
    env_add(&eb, S("PtBad"), S("struct{x: int, y: str}")); // no default
    env_add(&ea, S("Node"), S("struct{v: int, next: Node?}"));
    env_add(&eb, S("Node"), S("struct{v: float, next: Node?, tag: str =}"));
    env_add(&ea, S("Color"), S("enum{Red, Green, Rgb(r: int, g: int, b: int)}"));
    env_add(&eb, S("Color"), S("enum{Red, Green, Blue, Rgb(r: float, g: int, b: big)}"));
    env_add(&ea, S("ColorAddField"), S("enum{A(x: int)}"));
    env_add(&eb, S("ColorAddField"), S("enum{A(x: int, y: int =)}")); // enum variant cannot gain fields
    env_add(&ea, S("Tree"), S("enum{Leaf(int), Branch(Tree, Tree)}"));
    env_add(&eb, S("Tree"), S("enum{Leaf(float), Branch(Tree, Tree), Empty}"));

    struct { const char *a, *b; bool want; } cases[] = {
        {"int", "int", true},
        {"int", "float", true},
        {"int", "big", true},
        {"int", "int?", true},
        {"int", "float?", true},
        {"int", "big?", true},
        {"int?", "float?", true},
        {"int?", "big?", true},
        {"float", "int", false},
        {"big", "int", false},
        {"big", "float", false},
        {"int?", "int", false},
        {"str", "str?", true},
        {"bool", "bool?", true},
        {"[int]", "[float]", true},
        {"[int]", "[big?]", true},
        {"{int}", "{float}", true},
        {"{str: int}", "{str: float}", true},
        {"{int: int}", "{float: int}", false}, // map keys invariant
        {"{Node: int}", "{Node: int}", false}, // map key struct changed!
        {"(int, str)", "(float, str?)", true},
        {"(int, str)", "(int, str, int)", false},
        {"Pt", "Pt", true},
        {"Pt", "Pt?", true},
        {"PtBad", "PtBad", false},
        {"Node", "Node", true},
        {"Color", "Color", true},
        {"ColorAddField", "ColorAddField", false},
        {"Tree", "Tree", true},
        {"Json", "Json", true},
        {"Json", "Json?", true},
        {"int", "Json", false},
        {"Pt", "Json", false},
        {"Json", "Pt", false},
        {"bad type!", "bad type!", true},
        {"bad type!", "other!", false},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        bool got = st_carries(read_type(str_c(cases[i].a)), read_type(str_c(cases[i].b)), &ea, &eb);
        CHECK(got == cases[i].want, "st_carries(%s -> %s) = %d, want %d", cases[i].a, cases[i].b, got, cases[i].want);
    }
}

static void test_types_inexact(void) {
    TypeEnv ea = {0}, eb = {0};
    env_add(&ea, S("Box"), S("struct{n: int}"));
    env_add(&eb, S("Box"), S("struct{n: float}"));
    env_add(&ea, S("Node"), S("struct{v: int, next: Node?}"));
    env_add(&eb, S("Node"), S("struct{v: float, next: Node?}"));
    env_add(&ea, S("Sh"), S("enum{Dot, Circle(r: int), Pair(int, int)}"));
    env_add(&eb, S("Sh"), S("enum{Dot, Circle(r: float), Pair(int, float)}"));

    struct { const char *json, *a, *b, *want_where, *want_num; } cases[] = {
        {"9007199254740992", "int", "float", 0, 0},                        // 2^53 exact
        {"9007199254740993", "int", "float", "", "9007199254740993"},      // 2^53 + 1 inexact
        {"9007199254740994", "int", "float", 0, 0},                        // 2^53 + 2 exact
        {"-9007199254740992", "int", "float", 0, 0},                       // -2^53 exact
        {"-9007199254740993", "int", "float", "", "-9007199254740993"},    // -(2^53 + 1) inexact
        {"9223372036854775807", "int", "float", "", "9223372036854775807"},
        {"-9223372036854775808", "int", "float", "", "-9223372036854775808"},
        {"9200000000000000000", "int", "float", "", "9200000000000000000"}, // >= 9.2e18
        {"null", "int?", "float?", 0, 0},
        {"9007199254740993", "int?", "float?", "", "9007199254740993"},
        {"[1, 9007199254740993]", "[int]", "[float]", "[1]", "9007199254740993"},
        {"[9007199254740993]", "{int}", "{float}", "[0]", "9007199254740993"},
        {"{\"k\": 9007199254740993}", "{str: int}", "{str: float}", ".k", "9007199254740993"},
        {"[1, 9007199254740993]", "(int, int)", "(int, float)", "[1]", "9007199254740993"},
        {"{\"n\": 9007199254740993}", "Box", "Box", ".n", "9007199254740993"},
        {"{\"v\": 1, \"next\": {\"v\": 9007199254740993, \"next\": null}}", "Node", "Node", ".next.v", "9007199254740993"},
        {"{\"Circle\": {\"r\": 9007199254740993}}", "Sh", "Sh", ".Circle.r", "9007199254740993"},
        {"{\"Pair\": [1, 9007199254740993]}", "Sh", "Sh", ".Pair[1]", "9007199254740993"},
        {"\"Dot\"", "Sh", "Sh", 0, 0},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        Str *num = 0;
        Str *w = st_inexact(parse_json_str(cases[i].json), read_type(str_c(cases[i].a)), read_type(str_c(cases[i].b)), &ea, &eb, &num);
        if (!cases[i].want_where) {
            CHECK(w == 0, "st_inexact(%s) expected 0, got %.*s", cases[i].json, w ? (int)w->len : 0, w ? (const char *)w->p : "");
        } else {
            CHECK(w != 0 && strEq(w, str_c(cases[i].want_where)) && num && strEq(num, str_c(cases[i].want_num)),
                  "st_inexact(%s) got (%.*s, %.*s), want (%s, %s)", cases[i].json,
                  w ? (int)w->len : 0, w ? (const char *)w->p : "",
                  num ? (int)num->len : 0, num ? (const char *)num->p : "",
                  cases[i].want_where, cases[i].want_num);
        }
    }

    // Probe depth > 100 boundary (same as Go MAX_DEPTH=100): construct 105-deep Node chain
    Buf deep = {0};
    for (int i = 0; i < 105; i++) buf_c(&deep, "{\"v\": 1, \"next\": ");
    buf_c(&deep, "{\"v\": 9007199254740993, \"next\": null}");
    for (int i = 0; i < 105; i++) buf_c(&deep, "}");
    Str *ds = buf_done(&deep);
    Parser dp = {ds->p, ds->len, 0, 0};
    Str *num = 0;
    Str *w = st_inexact(json_value(&dp, S("")), read_type(S("Node")), read_type(S("Node")), &ea, &eb, &num);
    // Depth > 100 stops checking (matches Go line 405). Documented remark, verify no crash/UB.
    CHECK(w == 0, "st_inexact depth 105 expected 0 (matches Go MAX_DEPTH=100)");
}

static void test_types_01(void) {
    TypeEnv e = {0};
    env_add(&e, S("Json"), S("json"));
    env_add(&e, S("Pt"), S("struct{x: int, y: int =}"));
    env_add(&e, S("Sh"), S("enum{Dot, Circle(r: float), Pair(int, int)}"));

    CHECK(st_fits(parse_json_str("42"), read_type(S("int")), &e), "fits 42 int");
    CHECK(st_fits(parse_json_str("2.0"), read_type(S("int")), &e), "fits 2.0 int");
    CHECK(!st_fits(parse_json_str("2.5"), read_type(S("int")), &e), "not fits 2.5 int");
    CHECK(!st_fits(parse_json_str("9007199254740992.0"), read_type(S("int")), &e), "not fits 2^53 float as int");
    CHECK(st_fits(parse_json_str("-9223372036854775808"), read_type(S("int")), &e), "fits INT64_MIN int");
    CHECK(!st_fits(parse_json_str("9223372036854775808"), read_type(S("int")), &e), "not fits INT64_MAX+1 int");
    CHECK(st_fits(parse_json_str("9007199254740992"), read_type(S("float")), &e), "fits 2^53 float");
    CHECK(!st_fits(parse_json_str("9007199254740993"), read_type(S("float")), &e), "not fits 2^53+1 float");
    CHECK(st_fits(parse_json_str("99999999999999999999999"), read_type(S("big")), &e), "fits big");
    CHECK(!st_fits(parse_json_str("1.0"), read_type(S("big")), &e), "not fits 1.0 big");
    CHECK(st_fits(parse_json_str("{\"1\": \"a\", \"-5\": \"b\"}"), read_type(S("{int: str}")), &e), "fits {int: str}");
    CHECK(!st_fits(parse_json_str("{\"x\": \"a\"}"), read_type(S("{int: str}")), &e), "not fits bad int key");
    CHECK(st_fits(parse_json_str("{\"x\": 1}"), read_type(S("Pt")), &e), "fits Pt with default omitted");
    CHECK(!st_fits(parse_json_str("{\"y\": 1}"), read_type(S("Pt")), &e), "not fits Pt missing req x");
    CHECK(!st_fits(parse_json_str("{\"x\": 1, \"extra\": 2}"), read_type(S("Pt")), &e), "not fits Pt extra field");
    CHECK(st_fits(parse_json_str("\"Dot\""), read_type(S("Sh")), &e), "fits Sh Dot");
    CHECK(st_fits(parse_json_str("{\"Circle\": {\"r\": 3}}"), read_type(S("Sh")), &e), "fits Sh Circle");
    CHECK(st_fits(parse_json_str("{\"Pair\": [1, 2]}"), read_type(S("Sh")), &e), "fits Sh Pair");
    CHECK(!st_fits(parse_json_str("{\"Pair\": [1]}"), read_type(S("Sh")), &e), "not fits Sh Pair len 1");
    CHECK(!st_fits(parse_json_str("\"Unknown\""), read_type(S("Sh")), &e), "not fits Sh Unknown");

    // Infer + unify + known
    SType *g = st_unseen();
    g = st_unify(g, st_infer(parse_json_str("null")));
    g = st_unify(g, st_infer(parse_json_str("1")));
    g = st_unify(g, st_infer(parse_json_str("2.5")));
    CHECK(strEq(st_text(st_known(g)), S("float?")), "unify null+int+float = float?");

    SType *g2 = st_unify(st_infer(parse_json_str("[]")), st_infer(parse_json_str("[1, 99999999999999999999]")));
    CHECK(strEq(st_text(st_known(g2)), S("[big]")), "unify []+[int,big] = [big]");

    SType *g3 = st_infer(parse_json_str("null"));
    CHECK(strEq(st_text(st_known(g3)), S("Json?")), "known(null) = Json?");

    SType *g4 = st_infer(parse_json_str("[]"));
    CHECK(strEq(st_text(st_known(g4)), S("[Json]")), "known([]) = [Json]");

    // Deeply nested JSON (depth 2000) in st_fits (stops at 1000) and st_infer (no stack crash!)
    Buf b = {0};
    for (int i = 0; i < 2000; i++) buf_c(&b, "[");
    buf_c(&b, "1");
    for (int i = 0; i < 2000; i++) buf_c(&b, "]");
    Str *deep = buf_done(&b);
    Parser p = {deep->p, deep->len, 0, 0};
    JNode *dn = json_value(&p, S(""));
    CHECK(!st_fits(dn, read_type(S("[[int]]")), &e), "deep fits returns false safely");
    SType *inf = st_infer(dn);
    Str *inftxt = st_text(st_known(inf));
    CHECK(inftxt->len == 4003, "deep st_infer 2000-level array succeeded (len=%d)", (int)inftxt->len);
}

static Str *fail_rule_always(u64 w) {
    (void)w;
    return S("must be positive");
}

static void test_st_empty(void) {
    TypeEnv env = {0};
    env_add(&env, S("RecEnum"), S("enum{Loop(RecEnum), Done}"));
    env_add(&env, S("MutEnum"), S("enum{Wrap(MutBox), Leaf}"));
    env_add(&env, S("MutBox"), S("struct{e: MutEnum}"));
    env_add(&env, S("BadA"), S("struct{b: BadB}"));
    env_add(&env, S("BadB"), S("struct{a: BadA}"));
    env_add(&env, S("Ruled"), S("struct{z: int}"));
    DescCtx ctx = {&env, {{0}}, 0};

    // Enum whose first variant holds itself -> picks Done (tag 1)
    Desc *de = ac_desc_of(&ctx, read_type(S("RecEnum")));
    u64 *ev = (u64 *)st_empty(de);
    CHECK(ev != 0 && ev[0] == 1, "st_empty(RecEnum) picked variant 1 (Done)");

    // Mutually recursive enum -> picks Leaf (tag 1)
    Desc *dm = ac_desc_of(&ctx, read_type(S("MutEnum")));
    u64 *mv = (u64 *)st_empty(dm);
    CHECK(mv != 0 && mv[0] == 1, "st_empty(MutEnum) picked variant 1 (Leaf)");

    // Struct with rule and no default -> succeeds (does not run rule)
    Desc *dr = ac_desc_of(&ctx, read_type(S("Ruled")));
    dr->args[1 + 3 * dr->n + 0] = (Desc *)(u64)fail_rule_always;
    u64 *rv = (u64 *)st_empty(dr);
    CHECK(rv != 0 && rv[0] == 0, "st_empty(Ruled) succeeded with 0 despite rule");

    // Uninhabited recursive struct -> fails cleanly with expected message
    Desc *dbad = ac_desc_of(&ctx, read_type(S("BadA")));
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (!err) {
        st_empty(dbad);
        rt_try_leave(&f);
        CHECK(false, "st_empty(BadA) should have failed");
    } else {
        CHECK(strEq(err, S("a value of this type cannot be made")), "st_empty(BadA) error = %.*s", (int)err->len, (const char *)err->p);
    }
}

// =========================================================================
// 2. Places / Far-apart / Negative / Zero / INT64_MIN / INT64_MAX-1 IDs
// =========================================================================

static TableDecl *g_tbl;
static i64 g_visit_ids[32];
static i64 g_nvisit;

static void mig_record_id(Row row, u64 old) {
    (void)old;
    if (g_nvisit < 32) g_visit_ids[g_nvisit++] = (i64)row[0];
    table_before(g_tbl, row);
    row[2] = (u64)((i64)row[1] * 10);
    table_after(g_tbl, row);
}

static void child_far_ids(void *arg) {
    const char *dir = (const char *)arg;
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[3] = {
        {S("id"), S("int"), 0, S("t.zepto:1"), 0, 0, 0},
        {S("v"), S("int"), 0, S("t.zepto:1"), 0, 0, 0},
        {S("w"), S("int"), 0, S("t.zepto:1"), 0, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 3, 1 + 4 * 3);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 3; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    TableDecl tbl = {0, S("Item"), 0, S("t.zepto:1"), rowd, 3, cols, 0, 0};
    g_tbl = &tbl;
    Str *sets[1] = {S("w")};
    MigrateDecl mig = {S("fill w"), &tbl, 0, 0, 0, S("h1"), S("t.zepto:2"), 1, 0, 0, sets, 0, 0, mig_record_id};
    TableDecl *ts[1] = {&tbl};
    MigrateDecl *ms[1] = {&mig};
    ProgramDecl prog = {1, 1, 0, 0, ts, ms, 0, 0, 1};
    tables_init(&prog);
    data_open(str_c(dir));

    // Verify visited IDs strictly ascending: INT64_MIN, -100, -1, 0, 60000, 150000, 200000, 250000, 1000000000000, INT64_MAX-1
    i64 want[] = {INT64_MIN, -100, -1, 0, 60000, 150000, 200000, 250000, 1000000000000LL, INT64_MAX - 1};
    i64 nwant = (i64)(sizeof(want) / sizeof(want[0]));
    if (g_nvisit != nwant) {
        fprintf(stderr, "visited %lld != %lld\n", (long long)g_nvisit, (long long)nwant);
        _exit(10);
    }
    for (i64 i = 0; i < nwant; i++) {
        if (g_visit_ids[i] != want[i]) {
            fprintf(stderr, "visit[%lld]=%lld want %lld\n", (long long)i, (long long)g_visit_ids[i], (long long)want[i]);
            _exit(11);
        }
        Row r = table_get(&tbl, want[i]);
        if (!r || (i64)r[2] != (i64)r[1] * 10) {
            fprintf(stderr, "bad row id=%lld\n", (long long)want[i]);
            _exit(12);
        }
    }
    // Deleted rows (id 777 and id 300000) must be absent
    if (table_get(&tbl, 777) != 0 || table_get(&tbl, 300000) != 0) _exit(13);
    if (table_last(&tbl) != INT64_MAX - 1) _exit(14);
    data_close();
}

static void test_places_and_ids(void) {
    char dir[] = "/tmp/accept-places-XXXXXX";
    if (!mkdtemp(dir)) exit(2);
    char path[512];
    snprintf(path, sizeof path, "%s/tables.jsonl", dir);
    // Out-of-order far-apart + negative + zero + extreme IDs + duplicate on same line + add/del/readd
    const char *data =
        "[\"zepto-data\", 2, {\"file\": \"0000000000000001\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"v\", \"int\"]]}, \"types\": {}, \"migrated\": []}]\n"
        "[[\"Item\", {\"id\": 200000, \"v\": 2}], [\"Item\", {\"id\": 777, \"v\": 99}], [\"Item\", 777]]\n"
        "[[\"Item\", {\"id\": 60000, \"v\": 1}], [\"Item\", {\"id\": 60000, \"v\": 11}]]\n"
        "[[\"Item\", {\"id\": 150000, \"v\": 3}], [\"Item\", {\"id\": 250000, \"v\": 4}]]\n"
        "[[\"Item\", {\"id\": -1, \"v\": 5}], [\"Item\", {\"id\": -100, \"v\": 6}], [\"Item\", {\"id\": 0, \"v\": 7}]]\n"
        "[[\"Item\", {\"id\": -9223372036854775808, \"v\": 8}], [\"Item\", {\"id\": 9223372036854775806, \"v\": 9}]]\n"
        "[[\"Item\", {\"id\": 1000000000000, \"v\": 10}], [\"Item\", {\"id\": 300000, \"v\": 12}]]\n"
        "[[\"Item\", 300000]]\n";
    write_os_file(path, data, strlen(data));
    ChildRes res = run_forked(child_far_ids, dir);
    CHECK(res.exited && res.status == 0, "far/negative/extreme IDs failed: status=%d sig=%d err=%s", res.status, res.sig, res.err);
    rm_rf(dir);
}

// =========================================================================
// 3. keep_old / same_content edge cases (65536 boundary, collisions, symlinks, dirs, relative paths)
// =========================================================================

static u64 def_zero(void) { return 0; }

static void child_add_col_open(void *arg) {
    const char *dir = (const char *)arg;
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[3] = {
        {S("id"), S("int"), 0, S("t.zepto:1"), 0, 0, 0},
        {S("s"), S("str"), 0, S("t.zepto:1"), 0, 0, 0},
        {S("n"), S("int"), 0, S("t.zepto:1"), COL_DEFAULT, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 3, 1 + 4 * 3);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 3; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    rowd->args[1 + 2 * 3 + 2] = (Desc *)(u64)def_zero;
    TableDecl tbl = {0, S("Item"), 0, S("t.zepto:1"), rowd, 3, cols, 0, 0};
    TableDecl *ts[1] = {&tbl};
    ProgramDecl prog = {1, 0, 0, 0, ts, 0, 0, 0, 1};
    tables_init(&prog);
    data_open(str_c(dir));
    data_close();
}

static void make_exact_size_file(const char *path, size_t target_len) {
    const char *hdr = "[\"zepto-data\", 2, {\"file\": \"0000000000000001\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"s\", \"str\"]]}, \"types\": {}, \"migrated\": []}]\n";
    const char *pre = "[[\"Item\", {\"id\": 1, \"s\": \"";
    const char *suf = "\"}]]\n";
    size_t fixed = strlen(hdr) + strlen(pre) + strlen(suf);
    if (target_len < fixed) exit(2);
    size_t pad = target_len - fixed;
    char *buf = malloc(target_len + 1);
    memcpy(buf, hdr, strlen(hdr));
    memcpy(buf + strlen(hdr), pre, strlen(pre));
    memset(buf + strlen(hdr) + strlen(pre), 'a', pad);
    memcpy(buf + strlen(hdr) + strlen(pre) + pad, suf, strlen(suf));
    write_os_file(path, buf, target_len);
    free(buf);
}

static void test_keep_old_edges(void) {
    // 3a: Exact PIECE (65536) bytes with an existing .before-* that has 65537 bytes (same first 65536 bytes + extra '\n')!
    {
        char dir[] = "/tmp/accept-keep-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512], bpath[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        snprintf(bpath, sizeof bpath, "%s/tables.jsonl.before-100", dir);
        make_exact_size_file(path, 65536);
        Str *orig = read_os_file(path);
        // Write 65537-byte file with identical first 65536 bytes
        char *longer = malloc(65537);
        memcpy(longer, orig->p, 65536);
        longer[65536] = '\n';
        write_os_file(bpath, longer, 65537);
        free(longer);

        ChildRes res = run_forked(child_add_col_open, dir);
        CHECK(res.exited && res.status == 0, "keep_old 65536 vs 65537 failed: %s", res.err);
        // Must NOT reuse before-100! Must create a new before-* file.
        CHECK(strstr(res.err, "kept as tables.jsonl.before-100\n") == NULL,
              "same_content falsely matched 65536-byte file with 65537-byte file! err=%s", res.err);
        rm_rf(dir);
    }

    // 3b: Exact PIECE (65536) bytes with IDENTICAL existing .before-100 -> MUST reuse before-100!
    {
        char dir[] = "/tmp/accept-keep2-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512], bpath[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        snprintf(bpath, sizeof bpath, "%s/tables.jsonl.before-100", dir);
        make_exact_size_file(path, 65536);
        Str *orig = read_os_file(path);
        write_os_file(bpath, (const char *)orig->p, (size_t)orig->len);

        ChildRes res = run_forked(child_add_col_open, dir);
        CHECK(res.exited && res.status == 0, "keep_old 65536 exact reuse failed: %s", res.err);
        CHECK(strstr(res.err, "kept as tables.jsonl.before-100\n") != NULL,
              "same_content did not reuse identical 65536-byte backup: %s", res.err);
        rm_rf(dir);
    }

    // 3c: Same-second collisions + directory + dangling symlink + chmod 000 + spaces/unicode in dir name
    {
        char base[] = "/tmp/accept-keep3-XXXXXX";
        if (!mkdtemp(base)) exit(2);
        char dir[600];
        snprintf(dir, sizeof dir, "%s/my data \xc3\xa9", base);
        mkdir(dir, 0700);
        char path[700];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        make_exact_size_file(path, 256);

        time_t now = time(NULL);
        // Pre-populate collisions for now..now+2 so whichever second hits, collisions are exercised
        for (int dt = 0; dt <= 2; dt++) {
            char p1[768], p2[768], p3[768], p4[768];
            snprintf(p1, sizeof p1, "%s/tables.jsonl.before-%ld", dir, (long)(now + dt));
            snprintf(p2, sizeof p2, "%s/tables.jsonl.before-%ld-2", dir, (long)(now + dt));
            snprintf(p3, sizeof p3, "%s/tables.jsonl.before-%ld-3", dir, (long)(now + dt));
            snprintf(p4, sizeof p4, "%s/tables.jsonl.before-%ld-4", dir, (long)(now + dt));
            mkdir(p1, 0700); // a directory!
            if (symlink("/nonexistent/target/xyz", p2) != 0) {} // dangling symlink!
            write_os_file(p3, "other", 5);
            chmod(p3, 0000); // unreadable!
            write_os_file(p4, "different", 9);
        }

        ChildRes res = run_forked(child_add_col_open, dir);
        CHECK(res.exited && res.status == 0, "keep_old collisions+unicode failed: %s", res.err);
        CHECK(strstr(res.err, "-5\n") != NULL, "keep_old did not pick -5 suffix after 4 collisions: %s", res.err);

        // Restore perms before cleanup
        for (int dt = 0; dt <= 2; dt++) {
            char p3[768];
            snprintf(p3, sizeof p3, "%s/tables.jsonl.before-%ld-3", dir, (long)(now + dt));
            chmod(p3, 0600);
        }
        rm_rf(base);
    }

    // 3d: Relative dir "." and "" (no slash in path)
    {
        char dir[] = "/tmp/accept-keep4-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        make_exact_size_file(path, 256);
        char cwd[512];
        if (!getcwd(cwd, sizeof cwd)) exit(2);
        if (chdir(dir) != 0) exit(2);
        ChildRes res = run_forked(child_add_col_open, ".");
        if (chdir(cwd) != 0) exit(2);
        CHECK(res.exited && res.status == 0, "keep_old dir='.' failed: %s", res.err);
        CHECK(strstr(res.err, "kept as tables.jsonl.before-") != NULL, "keep_old dir='.' missing kept msg: %s", res.err);
        rm_rf(dir);
    }

    // 3e: Pre-existing .before-100 directory with non-zero tables.jsonl (and exact stat-size collision if any)
    {
        char dir[] = "/tmp/accept-keep5-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512], bdir[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        snprintf(bdir, sizeof bdir, "%s/tables.jsonl.before-100", dir);
        mkdir(bdir, 0700);
        make_exact_size_file(path, 256);
        ChildRes res = run_forked(child_add_col_open, dir);
        CHECK(res.exited && res.status == 0, "keep_old with .before-100 dir failed: %s", res.err);
        CHECK(strstr(res.err, "kept as tables.jsonl.before-100\n") == NULL,
              "same_content matched a directory as backup! err=%s", res.err);
        rm_rf(dir);
    }
}

// =========================================================================
// 4. Rollback & Hazard Tests (fail, stack overflow, non-UTF8, NaN, Inf, arena)
// =========================================================================

typedef struct HazardCfg {
    const char *dir;
    int mode; // 0=fail, 1=failStatus, 2=stack_overflow, 3=non_utf8, 4=nan, 5=inf, 6=arena_ok
} HazardCfg;

static int g_hazard_mode;
static TableDecl *g_htbl;

static void recurse_forever(int depth) {
    if (depth < 0) return;
    volatile char buf[4096];
    buf[0] = (char)depth;
    if ((u64)&buf[0] < rt_stack_limit) rt_stack_overflow();
    recurse_forever(depth + 1);
    (void)buf[0];
}

static void mig_hazard(Row row, u64 old) {
    (void)old;
    i64 id = (i64)row[0];
    table_before(g_htbl, row);
    row[1] = (u64)S("mutated");
    table_after(g_htbl, row);
    if (id < 2) return; // mutate row 1 first, fail on row 2!
    switch (g_hazard_mode) {
    case 0: failc("mid-migrate boom");
    case 1: failStatus(400, S("mid-migrate 400"));
    case 2: {
        // Test stack overflow inside a try block (try must NOT catch stack overflow!)
        TryFrame inner;
        Str *e = rt_try_enter(&inner);
        if (!e) {
            recurse_forever(0);
            rt_try_leave(&inner);
        }
        break;
    }
    case 3: {
        u8 bad[2] = {0xFF, 0xFE};
        table_before(g_htbl, row);
        row[1] = (u64)str_new(bad, 2);
        table_after(g_htbl, row);
        break;
    }
    case 4: {
        table_before(g_htbl, row);
        row[2] = float_bits(0.0 / 0.0); // NaN
        table_after(g_htbl, row);
        break;
    }
    case 5: {
        table_before(g_htbl, row);
        row[2] = float_bits(1.0 / 0.0); // +Inf
        table_after(g_htbl, row);
        break;
    }
    case 6: {
        table_before(g_htbl, row);
        row[1] = (u64)S("ok-arena");
        table_after(g_htbl, row);
        break;
    }
    case 7: {
        // Infinite loop mid-migrate (killed by parent with SIGKILL)
        for (;;) {}
    }
    }
}

static void child_hazard(void *arg) {
    HazardCfg *cfg = (HazardCfg *)arg;
    g_hazard_mode = cfg->mode;
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[3] = {
        {S("id"), S("int"), 0, S("h.zepto:1"), 0, 0, 0},
        {S("s"), S("str"), 0, S("h.zepto:1"), 0, 0, 0},
        {S("f"), S("float"), 0, S("h.zepto:1"), 0, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 3, 1 + 4 * 3);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 3; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    TableDecl tbl = {0, S("Item"), 0, S("h.zepto:1"), rowd, 3, cols, 0, 0};
    g_htbl = &tbl;
    MigrateDecl mig = {S("haz"), &tbl, 0, 0, 0, S("h1"), S("h.zepto:2"), 0, 0, 0, 0, 0, 0, mig_hazard};
    TableDecl *ts[1] = {&tbl};
    MigrateDecl *ms[1] = {&mig};
    ProgramDecl prog = {1, 1, 0, 0, ts, ms, 0, 0, 1};
    tables_init(&prog);
    if (cfg->mode == 6) rt_arena_on = true;
    data_open(str_c(cfg->dir));
    if (cfg->mode == 6) {
        if (!rt_arena_on) _exit(20);
        // Verify row survived with arena turned on and GC run (in non-ASan builds)
#if !(defined(__SANITIZE_ADDRESS__) || (defined(__has_feature) && __has_feature(address_sanitizer)))
        rt_gc();
#endif
        Row r = table_get(&tbl, 2);
        if (!r || !strEq((Str *)r[1], S("ok-arena"))) _exit(21);
    }
    data_close();
}

static void test_rollback_and_hazards(void) {
    const char *orig =
        "[\"zepto-data\", 2, {\"file\": \"0000000000000001\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"s\", \"str\"], [\"f\", \"float\"]]}, \"types\": {}, \"migrated\": []}]\n"
        "[[\"Item\", {\"id\": 1, \"s\": \"a\", \"f\": 1.0}]]\n"
        "[[\"Item\", {\"id\": 2, \"s\": \"b\", \"f\": 2.0}]]\n";
    const char *names[] = {"fail", "failStatus", "stack_overflow", "non_utf8", "nan", "inf", "arena_ok"};
    for (int mode = 0; mode <= 6; mode++) {
        // In ASan mode stack_lo/rt_stack_limit uses fake 7MB window without real guard; skip mode 2 if ASan?
        // Actually our recurse_forever explicitly checks rt_stack_limit, so check if ASan is enabled.
#if defined(__SANITIZE_ADDRESS__) || (defined(__has_feature) && __has_feature(address_sanitizer))
        if (mode == 2) continue;
#endif
        char dir[] = "/tmp/accept-haz-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        write_os_file(path, orig, strlen(orig));
        HazardCfg cfg = {dir, mode};
        ChildRes res = run_forked(child_hazard, &cfg);
        Str *after = read_os_file(path);
        if (mode < 6) {
            CHECK(res.exited && res.status == 1, "hazard %s expected exit 1, got exited=%d status=%d sig=%d err=%s",
                  names[mode], res.exited, res.status, res.sig, res.err);
            CHECK(after && strEq(after, str_c(orig)), "hazard %s MODIFIED tables.jsonl!", names[mode]);
            if (mode == 2) {
                CHECK(strstr(res.err, "failed for row 2 of `Item`: stack overflow") != NULL,
                      "stack_overflow unexpected msg: %s", res.err);
            }
        } else {
            CHECK(res.exited && res.status == 0, "arena_ok failed: status=%d sig=%d err=%s", res.status, res.sig, res.err);
        }
        rm_rf(dir);
    }

    // Infinite loop mid-migrate killed with SIGKILL -> tables.jsonl untouched, no .before-*
    {
        char dir[] = "/tmp/accept-loop-XXXXXX";
        if (!mkdtemp(dir)) exit(2);
        char path[512];
        snprintf(path, sizeof path, "%s/tables.jsonl", dir);
        write_os_file(path, orig, strlen(orig));
        fflush(stdout);
        fflush(stderr);
        pid_t pid = fork();
        if (pid == 0) {
            int dn = open("/dev/null", O_WRONLY);
            if (dn >= 0) dup2(dn, 2), close(dn);
            HazardCfg cfg = {dir, 7};
            child_hazard(&cfg);
            _exit(0);
        }
        usleep(100000); // 100ms in infinite loop after mutating row 1
        kill(pid, SIGKILL);
        int st = 0;
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        CHECK(WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL, "infinite loop migrate was killed by SIGKILL");
        Str *after = read_os_file(path);
        CHECK(after && strEq(after, str_c(orig)), "infinite loop migrate modified tables.jsonl!");
        List *nms = list_dir(str_c(dir));
        CHECK(nms->len == 1, "infinite loop migrate left extra files (count=%lld)", (long long)nms->len);
        rm_rf(dir);
    }
}

// =========================================================================
// 5. Audit Probe: Re-entrancy / global state corruption when data_open unwinds into try
// =========================================================================

static u64 failing_default(void) { failc("default function failed"); }

static void child_unwind_carry(void *arg) {
    const char *dir = (const char *)arg;
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[3] = {
        {S("id"), S("int"), 0, S("u.zepto:1"), 0, 0, 0},
        {S("a"), S("int"), 0, S("u.zepto:1"), 0, 0, 0},
        {S("b"), S("int"), 0, S("u.zepto:1"), COL_DEFAULT, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 3, 1 + 4 * 3);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 3; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    rowd->args[1 + 2 * 3 + 2] = (Desc *)(u64)failing_default;
    TableDecl tbl = {0, S("Item"), 0, S("u.zepto:1"), rowd, 3, cols, 0, 0};
    TableDecl *ts[1] = {&tbl};
    ProgramDecl prog = {1, 0, 0, 0, ts, 0, 0, 0, 1};
    tables_init(&prog);
    rt_arena_on = true;
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (!err) {
        data_open(str_c(dir));
        rt_try_leave(&f);
        _exit(10);
    }
    // Check leaked/corrupted global state after unwind!
    int bad = 0;
    if (tbl.row != rowd) bad |= 1;      // f->to->row left pointing to row_filling!
    if (rt_fail_hook != 0) bad |= 2;    // rt_fail_hook left pointing to refuse_row!
    if (!rt_arena_on) bad |= 4;         // rt_arena_on left false!
    fprintf(stderr, "UNWIND_CARRY_BITS=%d err=%.*s\n", bad, (int)err->len, (const char *)err->p);
    _exit(bad ? 20 + bad : 0);
}

static const char *g_trunc_path;
static void mig_truncate_file(Row row, u64 old) {
    (void)row;
    (void)old;
    // Truncate file to 0 so the next migrate's read_at() hits EOF and calls failf()
    int fd = open(g_trunc_path, O_WRONLY | O_TRUNC);
    if (fd >= 0) close(fd);
}
static void mig_nop_old(Row row, u64 old) { (void)row; (void)old; }

static void child_unwind_migrates(void *arg) {
    const char *dir = (const char *)arg;
    char path[512];
    snprintf(path, sizeof path, "%s/tables.jsonl", dir);
    g_trunc_path = path;
    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    ColumnDecl cols[2] = {
        {S("id"), S("int"), 0, S("u.zepto:1"), 0, 0, 0},
        {S("a"), S("int"), 0, S("u.zepto:1"), 0, 0, 0},
    };
    Desc *rowd = ac_desc_new(K_STRUCT, 2, 1 + 4 * 2);
    rowd->args[0] = (Desc *)S("Item");
    for (int i = 0; i < 2; i++) {
        rowd->args[1 + 2 * i] = (Desc *)cols[i].name;
        rowd->args[2 + 2 * i] = ac_desc_of(&ctx, read_type(cols[i].type));
    }
    Desc *oldd = ac_desc_new(K_STRUCT, 1, 1 + 4 * 1);
    oldd->args[0] = (Desc *)S("OldItem");
    oldd->args[1] = (Desc *)S("a");
    oldd->args[2] = ac_desc_of(&ctx, read_type(S("int")));
    ColumnDecl oldcols[1] = {{S("a"), S("int"), 0, S("u.zepto:2"), 0, 0, 0}};

    TableDecl tbl = {0, S("Item"), 0, S("u.zepto:1"), rowd, 2, cols, 0, 0};
    MigrateDecl m1 = {S("m1"), &tbl, 0, 0, 0, S("h1"), S("u.zepto:3"), 0, 0, 0, 0, 0, 0, mig_truncate_file};
    MigrateDecl m2 = {S("m2"), &tbl, oldd, oldcols, 1, S("h2"), S("u.zepto:4"), 0, 0, 0, 0, 0, 0, mig_nop_old};
    TableDecl *ts[1] = {&tbl};
    MigrateDecl *ms[2] = {&m1, &m2};
    ProgramDecl prog = {1, 2, 0, 0, ts, ms, 0, 0, 1};
    tables_init(&prog);
    TryFrame f;
    Str *err = rt_try_enter(&f);
    if (!err) {
        data_open(str_c(dir));
        rt_try_leave(&f);
        _exit(10);
    }
    volatile int bad = 0;
    if (tables_migrating) bad |= 1; // tables_migrating STUCK TRUE!
    if (rt_fail_hook != 0) bad |= 2;
    // Demonstrate concrete impact: because tables_migrating is stuck true, adding a duplicate unique
    // and rule-violating row now silently succeeds instead of failing with 409!
    cols[1].flags |= COL_UNIQUE;
    cols[1].check = fail_rule_always;
    Row dup = rt_alloc(16, SCAN);
    dup[1] = 42;
    TryFrame f2;
    Str *e2 = rt_try_enter(&f2);
    if (!e2) {
        table_add(&tbl, dup);
        rt_try_leave(&f2);
        bad |= 4; // constraint bypassed because tables_migrating stayed true!
    }
    fprintf(stderr, "UNWIND_MIGRATES_BITS=%d err=%.*s\n", bad, (int)err->len, (const char *)err->p);
    _exit(bad ? 30 + bad : 0);
}

static void test_reentrancy_unwind(void) {
    const char *data =
        "[\"zepto-data\", 2, {\"file\": \"0000000000000001\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"a\", \"int\"]]}, \"types\": {}, \"migrated\": []}]\n"
        "[[\"Item\", {\"id\": 1, \"a\": 42}]]\n";
    char dir1[] = "/tmp/accept-unw1-XXXXXX";
    if (!mkdtemp(dir1)) exit(2);
    char p1[512];
    snprintf(p1, sizeof p1, "%s/tables.jsonl", dir1);
    write_os_file(p1, data, strlen(data));
    ChildRes r1 = run_forked(child_unwind_carry, dir1);
    CHECK(r1.exited && r1.status == 0 && strstr(r1.err, "UNWIND_CARRY_BITS=0 ") != NULL,
          "carry_rows unwind must restore row/hook/arena (status=%d err=%s)", r1.status, r1.err);
    rm_rf(dir1);

    char dir2[] = "/tmp/accept-unw2-XXXXXX";
    if (!mkdtemp(dir2)) exit(2);
    char p2[512];
    snprintf(p2, sizeof p2, "%s/tables.jsonl", dir2);
    write_os_file(p2, data, strlen(data));
    ChildRes r2 = run_forked(child_unwind_migrates, dir2);
    CHECK(r2.exited && r2.status == 0 && strstr(r2.err, "UNWIND_MIGRATES_BITS=0 ") != NULL,
          "run_migrates unwind must clear tables_migrating/hook and reject bad add (status=%d err=%s)", r2.status, r2.err);
    rm_rf(dir2);
}

static void accept_main(void) {
    test_types_carries();
    test_types_inexact();
    test_types_01();
    test_st_empty();
    test_places_and_ids();
    test_keep_old_edges();
    test_rollback_and_hazards();
    test_reentrancy_unwind();
    printf("test_unit: %d passed, %d failed\n", n_pass, n_fail);
    fflush(stdout);
    exit_(n_fail ? 1 : 0);
}
