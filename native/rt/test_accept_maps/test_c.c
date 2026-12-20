// Independent adversarial acceptance test suite for native/rt/map.c, rt.h, desc.c.
#include "host.h"
#include <float.h>
#include <limits.h>
#include <math.h>
#include <sys/wait.h>
#include <unistd.h>

void map_weak(void);

static int failures = 0;
static const char *section = "";

static void fail_at(int line, const char *expr) {
    fprintf(stderr, "FAIL [%s] line %d: %s\n", section, line, expr);
    failures++;
}

#define EXPECT(cond) ((cond) ? (void)0 : fail_at(__LINE__, #cond))

// Mirror of the public Map header promised to table.c and map.c's full layout for inspection.
typedef struct MapView {
    i64 count;
    i64 n, cap;
    u64 *es;
    u32 *idx;
    i64 isize, used;
    Desc *kd;
    i64 kkind, vkind;
    u64 *dead;
    u32 last;
    u8 how;
    u8 pair;
} MapView;

static Desc D_int = {K_INT, 0};
static Desc D_float = {K_FLOAT, 0};
static Desc D_bool = {K_BOOL, 0};
static Desc D_str = {K_STR, 0};
static struct { i64 kind, n; Desc *args[2]; } D_ii, D_is, D_if, D_fs, D_es, D_nested_ii_i, D_nested_mix, D_map_ii, D_map_fi, D_map_si, D_map_bi, D_map_ib;
static struct { i64 kind, n; Desc *args[3]; } D_ibe;
static struct { i64 kind, n; Desc *args[5]; } D_i5;
static struct { i64 kind, n; Desc *args[1]; } D_set_i, D_set_f, D_set_b;
static Desc *D_enum;
static u64 enum_vars[32];

static void init_descs(void) {
    static struct { i64 n; Str *name; } vars[32];
    D_enum = calloc(1, sizeof(Desc) + 34 * sizeof(Desc *));
    D_enum->kind = K_ENUM;
    D_enum->n = 32;
    for (int i = 0; i < 32; i++) {
        enum_vars[i] = (u64)i;
        char buf[16];
        int len = snprintf(buf, sizeof buf, "V%d", i);
        Str *nm = calloc(1, sizeof(Str));
        char *cp = calloc(1, (size_t)len + 1);
        memcpy(cp, buf, (size_t)len);
        nm->len = len;
        nm->p = (const u8 *)cp;
        vars[i].n = 0;
        vars[i].name = nm;
        D_enum->args[1 + i] = (Desc *)&vars[i];
    }
    D_ii.kind = K_TUPLE; D_ii.n = 2; D_ii.args[0] = &D_int; D_ii.args[1] = &D_int;
    D_is.kind = K_TUPLE; D_is.n = 2; D_is.args[0] = &D_int; D_is.args[1] = &D_str;
    D_if.kind = K_TUPLE; D_if.n = 2; D_if.args[0] = &D_int; D_if.args[1] = &D_float;
    D_fs.kind = K_TUPLE; D_fs.n = 2; D_fs.args[0] = &D_float; D_fs.args[1] = &D_str;
    D_es.kind = K_TUPLE; D_es.n = 2; D_es.args[0] = D_enum; D_es.args[1] = &D_str;
    D_ibe.kind = K_TUPLE; D_ibe.n = 3; D_ibe.args[0] = &D_int; D_ibe.args[1] = &D_bool; D_ibe.args[2] = D_enum;
    D_i5.kind = K_TUPLE; D_i5.n = 5;
    for (int i = 0; i < 5; i++) D_i5.args[i] = &D_int;
    D_nested_ii_i.kind = K_TUPLE; D_nested_ii_i.n = 2; D_nested_ii_i.args[0] = (Desc *)&D_ii; D_nested_ii_i.args[1] = &D_int;
    D_nested_mix.kind = K_TUPLE; D_nested_mix.n = 2; D_nested_mix.args[0] = (Desc *)&D_fs; D_nested_mix.args[1] = (Desc *)&D_ibe;

    D_map_ii.kind = K_MAP; D_map_ii.n = 2; D_map_ii.args[0] = &D_int; D_map_ii.args[1] = &D_int;
    D_map_fi.kind = K_MAP; D_map_fi.n = 2; D_map_fi.args[0] = &D_float; D_map_fi.args[1] = &D_int;
    D_map_si.kind = K_MAP; D_map_si.n = 2; D_map_si.args[0] = &D_str; D_map_si.args[1] = &D_int;
    D_map_bi.kind = K_MAP; D_map_bi.n = 2; D_map_bi.args[0] = &D_bool; D_map_bi.args[1] = &D_int;
    D_map_ib.kind = K_MAP; D_map_ib.n = 2; D_map_ib.args[0] = &D_int; D_map_ib.args[1] = &D_bool;
    D_set_i.kind = K_SET; D_set_i.n = 1; D_set_i.args[0] = &D_int;
    D_set_f.kind = K_SET; D_set_f.n = 1; D_set_f.args[0] = &D_float;
    D_set_b.kind = K_SET; D_set_b.n = 1; D_set_b.args[0] = &D_bool;
}

static bool str_eq_c(Str *s, const char *c) {
    size_t n = strlen(c);
    return s->len == (i64)n && (n == 0 || memcmp(s->p, c, n) == 0);
}

static u64 make_tup2(u64 a, u64 b, int kind) {
    u64 *t = rt_alloc(16, kind);
    t[0] = a; t[1] = b;
    return (u64)t;
}
static u64 make_tup3(u64 a, u64 b, u64 c, int kind) {
    u64 *t = rt_alloc(24, kind);
    t[0] = a; t[1] = b; t[2] = c;
    return (u64)t;
}

// 1. Struct layout / table.c compatibility
static void test_struct_layout(void) {
    section = "struct_layout";
    EXPECT(offsetof(MapView, count) == 0);
    EXPECT(offsetof(MapView, n) == 8);
    EXPECT(offsetof(MapView, cap) == 16);
    EXPECT(offsetof(MapView, es) == 24);
    EXPECT(offsetof(MapView, idx) == 32);
    EXPECT(offsetof(MapView, isize) == 40);
    EXPECT(offsetof(MapView, used) == 48);
    EXPECT(offsetof(MapView, kd) == 56);
    EXPECT(offsetof(MapView, kkind) == 64);
    EXPECT(offsetof(MapView, vkind) == 72);
    EXPECT(offsetof(MapView, dead) == 80);
    EXPECT(offsetof(MapView, last) == 88);
    EXPECT(offsetof(MapView, how) == 92);
    EXPECT(offsetof(MapView, pair) == 93);
    EXPECT(sizeof(MapView) == 96);

    // Check actual runtime populates fields at promised offsets
    Map *m = map_new(&D_str, SCAN, ATOMIC);
    MapView *v = (MapView *)m;
    EXPECT(v->count == 0 && v->n == 0 && v->cap == 0);
    EXPECT(v->kd == &D_str && v->kkind == SCAN && v->vkind == ATOMIC);
    EXPECT(v->last == 0xffffffffu);
    for (i64 i = 0; i < 12; i++) map_set(m, (u64)rt_sprintf("k%d", i), (u64)(i * 10));
    EXPECT(v->count == 12 && v->n == 12 && v->cap >= 12);
    EXPECT(v->es != 0 && v->idx != 0 && v->isize >= 32 && v->used == 12);
    EXPECT(v->pair == 1);

    // table.c copies K_SET using map_set(to, k, 0); verify mixing map_set + set_add + set_copy + set_union + clear
    Map *s = map_new(&D_str, SCAN, ATOMIC);
    map_set(s, (u64)S("a"), 0);
    map_set(s, (u64)S("b"), 0);
    set_add(s, (u64)S("c"));
    EXPECT(map_len(s) == 3);
    EXPECT(map_has(s, (u64)S("a")) && map_has(s, (u64)S("b")) && map_has(s, (u64)S("c")));
    Map *s2 = set_copy(s);
    set_add(s2, (u64)S("d"));
    EXPECT(map_len(s) == 3 && map_len(s2) == 4);
    Map *u = set_union(s, s2);
    EXPECT(map_len(u) == 4 && eqSet(u, s2));
    map_clear(s);
    set_add(s, (u64)S("x"));
    EXPECT(map_len(s) == 1 && ((MapView *)s)->pair == 0);
}

// 2. Insertion order & all operations
static void test_order_and_ops(void) {
    section = "order_and_ops";
    Map *m = map_new(&D_int, ATOMIC, ATOMIC);
    // Insert 1..20
    for (i64 i = 1; i <= 20; i++) map_set(m, (u64)i, (u64)(i * 100));
    // Overwrite existing key: order unchanged
    map_set(m, 5, 555);
    map_set(m, 1, 111);
    map_set(m, 20, 2020);
    EXPECT(map_at(m, 5) == 555 && map_at(m, 1) == 111 && map_at(m, 20) == 2020);

    // Delete first (1), middle (10), last (20)
    EXPECT(map_pop(m, 1) == 111);
    EXPECT(map_pop(m, 10) == 1000);
    EXPECT(map_pop(m, 20) == 2020);
    EXPECT(map_len(m) == 17);
    EXPECT(map_popOr(m, 10, 999) == 999);
    EXPECT(TRY(map_pop(m, 10)) && strcmp(caught, "key 10 is not in the map") == 0);
    EXPECT(TRY(map_at(m, 1)) && strcmp(caught, "key 1 is not in the map") == 0);

    // Re-insert deleted keys: must go to end in re-insertion order
    map_set(m, 10, 1010);
    map_set(m, 1, 101);
    EXPECT(map_setdefault(m, 1, 888) == 101);
    EXPECT(map_setdefault(m, 99, 990) == 990);
    EXPECT(map_getOr(m, 99, 0) == 990);
    EXPECT(map_getOr(m, 777, 42) == 42);

    // Verify exact order: 2..9, 11..19, 10, 1, 99
    i64 expect_k[] = {2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,10,1,99};
    List *ks = map_keys(m), *vs = map_values(m), *its = mapItems(m);
    EXPECT(ks->len == 20 && vs->len == 20 && its->len == 20);
    for (i64 i = 0; i < 20; i++) {
        EXPECT((i64)list_get(ks, i) == expect_k[i]);
        u64 *pair = (u64 *)list_get(its, i);
        EXPECT((i64)pair[0] == expect_k[i] && pair[1] == list_get(vs, i));
    }

    // Copy & independence
    Map *c = map_copy(m);
    EXPECT(eqMap(m, c, &D_int));
    map_pop(c, 5);
    EXPECT(map_has(m, 5) && !map_has(c, 5) && !eqMap(m, c, &D_int));

    // Update
    Map *o = map_new(&D_int, ATOMIC, ATOMIC);
    map_set(o, 2, 222);
    map_set(o, 500, 5000);
    map_update(m, o);
    EXPECT(map_at(m, 2) == 222 && map_at(m, 500) == 5000 && map_len(m) == 21);

    // Clear & repopulate
    map_clear(m);
    EXPECT(map_len(m) == 0 && !map_has(m, 2));
    map_set(m, 7, 70);
    EXPECT(map_len(m) == 1 && map_at(m, 7) == 70);
}

// 3. Mutating size during loop
static void test_loop_mutation(void) {
    section = "loop_mutation";
    const char *want_err = "the map or set changed size during the loop (loop over a copy: list(m))";

    // Add during loop
    Map *m = map_new(&D_int, ATOMIC, ATOMIC);
    for (i64 i = 0; i < 10; i++) map_set(m, (u64)i, (u64)i);
    i64 n = map_len(m);
    i64 i = map_next(m, 0, n);
    EXPECT(i == 0);
    map_set(m, 100, 100);
    EXPECT(TRY(map_next(m, i + 1, n)) && strcmp(caught, want_err) == 0);

    // Pop during loop
    m = map_new(&D_int, ATOMIC, ATOMIC);
    for (i64 k = 0; k < 10; k++) map_set(m, (u64)k, (u64)k);
    n = map_len(m);
    i = map_next(m, 0, n);
    map_pop(m, 0);
    EXPECT(TRY(map_next(m, i + 1, n)) && strcmp(caught, want_err) == 0);

    // Clear during loop
    m = map_new(&D_int, ATOMIC, ATOMIC);
    for (i64 k = 0; k < 5; k++) map_set(m, (u64)k, (u64)k);
    n = map_len(m);
    i = map_next(m, 0, n);
    map_clear(m);
    EXPECT(TRY(map_next(m, i + 1, n)) && strcmp(caught, want_err) == 0);

    // Pop + add keeping size constant across squeeze boundary (n=15..19): matches rt.go exactly
    for (i64 sz = 15; sz <= 19; sz++) {
        m = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 k = 0; k < sz; k++) map_set(m, (u64)k, (u64)k);
        n = map_len(m);
        i64 steps = 0;
        for (i64 j = map_next(m, 0, n); j >= 0 && steps < 40; j = map_next(m, j + 1, n)) {
            u64 k = map_key(m, j);
            map_pop(m, k);
            map_set(m, k + 1000, k);
            steps++;
        }
        // Squeeze triggers at j == sz (n = 2*sz > 16, count = sz - 1 < sz), shrinking n to sz so j+1 terminates loop
        EXPECT(map_len(m) == sz && steps == sz + 1);
    }
}

// 4. Float keys: 0.0/-0.0, NaNs, inf, subnormals, tuples & sets with floats
static void test_floats(void) {
    section = "floats";
    u64 pz = float_bits(0.0);
    u64 nz = float_bits(-0.0);
    EXPECT(pz != nz);
    EXPECT(rt_hash(&D_float, pz) == rt_hash(&D_float, nz));

    // 0.0 first, then -0.0 updates value and preserves original 0.0 key
    Map *m = map_new(&D_float, ATOMIC, ATOMIC);
    map_set(m, pz, 1);
    EXPECT(map_has(m, nz) && map_at(m, nz) == 1);
    map_set(m, nz, 2);
    EXPECT(map_len(m) == 1 && map_at(m, pz) == 2 && map_key(m, 0) == pz);

    // -0.0 first, then 0.0 updates value and preserves original -0.0 key
    Map *m2 = map_new(&D_float, ATOMIC, ATOMIC);
    map_set(m2, nz, 10);
    EXPECT(map_has(m2, pz) && map_at(m2, pz) == 10);
    map_set(m2, pz, 20);
    EXPECT(map_len(m2) == 1 && map_at(m2, nz) == 20 && map_key(m2, 0) == nz);
    // eqMap treats {0.0: 20} == {-0.0: 20}
    map_set(m, pz, 20);
    EXPECT(eqMap(m, m2, &D_int) == 1);
    EXPECT(map_pop(m2, pz) == 20 && map_len(m2) == 0);

    // Multiple NaNs (canonical, negative, distinct payloads)
    u64 nan1 = float_bits((f64)NAN);
    u64 nan2 = 0xfff8000000000000ull; // -NaN
    u64 nan3 = 0x7ff8000000001234ull; // qNaN payload
    Map *mn = map_new(&D_float, ATOMIC, ATOMIC);
    map_set(mn, nan1, 1);
    map_set(mn, nan1, 2);
    map_set(mn, nan2, 3);
    map_set(mn, nan3, 4);
    EXPECT(map_len(mn) == 4);
    EXPECT(!map_has(mn, nan1) && !map_has(mn, nan2) && !map_has(mn, nan3));
    EXPECT(map_find(mn, nan1) == 0 && map_getOr(mn, nan1, 99) == 99);
    EXPECT(map_popOr(mn, nan1, 88) == 88 && map_len(mn) == 4);
    EXPECT(TRY(map_pop(mn, nan1)) && strcmp(caught, "key NaN is not in the map") == 0);
    EXPECT(eqMap(mn, mn, &D_int) == 0);
    map_update(mn, mn);
    EXPECT(map_len(mn) == 8);

    // Sets with NaN
    Map *sn = map_new(&D_float, ATOMIC, ATOMIC);
    set_add(sn, nan1);
    set_add(sn, nan2);
    EXPECT(map_len(sn) == 2 && !map_has(sn, nan1));
    EXPECT(TRY(set_remove(sn, nan1)) && strcmp(caught, "NaN is not in the set") == 0);
    set_discard(sn, nan1);
    EXPECT(map_len(sn) == 2);
    EXPECT(TRY(set_pop(sn)) && strcmp(caught, "NaN is not in the set") == 0);
    EXPECT(eqSet(sn, sn) == 0 && set_issubset(sn, sn) == 0);
    Map *sn_u = set_union(sn, sn);
    EXPECT(map_len(sn_u) == 4);
    Map *sn_i = set_intersection(sn, sn);
    EXPECT(map_len(sn_i) == 0);
    Map *sn_d = set_difference(sn, sn);
    EXPECT(map_len(sn_d) == 2);

    // +inf, -inf, subnormals
    u64 pinf = float_bits((f64)INFINITY), ninf = float_bits(-(f64)INFINITY);
    u64 sub_pos = 1ull, sub_neg = 0x8000000000000001ull;
    u64 dmin = float_bits(DBL_MIN), dmax = float_bits(DBL_MAX);
    Map *mf = map_new(&D_float, ATOMIC, ATOMIC);
    map_set(mf, pinf, 1); map_set(mf, ninf, 2);
    map_set(mf, sub_pos, 3); map_set(mf, sub_neg, 4);
    map_set(mf, dmin, 5); map_set(mf, dmax, 6);
    EXPECT(map_len(mf) == 6);
    EXPECT(map_at(mf, pinf) == 1 && map_at(mf, ninf) == 2);
    EXPECT(map_at(mf, sub_pos) == 3 && map_at(mf, sub_neg) == 4);
    EXPECT(map_at(mf, dmin) == 5 && map_at(mf, dmax) == 6);
    EXPECT(TRY(map_at(mf, float_bits(1.25))) && strcmp(caught, "key 1.25 is not in the map") == 0);
    EXPECT(TRY(map_at(mf, float_bits((f64)NAN))) && strcmp(caught, "key NaN is not in the map") == 0);
    Map *empty_f = map_new(&D_float, ATOMIC, ATOMIC);
    EXPECT(TRY(map_at(empty_f, pinf)) && strcmp(caught, "key +Inf is not in the map") == 0);
    EXPECT(TRY(map_at(empty_f, ninf)) && strcmp(caught, "key -Inf is not in the map") == 0);

    // Tuples containing -0.0 and NaN
    Map *mt = map_new((Desc *)&D_if, SCAN, ATOMIC);
    u64 t_pz = make_tup2(1, pz, ATOMIC);
    u64 t_nz = make_tup2(1, nz, ATOMIC);
    u64 t_nan = make_tup2(1, nan1, ATOMIC);
    EXPECT(rt_hash((Desc *)&D_if, t_pz) == rt_hash((Desc *)&D_if, t_nz));
    map_set(mt, t_pz, 10);
    map_set(mt, t_nz, 20);
    EXPECT(map_len(mt) == 1 && map_at(mt, t_pz) == 20);
    map_set(mt, t_nan, 30);
    map_set(mt, t_nan, 40); // same tuple pointer containing NaN must STILL insert twice
    EXPECT(map_len(mt) == 3 && !map_has(mt, t_nan));
}

// 5. Every key type
static void test_all_key_types(void) {
    section = "all_key_types";
    // int extremes
    Map *mi = map_new(&D_int, ATOMIC, ATOMIC);
    i64 ints[] = {0, -1, 1, INT64_MIN, INT64_MAX, INT64_MIN + 1, INT64_MAX - 1, 1ll << 32, -(1ll << 40)};
    for (int i = 0; i < 9; i++) map_set(mi, (u64)ints[i], (u64)(i + 1));
    EXPECT(map_len(mi) == 9);
    for (int i = 0; i < 9; i++) EXPECT(map_at(mi, (u64)ints[i]) == (u64)(i + 1));
    // Pop 0 and check 0 is absent even though dead entry holds 0
    EXPECT(map_pop(mi, 0) == 1 && !map_has(mi, 0));

    // bool keys: check map_keys esz==1, exact byte contents, middle-dead entry, sets, and list_extend under ASan!
    extern void list_extend(List *l, List *m);
    Map *mb_empty = map_new(&D_bool, ATOMIC, ATOMIC);
    List *bk_empty = map_keys(mb_empty);
    EXPECT(bk_empty->esz == 1 && bk_empty->len == 0);

    Map *mb = map_new(&D_bool, ATOMIC, ATOMIC);
    map_set(mb, 0, 45);
    map_set(mb, 1, 74);
    EXPECT(map_len(mb) == 2 && map_at(mb, 0) == 45 && map_at(mb, 1) == 74);
    List *bkeys = map_keys(mb);
    EXPECT(bkeys->esz == 1 && bkeys->len == 2);
    EXPECT(((u8 *)bkeys->data)[0] == 0 && ((u8 *)bkeys->data)[1] == 1);
    // Exercise list_extend both directions with a native [bool] (esz==1): must NOT overflow under ASan!
    List *bs10 = list_new(10, 1, ATOMIC);
    for (i64 i = 0; i < 10; i++) list_set(bs10, i, (u64)(i & 1));
    list_extend(bkeys, bs10);
    EXPECT(bkeys->len == 12 && ((u8 *)bkeys->data)[0] == 0 && ((u8 *)bkeys->data)[1] == 1 && ((u8 *)bkeys->data)[2] == 0 && ((u8 *)bkeys->data)[3] == 1);
    List *bkeys_fresh = map_keys(mb);
    list_extend(bs10, bkeys_fresh);
    EXPECT(bs10->len == 12 && ((u8 *)bs10->data)[10] == 0 && ((u8 *)bs10->data)[11] == 1);
    // Pop false (middle dead entry 0) and verify map_keys on remaining true
    EXPECT(map_pop(mb, 0) == 45);
    List *bkeys_after_pop = map_keys(mb);
    EXPECT(bkeys_after_pop->esz == 1 && bkeys_after_pop->len == 1 && ((u8 *)bkeys_after_pop->data)[0] == 1);

    // bool set keys
    Map *sb = map_new(&D_bool, ATOMIC, ATOMIC);
    set_add(sb, 0);
    set_add(sb, 1);
    List *skeys = map_keys(sb);
    EXPECT(skeys->esz == 1 && skeys->len == 2 && ((u8 *)skeys->data)[0] == 0 && ((u8 *)skeys->data)[1] == 1);
    set_remove(sb, 0);
    List *skeys2 = map_keys(sb);
    EXPECT(skeys2->esz == 1 && skeys2->len == 1 && ((u8 *)skeys2->data)[0] == 1);

    // Note: 1-arg map_values(Map *m) on deedbc6 base intentionally keeps esz==8 until merged onto big/native 2-arg map_values(m, esz)
    Map *mvb = map_new(&D_int, ATOMIC, ATOMIC);
    map_set(mvb, 1, 0);
    map_set(mvb, 2, 1);
    List *bvals = map_values(mvb);
    if (bvals->esz != 1) {
        printf("NOTE [bool_vals_pending_big_native]: 1-arg map_values({int: bool}) returns esz=%lld (needs 2-arg map_values(m, esz) on big/native merge)\n", (long long)bvals->esz);
    }

    // str keys: empty, 1..40 bytes across every alignment offset 0..7, NUL bytes, non-UTF8, long strings
    Map *ms = map_new(&D_str, SCAN, ATOMIC);
    map_set(ms, (u64)S(""), 1);
    map_set(ms, (u64)str_new((const u8 *)"\0", 1), 2);
    map_set(ms, (u64)str_new((const u8 *)"\0\0", 2), 3);
    map_set(ms, (u64)str_new((const u8 *)"a\0b", 3), 4);
    map_set(ms, (u64)str_new((const u8 *)"a\0c", 3), 5);
    map_set(ms, (u64)str_new((const u8 *)"\xff\xfe\x80\x81", 4), 6);
    EXPECT(map_len(ms) == 6);
    EXPECT(map_at(ms, (u64)S("")) == 1);
    EXPECT(map_at(ms, (u64)str_new((const u8 *)"\0", 1)) == 2);
    EXPECT(map_at(ms, (u64)str_new((const u8 *)"\0\0", 2)) == 3);
    EXPECT(map_at(ms, (u64)str_new((const u8 *)"a\0b", 3)) == 4);
    EXPECT(map_at(ms, (u64)str_new((const u8 *)"a\0c", 3)) == 5);
    EXPECT(map_at(ms, (u64)str_new((const u8 *)"\xff\xfe\x80\x81", 4)) == 6);

    // Every length 1..40 at every unaligned offset 0..7, differing in one byte at every index
    for (i64 len = 1; len <= 40; len++) {
        u8 buf[64];
        memset(buf, 0x55, sizeof buf);
        for (i64 i = 0; i < len; i++) buf[i] = (u8)(i * 7 + 1);
        Str *base = str_new(buf, len);
        Map *ml = map_new(&D_str, SCAN, ATOMIC);
        map_set(ml, (u64)base, (u64)len);
        for (i64 off = 0; off < 8; off++) {
            u8 room[80];
            memset(room, 0xaa, sizeof room);
            memcpy(room + off, buf, (size_t)len);
            Str *whole = str_new(room, 80);
            Str *sub = rt_alloc(sizeof(Str), SCAN);
            sub->len = len; sub->p = whole->p + off;
            EXPECT(map_has(ml, (u64)sub) && map_at(ml, (u64)sub) == (u64)len);
        }
        // Flip every byte one by one: must NOT match
        for (i64 pos = 0; pos < len; pos++) {
            buf[pos] ^= 0x01;
            Str *diff = str_new(buf, len);
            EXPECT(!map_has(ml, (u64)diff));
            buf[pos] ^= 0x01;
        }
    }

    // Long string (8192 bytes) differing only at start, middle, or end
    u8 big1[8192], big2[8192];
    for (int i = 0; i < 8192; i++) big1[i] = (u8)(i * 31);
    memcpy(big2, big1, 8192);
    Map *mlong = map_new(&D_str, SCAN, ATOMIC);
    map_set(mlong, (u64)str_new(big1, 8192), 1);
    EXPECT(map_has(mlong, (u64)str_new(big2, 8192)));
    int check_pos[] = {0, 1, 7, 8, 15, 16, 4096, 8175, 8176, 8184, 8191};
    for (int k = 0; k < 11; k++) {
        big2[check_pos[k]] ^= 0x80;
        EXPECT(!map_has(mlong, (u64)str_new(big2, 8192)));
        big2[check_pos[k]] ^= 0x80;
    }

    // Payloadless enums
    Map *me = map_new(D_enum, SCAN, ATOMIC);
    for (int i = 0; i < 32; i++) map_set(me, (u64)&enum_vars[i], (u64)(i + 100));
    EXPECT(map_len(me) == 32);
    for (int i = 0; i < 32; i++) EXPECT(map_at(me, (u64)&enum_vars[i]) == (u64)(i + 100));

    // Tuple of words: (int, bool, enum) and 5-tuple of ints
    Map *mw3 = map_new((Desc *)&D_ibe, SCAN, ATOMIC);
    EXPECT(((MapView *)mw3)->how == 2); // WORDS
    for (i64 i = 0; i < 40; i++) {
        u64 t = make_tup3((u64)(i - 10), (u64)(i & 1), (u64)&enum_vars[i % 8], SCAN);
        map_set(mw3, t, (u64)(i * 3));
    }
    EXPECT(map_len(mw3) == 40);
    for (i64 i = 0; i < 40; i++) {
        u64 t = make_tup3((u64)(i - 10), (u64)(i & 1), (u64)&enum_vars[i % 8], SCAN);
        EXPECT(map_at(mw3, t) == (u64)(i * 3));
    }

    Map *mw5 = map_new((Desc *)&D_i5, SCAN, ATOMIC);
    EXPECT(((MapView *)mw5)->how == 2); // WORDS
    for (i64 i = 0; i < 30; i++) {
        u64 *t = rt_alloc(40, ATOMIC);
        for (int j = 0; j < 5; j++) t[j] = (u64)(i * 10 + j);
        map_set(mw5, (u64)t, (u64)i);
    }
    for (i64 i = 0; i < 30; i++) {
        u64 *t = rt_alloc(40, ATOMIC);
        for (int j = 0; j < 5; j++) t[j] = (u64)(i * 10 + j);
        EXPECT(map_at(mw5, (u64)t) == (u64)i);
    }

    // Nested tuple of word tuples: ((int, int), int) -> MUST be OTHER (3), not WORDS!
    Map *mnest = map_new((Desc *)&D_nested_ii_i, SCAN, ATOMIC);
    EXPECT(((MapView *)mnest)->how == 3); // OTHER
    for (i64 i = 0; i < 20; i++) {
        u64 inner = make_tup2((u64)i, (u64)(i * 2), ATOMIC);
        u64 outer = make_tup2(inner, (u64)(i * 3), SCAN);
        map_set(mnest, outer, (u64)(i + 1));
    }
    for (i64 i = 0; i < 20; i++) {
        u64 inner = make_tup2((u64)i, (u64)(i * 2), ATOMIC);
        u64 outer = make_tup2(inner, (u64)(i * 3), SCAN);
        EXPECT(map_at(mnest, outer) == (u64)(i + 1));
    }

    // Deeply nested mixed tuple: ((float, str), (int, bool, enum))
    Map *mmix = map_new((Desc *)&D_nested_mix, SCAN, ATOMIC);
    EXPECT(((MapView *)mmix)->how == 3); // OTHER
    u64 k1 = make_tup2(make_tup2(float_bits(0.0), (u64)S("hi"), SCAN), make_tup3(7, 1, (u64)&enum_vars[3], SCAN), SCAN);
    u64 k2 = make_tup2(make_tup2(float_bits(-0.0), (u64)str_c("hi"), SCAN), make_tup3(7, 1, (u64)&enum_vars[3], SCAN), SCAN);
    map_set(mmix, k1, 42);
    EXPECT(map_has(mmix, k2) && map_at(mmix, k2) == 42);
    map_set(mmix, k2, 99);
    EXPECT(map_len(mmix) == 1 && map_at(mmix, k1) == 99);
}

// 6. Sets
static void test_sets(void) {
    section = "sets";
    Map *a = map_new(&D_int, ATOMIC, ATOMIC);
    Map *b = map_new(&D_int, ATOMIC, ATOMIC);
    EXPECT(str_eq_c(rt_show((Desc *)&D_set_i, (u64)a), "set()"));
    EXPECT(TRY(set_pop(a)) && strcmp(caught, "pop from an empty set") == 0);
    for (i64 i = 0; i < 20; i++) set_add(a, (u64)i);
    for (i64 i = 10; i < 30; i++) set_add(b, (u64)i);
    Map *u = set_union(a, b);
    Map *inter = set_intersection(a, b);
    Map *diff = set_difference(a, b);
    Map *sym = set_symmetric(a, b);
    EXPECT(map_len(u) == 30 && map_len(inter) == 10 && map_len(diff) == 10 && map_len(sym) == 20);
    EXPECT(set_issubset(inter, a) && set_issubset(inter, b));
    EXPECT(set_issuperset(u, a) && set_issuperset(u, b));
    EXPECT(!set_issubset(a, b) && !eqSet(a, b));
    // Verify order of symmetric difference: 0..9 then 20..29
    List *sk = map_keys(sym);
    for (i64 i = 0; i < 10; i++) EXPECT((i64)list_get(sk, i) == i);
    for (i64 i = 0; i < 10; i++) EXPECT((i64)list_get(sk, 10 + i) == 20 + i);
    // Clear -> repopulate
    map_clear(a);
    EXPECT(map_len(a) == 0 && str_eq_c(rt_show((Desc *)&D_set_i, (u64)a), "set()"));
    for (i64 i = 0; i < 15; i++) set_add(a, (u64)(i * 2));
    EXPECT(map_len(a) == 15 && set_pop(a) == 0 && map_len(a) == 14);
}

// 7. Boundary sizes & LIFO shrink->reindex crash test (in forked child to detect SIGSEGV)
static void test_boundaries_and_lifo(void) {
    section = "boundaries";
    i64 sizes[] = {0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129};
    for (size_t s = 0; s < sizeof(sizes) / sizeof(sizes[0]); s++) {
        i64 n = sizes[s];
        Map *m = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 i = 0; i < n; i++) map_set(m, (u64)(i + 1), (u64)(i * 10));
        EXPECT(map_len(m) == n);
        for (i64 i = 0; i < n; i++) EXPECT(map_at(m, (u64)(i + 1)) == (u64)(i * 10));
        for (i64 i = 0; i < n; i += 2) EXPECT(map_pop(m, (u64)(i + 1)) == (u64)(i * 10));
        EXPECT(map_len(m) == n / 2);
        Map *c = map_copy(m);
        EXPECT(eqMap(m, c, &D_int));
        for (i64 i = 0; i < n; i += 2) map_set(m, (u64)(i + 1), (u64)(i * 20));
        EXPECT(map_len(m) == n);
    }

    // Small -> indexed -> squeeze back to small -> grow again
    Map *ms = map_new(&D_int, ATOMIC, ATOMIC);
    for (i64 i = 0; i < 17; i++) map_set(ms, (u64)i, (u64)i);
    for (i64 i = 0; i < 10; i++) map_pop(ms, (u64)i); // triggers squeeze at count=7 < 17/2 -> isize becomes 0!
    EXPECT(map_len(ms) == 7 && ((MapView *)ms)->isize == 0);
    for (i64 i = 100; i < 110; i++) map_set(ms, (u64)i, (u64)i);
    EXPECT(map_len(ms) == 17 && ((MapView *)ms)->isize >= 32);

    // Check map_clear resets m->last to NONE across map_find, map_getOr, map_at, eqMap, and indexed+dead maps
    Map *mc = map_new(&D_int, ATOMIC, ATOMIC);
    map_set(mc, 1, 10);
    EXPECT(map_find(mc, 1) != 0 && ((MapView *)mc)->last == 0);
    map_clear(mc);
    EXPECT(((MapView *)mc)->last == 0xffffffffu && ((MapView *)mc)->isize == 0 && ((MapView *)mc)->dead == 0);
    // Re-populate after clear, trigger map_getOr + indexed + dead, clear again
    for (i64 i = 0; i < 12; i++) map_set(mc, (u64)i, (u64)(i * 10));
    map_pop(mc, 0);
    EXPECT(map_getOr(mc, 5, 999) == 50 && ((MapView *)mc)->last == 5);
    map_clear(mc);
    EXPECT(((MapView *)mc)->last == 0xffffffffu && map_len(mc) == 0);
    map_set(mc, 99, 1);
    map_set(mc, 99, 2);
    map_set(mc, 100, 3);
    EXPECT(map_len(mc) == 2 && map_at(mc, 99) == 2 && map_at(mc, 100) == 3);
    // eqMap updates b->last; map_clear must reset it too
    Map *mc2 = map_copy(mc);
    EXPECT(eqMap(mc, mc2, &D_int) == 1 && ((MapView *)mc2)->last < 2);
    map_clear(mc2);
    EXPECT(((MapView *)mc2)->last == 0xffffffffu);
    // Small-map SWAR: dead entries interleaved with live entries (tag byte 0x00 next to live tags)
    Map *sw = map_new(&D_str, SCAN, ATOMIC);
    for (i64 i = 0; i < 8; i++) map_set(sw, (u64)rt_sprintf("s%d", i), (u64)(i + 1));
    for (i64 i = 0; i < 7; i += 2) map_pop(sw, (u64)rt_sprintf("s%d", i)); // dead at 0, 2, 4, 6; live at 1, 3, 5, 7
    EXPECT(((MapView *)sw)->isize == 0 && map_len(sw) == 4);
    for (i64 i = 0; i < 8; i++) {
        Str *k = rt_sprintf("s%d", i);
        EXPECT(map_has(sw, (u64)k) == (i & 1));
    }
    // Check key_text on tuple with empty string (desc.c Buf)
    Map *mt0 = map_new((Desc *)&D_is, SCAN, ATOMIC);
    u64 kt0 = make_tup2(0, (u64)S(""), SCAN);
    EXPECT(TRY(map_at(mt0, kt0)) && strcmp(caught, "key {0 } is not in the map") == 0);

    // CRITICAL: LIFO shrink from indexed (>=9) to < SMALL (0..7), then tombstone churn -> reindex -> small mode!
    section = "lifo_reindex_crash";
    int cases[][3] = {
        {9, 0, 0},  // grow 9, pop LIFO to 0, map
        {9, 7, 0},  // grow 9, pop LIFO to 7, map
        {17, 3, 0}, // grow 17, pop LIFO to 3, map
        {9, 0, 1},  // grow 9, pop LIFO to 0, set
        {9, 6, 2},  // grow 9, pop 0 (dead!=0), pop 8,7 -> n=7, churn
        {9, 7, 3},  // grow 9, pop 0..6 (all 7 dead, dead[0]==0x7f), pop 8,7 -> n=7, count=0, churn
    };
    for (size_t ci = 0; ci < sizeof(cases) / sizeof(cases[0]); ci++) {
        int grow_to = cases[ci][0], shrink_to = cases[ci][1], mode = cases[ci][2];
        fflush(stdout);
        fflush(stderr);
        pid_t pid = fork();
        if (pid == 0) {
            Map *m = map_new(&D_int, ATOMIC, ATOMIC);
            for (i64 i = 0; i < grow_to; i++) {
                if (mode == 1) set_add(m, (u64)i);
                else map_set(m, (u64)i, (u64)i);
            }
            if (mode == 2) map_pop(m, 0);
            if (mode == 3) {
                for (i64 i = 0; i < 7; i++) map_pop(m, (u64)i);
            }
            for (i64 i = grow_to - 1; i >= shrink_to; i--) {
                if (mode == 2 && i == 0) continue;
                if (mode == 3 && i < 7) continue;
                if (mode == 1) set_remove(m, (u64)i);
                else map_pop(m, (u64)i);
            }
            for (i64 i = 0; i < 200; i++) {
                if (mode == 1) {
                    set_add(m, (u64)(10000 + i));
                    if (!map_has(m, (u64)(10000 + i))) _exit(2);
                    set_remove(m, (u64)(10000 + i));
                } else {
                    map_set(m, (u64)(10000 + i), (u64)(i + 1));
                    if (map_at(m, (u64)(10000 + i)) != (u64)(i + 1)) _exit(2);
                    map_pop(m, (u64)(10000 + i));
                }
            }
            // Grow back past SMALL and verify surviving entries + new entries
            for (i64 i = 0; i < 15; i++) {
                if (mode == 1) set_add(m, (u64)(20000 + i));
                else map_set(m, (u64)(20000 + i), (u64)(i + 100));
            }
            for (i64 i = 0; i < 15; i++) {
                if (mode == 1) { if (!map_has(m, (u64)(20000 + i))) _exit(3); }
                else { if (map_at(m, (u64)(20000 + i)) != (u64)(i + 100)) _exit(3); }
            }
            _exit(0);
        }
        int status = 0;
        waitpid(pid, &status, 0);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            fprintf(stderr, "FAIL [lifo_reindex_crash] case %zu (grow=%d, shrink=%d, mode=%d): child crashed (sig=%d, exit=%d)\n",
                    ci, grow_to, shrink_to, mode, WIFSIGNALED(status) ? WTERMSIG(status) : 0,
                    WIFEXITED(status) ? WEXITSTATUS(status) : -1);
            failures++;
        }
    }

    // In-process adversarial test: {str: int} & {str} LIFO shrink with middle dead entries + multi-cycle small<->indexed oscillation
    // (Using pointer keys so any dead-slot dereference after reindex->small mode immediately faults under ASan!)
    Map *ms_dead = map_new(&D_str, SCAN, ATOMIC);
    for (int round = 0; round < 6; round++) {
        for (i64 i = 0; i < 10; i++) map_set(ms_dead, (u64)rt_sprintf("r%d_k%d", round, i), (u64)(round * 100 + i));
        // Pop middle entries (0, 2, 4) creating dead bitmap, then tail-pop 9, 8, 7 so n=7 < SMALL while isize>=32
        map_pop(ms_dead, (u64)rt_sprintf("r%d_k0", round));
        map_pop(ms_dead, (u64)rt_sprintf("r%d_k2", round));
        map_pop(ms_dead, (u64)rt_sprintf("r%d_k4", round));
        for (i64 i = 9; i >= 7; i--) map_pop(ms_dead, (u64)rt_sprintf("r%d_k%d", round, i));
        // Churn 60 unique string keys (forces indexed->small transition when used hits isize/2!)
        for (i64 i = 0; i < 60; i++) {
            Str *ck = rt_sprintf("churn_%d_%d", round, i);
            map_set(ms_dead, (u64)ck, (u64)(i + 1));
            EXPECT(map_at(ms_dead, (u64)ck) == (u64)(i + 1));
            // Verify dead keys stay absent and live keys stay intact
            EXPECT(!map_has(ms_dead, (u64)rt_sprintf("r%d_k0", round)));
            EXPECT(map_at(ms_dead, (u64)rt_sprintf("r%d_k1", round)) == (u64)(round * 100 + 1));
            EXPECT(map_at(ms_dead, (u64)rt_sprintf("r%d_k5", round)) == (u64)(round * 100 + 5));
            EXPECT(map_pop(ms_dead, (u64)ck) == (u64)(i + 1));
        }
        // Copy while dead != NULL and potentially small mode, then clear for next round
        Map *cp = map_copy(ms_dead);
        EXPECT(eqMap(ms_dead, cp, &D_int) && map_len(cp) == map_len(ms_dead));
        map_clear(ms_dead);
        EXPECT(((MapView *)ms_dead)->last == 0xffffffffu);
    }

    // Same for {str} set with middle dead entries + LIFO shrink + churn
    Map *ss_dead = map_new(&D_str, SCAN, ATOMIC);
    for (i64 i = 0; i < 9; i++) set_add(ss_dead, (u64)rt_sprintf("sk%d", i));
    set_remove(ss_dead, (u64)S("sk1"));
    set_remove(ss_dead, (u64)S("sk3"));
    set_remove(ss_dead, (u64)S("sk8"));
    set_remove(ss_dead, (u64)S("sk7")); // n=7 < SMALL, dead={1,3}, isize=32
    for (i64 i = 0; i < 80; i++) {
        Str *ck = rt_sprintf("sc%d", i);
        set_add(ss_dead, (u64)ck);
        EXPECT(map_has(ss_dead, (u64)ck) && !map_has(ss_dead, (u64)S("sk1")) && map_has(ss_dead, (u64)S("sk2")));
        set_remove(ss_dead, (u64)ck);
    }
    EXPECT(map_len(ss_dead) == 5 && map_has(ss_dead, (u64)S("sk0")) && map_has(ss_dead, (u64)S("sk6")));
}

// 8. Hostile keys: power-of-2 strides & FIFO tombstone churn memory plateau
static void test_hostile_and_churn(bool weak_mode) {
    section = "hostile_and_churn";
    if (!weak_mode) {
        // Power-of-2 strided keys: i << 20, i << 32, i << 48
        int shifts[] = {20, 32, 48};
        for (int si = 0; si < 3; si++) {
            Map *m = map_new(&D_int, ATOMIC, ATOMIC);
            double t0 = now_sec();
            for (i64 i = 0; i < 20000; i++) map_set(m, (u64)i << shifts[si], (u64)i);
            for (i64 i = 0; i < 20000; i++) EXPECT(map_at(m, (u64)i << shifts[si]) == (u64)i);
            double dt = now_sec() - t0;
            EXPECT(dt < 2.0);
        }
    }

    // FIFO queue churn: 100k ops at steady size 20 (or 5k in weak mode)
    i64 iters = weak_mode ? 2000 : 100000;
    Map *q = map_new(&D_int, ATOMIC, ATOMIC);
    double t0 = now_sec();
    for (i64 i = 0; i < iters; i++) {
        map_set(q, (u64)i, (u64)(i * 3));
        if (map_len(q) > 20) EXPECT(map_pop(q, (u64)(i - 20)) == (u64)((i - 20) * 3));
    }
    double dt = now_sec() - t0;
    MapView *v = (MapView *)q;
    EXPECT(v->count == 20 && v->n <= 64 && v->cap <= 128 && v->isize <= 256);
    EXPECT(dt < 5.0);
}

// 9. Forced aggressive GC stress (real gc.c)
static void test_gc_stress(void) {
    section = "gc_stress";
#ifndef PLAIN_ALLOC
    // Phase 1: GC on EVERY SINGLE ALLOCATION across growth, rehash, squeeze, copy, update, items, sets!
    rt_gc_set_freq(1);
    Map *mt = map_new((Desc *)&D_is, SCAN, SCAN);
    host_roots[0] = (u64)mt;
    for (i64 i = 0; i < 60; i++) {
        u64 k = make_tup2((u64)i, (u64)rt_sprintf("tk_%d", i), SCAN);
        Str *v = rt_sprintf("tv_%d", i * 11);
        map_set(mt, k, (u64)v);
        if (i >= 20 && i % 2 == 0) {
            u64 oldk = make_tup2((u64)(i - 20), (u64)rt_sprintf("tk_%d", i - 20), SCAN);
            map_pop(mt, oldk);
        }
    }
    Map *mt2 = map_copy(mt);
    host_roots[1] = (u64)mt2;
    EXPECT(eqMap(mt, mt2, &D_str));
    map_update(mt2, mt);
    List *its0 = mapItems(mt2);
    EXPECT(its0->len == map_len(mt2));
    // Sets with string keys under GC every allocation
    Map *s1 = map_new(&D_str, SCAN, ATOMIC);
    Map *s2 = map_new(&D_str, SCAN, ATOMIC);
    host_roots[2] = (u64)s1; host_roots[3] = (u64)s2;
    for (i64 i = 0; i < 30; i++) {
        set_add(s1, (u64)rt_sprintf("elem_%d", i));
        set_add(s2, (u64)rt_sprintf("elem_%d", i + 15));
    }
    Map *su = set_union(s1, s2);
    Map *si = set_intersection(s1, s2);
    Map *sd = set_difference(s1, s2);
    Map *ss = set_symmetric(s1, s2);
    EXPECT(map_len(su) == 45 && map_len(si) == 15 && map_len(sd) == 15 && map_len(ss) == 30);
    host_roots[1] = host_roots[2] = host_roots[3] = 0;

    // Phase 2: larger churn with GC every 8 allocations
    rt_gc_set_freq(8);
    Map *m = map_new(&D_str, SCAN, SCAN);
    host_roots[0] = (u64)m;
    for (i64 i = 0; i < 400; i++) {
        Str *k = rt_sprintf("key_%d_padding_for_gc", i);
        Str *val = rt_sprintf("val_%d_payload_for_gc", i * 7);
        map_set(m, (u64)k, (u64)val);
        if (i >= 50 && i % 2 == 0) {
            Str *oldk = rt_sprintf("key_%d_padding_for_gc", i - 50);
            map_pop(m, (u64)oldk);
        }
        if (i % 73 == 0) {
            Map *cp = map_copy(m);
            EXPECT(eqMap(m, cp, &D_str));
            List *its = mapItems(m);
            EXPECT(its->len == map_len(m));
        }
    }
    // Verify all surviving entries intact
    i64 n = map_len(m), seen = 0;
    for (i64 j = map_next(m, 0, n); j >= 0; j = map_next(m, j + 1, n)) {
        Str *k = (Str *)map_key(m, j);
        Str *val = (Str *)map_val(m, j);
        EXPECT(k->len > 10 && memcmp(k->p, "key_", 4) == 0);
        EXPECT(val->len > 10 && memcmp(val->p, "val_", 4) == 0);
        seen++;
    }
    EXPECT(seen == n);
    u64 gc_runs = rt_gc_count();
    EXPECT(gc_runs > 500);

    // Verify memory drops after clear
    rt_gc_set_freq(0);
    map_clear(m);
    host_roots[0] = 0;
    u64 live_after = rt_live();
    EXPECT(live_after < 65536);
    printf("gc_stress: ok (%llu forced collections, live after clear = %llu bytes)\n",
           (unsigned long long)gc_runs, (unsigned long long)live_after);
#endif
}

int main(int argc, char **argv) {
    host_init(__builtin_frame_address(0));
    init_descs();
    if (argc > 1 && strcmp(argv[1], "seed") == 0) {
        printf("%016llx\n", (unsigned long long)rt_hash(&D_int, 1));
        return 0;
    }
    bool weak_mode = argc > 1 && strcmp(argv[1], "weak") == 0;
    if (weak_mode) map_weak();

    test_struct_layout();
    test_order_and_ops();
    test_loop_mutation();
    test_floats();
    test_all_key_types();
    test_sets();
    test_boundaries_and_lifo();
    test_hostile_and_churn(weak_mode);
    if (!weak_mode) test_gc_stress();

    if (failures == 0) {
        printf("ACCEPT_C OK (%s)\n", weak_mode ? "weak" : "normal");
        return 0;
    }
    printf("ACCEPT_C FAILED: %d failures\n", failures);
    return 1;
}
