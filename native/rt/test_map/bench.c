// The speed of map.c: nanoseconds per operation, one line per case ("name value"). bench.go prints the same
// lines for Go's map; bench.sh puts them side by side.   usage: bench [repeats=5] [part of a name]
#include "host.h"

static Desc D_int = {K_INT, 0}, D_str = {K_STR, 0};
static struct { i64 kind, n; Desc *a[2]; } D_tup;
static u64 sink;
static const char *only = "";
static int repeats = 5;

static u64 rnd_s = 1;
static u64 rnd(void) {
    u64 z = (rnd_s += 0x9e3779b97f4a7c15ull);
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull, z = (z ^ z >> 27) * 0x94d049bb133111ebull;
    return z ^ z >> 31;
}

// --- keys ---
enum { INTS, STRS, TUPS };
static Desc *desc(int t) { return t == INTS ? &D_int : t == STRS ? &D_str : (Desc *)&D_tup; }
static int scalar(int t) { return t == INTS ? ATOMIC : SCAN; }
static u64 make_key(int t, i64 i) { // a new object every time, as a program has it
    u64 x = (u64)i * 7919 + 13;
    if (t == INTS) return x;
    if (t == STRS) return (u64)rt_sprintf("user-%d", (i64)x);
    u64 *p = rt_alloc(16, ATOMIC);
    p[0] = x, p[1] = (u64)i & 7;
    return (u64)p;
}

static double t0, best[16];
static void start(void) { t0 = now(); }
static void stop(int c, i64 ops) {
    double ns = (now() - t0) * 1e9 / (double)ops;
    if (best[c] == 0 || ns < best[c]) best[c] = ns;
}

static const char *tname[] = {"int", "str", "tuple"};

static void sizes(int t, i64 n) {
    char name[64];
    snprintf(name, sizeof name, "%s/%lld", tname[t], (long long)n);
    if (!strstr(name, only)) return;
    i64 rounds = n >= 1000000 ? 1 : n >= 10000 ? 20 : 200000 / n;
    i64 q = n < 4096 ? 4096 : n; // lookups in random order
    List *keys = list_new(n, 8, scalar(t)), *hit = list_new(q, 8, scalar(t)), *miss = list_new(q, 8, scalar(t));
    for (i64 i = 0; i < n; i++) list_set(keys, i, make_key(t, i));
    for (i64 i = 0; i < q; i++) list_set(hit, i, make_key(t, (i64)(rnd() % (u64)n))), list_set(miss, i, make_key(t, n + (i64)(rnd() % (u64)n)));
    u64 *k = keys->data, *h = hit->data, *w = miss->data;
    memset(best, 0, sizeof best);
    for (int r = 0; r < repeats; r++) {
        Map *m = 0;
        start();
        for (i64 j = 0; j < rounds; j++) {
            m = map_new(desc(t), scalar(t), ATOMIC);
            for (i64 i = 0; i < n; i++) map_set(m, k[i], (u64)i);
        }
        stop(0, rounds * n);
        i64 lr = rounds * n / q + 1;
        start();
        for (i64 j = 0; j < lr; j++)
            for (i64 i = 0; i < q; i++) sink += map_getOr(m, h[i], 0);
        stop(1, lr * q);
        start();
        for (i64 j = 0; j < lr; j++)
            for (i64 i = 0; i < q; i++) sink += map_getOr(m, w[i], 1);
        stop(2, lr * q);
        start();
        for (i64 j = 0; j < lr; j++)
            for (i64 i = 0; i < q; i++) map_set(m, h[i], (u64)i);
        stop(3, lr * q);
        start();
        for (i64 j = 0; j < lr; j++)
            for (i64 i = 0; i < q; i++) map_set(m, h[i], map_getOr(m, h[i], 0) + 1);
        stop(4, lr * q);
        start();
        for (i64 j = 0; j < rounds; j++) {
            i64 c = map_len(m);
            for (i64 i = 0; (i = map_next(m, i, c)) >= 0; i++) sink += map_key(m, i) + map_val(m, i);
        }
        stop(5, rounds * n);
        start();
        for (i64 j = 0; j < rounds; j++) sink += (u64)map_len(map_copy(m));
        stop(6, rounds * n);
        double del = 0;
        for (i64 j = 0; j < rounds; j++) {
            Map *c = map_copy(m);
            double a = now();
            for (i64 i = 0; i < n; i++) map_pop(c, k[i]);
            del += now() - a;
        }
        del = del * 1e9 / (double)(rounds * n);
        if (best[7] == 0 || del < best[7]) best[7] = del;
        Map *s = 0;
        start();
        for (i64 j = 0; j < rounds; j++) {
            s = map_new(desc(t), scalar(t), ATOMIC);
            for (i64 i = 0; i < n; i++) set_add(s, k[i]);
        }
        stop(8, rounds * n);
        start();
        for (i64 j = 0; j < lr; j++)
            for (i64 i = 0; i < q; i++) sink += (u64)map_has(s, h[i]);
        stop(9, lr * q);
        start();
        for (i64 j = 0; j < rounds; j++) sink += (u64)map_len(set_intersection(s, s));
        stop(10, rounds * n);
        start();
        i64 moves = n < 100000 ? 100000 : 3 * n;
        for (i64 j = 0; j < moves; j++) { // a queue: the oldest goes, a new one comes
            map_pop(m, k[j % n]), map_set(m, k[j % n], 1);
        }
        stop(11, moves);
    }
    static const char *op[] = {"set-new", "get-hit", "get-miss", "overwrite", "count", "iterate", "copy", "delete", "set-add", "set-has", "set-and", "queue"};
    for (int c = 0; c < 12; c++) printf("%s/%s %.2f\n", name, op[c], best[c]);
    fflush(stdout);
}

static void kernel(void) { // counts() of tests/perf/p.zepto
    if (!strstr("kernel", only)) return;
    double b = 1e9;
    for (int r = 0; r < repeats; r++) {
        double a = now();
        Map *m = map_new(&D_int, ATOMIC, ATOMIC);
        for (i64 i = 0; i < 10000000; i++) {
            u64 k = (u64)(i * 7919 % 500009);
            map_set(m, k, map_getOr(m, k, 0) + 1);
        }
        sink += (u64)map_len(m);
        a = (now() - a) * 1e9 / 1e7;
        if (a < b) b = a;
    }
    printf("kernel %.2f\n", b);
    fflush(stdout);
}

static void words(i64 distinct, const char *name) { // the words of a text, each a new string
    if (!strstr(name, only)) return;
    enum { N = 1000000 };
    List *l = list_new(N, 8, SCAN);
    for (i64 i = 0; i < N; i++) {
        u64 a = rnd() % (u64)distinct, b = rnd() % (u64)distinct; // some words are more frequent
        u64 x = a < b ? a : b;
        char w[24];
        int n = 0;
        for (u64 y = x * 0x9e3779b97f4a7c15ull >> 20; n < 3 + (int)(x % 9); y = y / 26 + 7 * x) w[n++] = (char)('a' + y % 26);
        for (u64 y = x; y; y /= 26) w[n++] = (char)('a' + y % 26);
        list_set(l, i, (u64)str_new((u8 *)w, n));
    }
    double best1 = 1e9;
    u64 *w = l->data;
    for (int r = 0; r < repeats; r++) {
        double a = now();
        Map *m = map_new(&D_str, SCAN, ATOMIC);
        for (i64 i = 0; i < N; i++) map_set(m, w[i], map_getOr(m, w[i], 0) + 1);
        sink += (u64)map_len(m);
        a = (now() - a) * 1e9 / N;
        if (a < best1) best1 = a;
    }
    printf("%s %.2f\n", name, best1);
    fflush(stdout);
}

static __attribute__((noinline)) void clean_stack(void) { // no old pointers for the collector to find
    volatile u64 w[4096];
    (void)w;
    for (int i = 0; i < 4096; i++) w[i] = 0;
}

static void memory(void) { // bytes of a map per entry: what the collector's own count says before and after
    static const i64 sizes[] = {4, 16, 100, 10000, 1000000};
    u64 rt_live(void);
    for (int q = 0; q < 10; q++) {
        host_roots[0] = 0, clean_stack(), rt_live();
        i64 n = sizes[q / 2], c = n < 100000 ? 100000 / n : 1;
        List *keep = list_new(c, 8, SCAN);
        host_roots[0] = (u64)keep;
        u64 a = rt_live();
        for (i64 j = 0; j < c; j++) {
            Map *m = map_new(&D_int, ATOMIC, ATOMIC);
            list_set(keep, j, (u64)m);
            for (i64 i = 0; i < n; i++) q % 2 ? set_add(m, (u64)i) : map_set(m, (u64)i, (u64)i);
        }
        printf("bytes/%s/%lld %.1f\n", q % 2 ? "set" : "map", (long long)n, (double)(rt_live() - a) / (double)(n * c));
    }
}

int main(int argc, char **argv) {
    host_init(__builtin_frame_address(0));
    D_tup.kind = K_TUPLE, D_tup.n = 2, D_tup.a[0] = D_tup.a[1] = &D_int;
    if (argc > 1) repeats = atoi(argv[1]);
    if (argc > 2) only = argv[2];
    if (strcmp(only, "bytes") == 0) return memory(), 0;
    kernel();
    words(1000, "words-few");
    words(500000, "words-many");
    static const i64 n[] = {4, 16, 100, 10000, 1000000};
    for (int i = 0; i < 5; i++) sizes(INTS, n[i]);
    for (int i = 0; i < 5; i++) sizes(STRS, n[i]);
    for (int i = 0; i < 4; i++) sizes(TUPS, n[i]);
    return sink == 42;
}
