// Instructions of single operations on the trees alone (macOS counts them): trees_cost [ROWS=100000]
//   cc -std=gnu11 -O2 -D_FORTIFY_SOURCE=0 -DZEPTO_RT_VISIBLE -I native/rt -o build/trees-cost tests/workers/c/trees_cost.c native/rt/trees.c
#include <libproc.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include "trees.h"

static void *take(Space *s, u64 size) { (void)s; return malloc(size); }
static void drop(Space *s, const void *n) { (void)s; free((void *)n); }
static bool ready(Space *s, i64 n) { (void)s; (void)n; return true; }
static u64 spent(void) { struct rusage_info_v4 r; proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r); return r.ri_instructions; }
static u64 mix(u64 x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ull; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; return x ^ x >> 32; }
#define COST(what, n, ...) do { u64 a_ = spent(); for (i64 i = 0; i < (n); i++) { __VA_ARGS__; } printf("%-44s %7.1f\n", what, (double)(spent() - a_) / (double)(n)); } while (0)

int main(int argc, char **argv) {
    i64 rows = argc > 1 ? atoll(argv[1]) : 100000, sum = 0;
    static u64 row[4] = {1, 2, 3, 4};
    Space s = {0, 1, 0, take, drop, ready};
    ById ids = {0}; ByVal one = 0, ten = 0, five = 0;
    printf("%lld rows, instructions\n", (long long)rows);
    COST("ids: add", rows, byid_set(&s, &ids, i + 1, row));
    COST("ids: get", rows, sum += byid_get(&ids, 1 + (i64)(mix((u64)i) % (u64)rows)) != 0);
    COST("a value for each row: add in order", rows, i64 o; byval_add(&s, &one, mix((u64)i), i + 1, &o));
    COST("a value for each row: find", rows, Found f = byval_find(one, mix((u64)i)); sum += f.n + f.first);
    COST("a value for each row: cut and add again", rows, i64 o; i64 r = (i64)(mix((u64)i) % (u64)rows); byval_cut(&s, &one, mix((u64)r), r + 1); byval_add(&s, &one, mix((u64)r), r + 1, &o));
    COST("ten rows for each value: add in order", rows, i64 o; byval_add(&s, &ten, mix((u64)(i) % (u64)(rows / 10 + 1)), i + 1, &o));
    COST("ten rows for each value: find", rows, Found f = byval_find(ten, mix((u64)(i) % (u64)(rows / 10 + 1))); sum += f.n + f.first);
    COST("ten rows for each value: cut and add again", rows, i64 o; i64 r = (i64)(mix((u64)i) % (u64)rows); byval_cut(&s, &ten, mix((u64)(r) % (u64)(rows / 10 + 1)), r + 1); byval_add(&s, &ten, mix((u64)(r) % (u64)(rows / 10 + 1)), r + 1, &o));
    COST("five values: add in order", rows, i64 o; byval_add(&s, &five, mix((u64)(i) % 5), i + 1, &o));
    COST("five values: find", rows, Found f = byval_find(five, mix((u64)(i) % 5)); sum += f.n + f.first);
    COST("five values: cut and add again", rows, i64 o; i64 r = (i64)(mix((u64)i) % (u64)rows); byval_cut(&s, &five, mix((u64)(r) % 5), r + 1); byval_add(&s, &five, mix((u64)(r) % 5), r + 1, &o));
    printf("%lld\n", (long long)sum % 2);
}
