// print's buffer (rt_out, rt_out_int, rt_out_parts in core.c) against snprintf, with the address sanitizer: parts of
// every length at every distance from the end of the buffer. Built and run by pieces.sh:    out [CASES] [SEED]
#include "../sys.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 21)
static unsigned char got[N], want[N];
static long ngot, nwant;
static long keep(long fd, const unsigned char *p, long n) {
    if (fd != 1) abort();
    if (n > 5) n = rand() % 3 ? n : 1 + rand() % n; // the kernel may take less
    if (ngot + n > N) abort();
    memcpy(got + ngot, p, (size_t)n), ngot += n;
    return n;
}
#define sys_write keep
#define main rt_main_
#include "../core.c"
#undef main
i64 rec_on; // the signal handler names them, and it is kept whether it is used or not
bool rec_fault(u64 at) { return (void)at, false; }

static u8 *wall; // texts end where the page ends: not a byte behind them is read
static i64 number(void) {
    i64 v = (i64)((u64)rand() << 42 ^ (u64)rand() << 21 ^ (u64)rand());
    v >>= rand() % 64;
    static const i64 at[] = {0, 9, 10, 99, 100, 9999999, 10000000, 99999999, 100000000, INT64_MAX, INT64_MIN};
    return rand() % 4 ? v : (i64)((u64)at[rand() % 11] + (u64)(rand() % 3 - 1));
}
int main(int argc, char **argv) {
    long cases = argc > 1 ? atol(argv[1]) : 100000, wrong = 0, parts = 0;
    srand(argc > 2 ? (unsigned)atoi(argv[2]) : 1);
    static Str texts[130];
    static i64 a[130];
    for (long c = 0; c < cases; c++) {
        ngot = nwant = 0;
        flushOut();
        ngot = 0;
        i64 fill = (i64)sizeof out_buf - rand() % 90; // so many bytes stand in the buffer already
        if (rand() % 8 == 0) fill = rand() % 100;
        u8 *b = malloc((size_t)fill);
        memset(b, 'a' + rand() % 26, (size_t)fill);
        rt_out(b, fill), memcpy(want, b, (size_t)fill), nwant = fill;
        free(b);
        i64 n = rand() % (rand() % 4 ? 6 : 130), ints = 0;
        u8 *made[130];
        for (i64 i = 0; i < n; i++, parts++) {
            made[i] = 0;
            if (i < 63 && rand() % 2) {
                a[i] = number(), ints |= (i64)1 << i;
                nwant += snprintf((char *)want + nwant, 30, "%lld", (long long)a[i]);
                continue;
            }
            i64 len = rand() % (rand() % 4 ? 20 : 300);
            if (rand() % 400 == 0) len = (i64)sizeof out_buf - 2 + rand() % 5;
            made[i] = malloc((size_t)len + 1);
            for (i64 k = 0; k < len; k++) made[i][k + 1] = (u8)(' ' + (k * 7 + c + i) % 90);
            texts[i] = (Str){len, made[i] + 1}, a[i] = (i64)&texts[i];
            memcpy(want + nwant, made[i] + 1, (size_t)len), nwant += len;
        }
        rt_out_parts(a, n, ints);
        i64 v = number();
        rt_out_int(v);
        nwant += snprintf((char *)want + nwant, 30, "%lld", (long long)v);
        flushOut();
        for (i64 i = 0; i < n; i++) free(made[i]);
        if (ngot != nwant || memcmp(got, want, (size_t)ngot)) {
            if (wrong++ < 5) printf("WRONG: case %ld, %ld bytes, %ld wanted\n", c, ngot, nwant);
        }
    }
    printf("%ld prints, %ld parts, %ld wrong\n", cases, parts, wrong);
    return wrong != 0;
}
