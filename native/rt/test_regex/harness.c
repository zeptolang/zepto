// Checks native/rt/regex.c against the answers of Go's regexp in *.gz (stdin):
//
//	P pattern program              the pattern of the next lines
//	T text 0|1                     does it match?
//	H before unit n after 0|1      the same for before + n * unit + after, and the time per byte is measured
//	B text                         the time of one match
//
// Everything is hex except the numbers. harness quiet <cases prints no times.
#include "../regex.c"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void *blocks[64];
static int nblocks;

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (nblocks == 64) abort();
    return blocks[nblocks++] = calloc(1, size ? size : 1);
}

static void reset(void) {
    while (nblocks > 0) free(blocks[--nblocks]);
}

// Texts are exact malloc blocks, so that the address sanitizer sees a read beyond them. (uni.h needs it too.)
Str *str_buf(i64 len, u8 **p) {
    Str *s = malloc(sizeof(Str));
    *p = malloc((size_t)(len ? len : 1));
    s->len = len, s->p = *p;
    return s;
}

static void drop(Str *s) {
    if (s) free((void *)s->p), free(s);
}

static int digit(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

static Str *unhex(const char *h) {
    u8 *q;
    i64 n = (i64)strlen(h) / 2;
    Str *s = str_buf(n, &q);
    for (i64 i = 0; i < n; i++) q[i] = (u8)(digit(h[2 * i]) << 4 | digit(h[2 * i + 1]));
    return s;
}

static f64 now(void) { // processor time, so that other programs on the machine do not count
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (f64)t.tv_sec + (f64)t.tv_nsec / 1e9;
}

int main(int argc, char **argv) {
    bool quiet = argc > 1 && strcmp(argv[1], "quiet") == 0;
    char *line = 0;
    size_t cap = 0;
    Str *pattern = 0, *prog = 0, *msg = unhex("78");
    i64 n = 0, bad = 0, yes = 0, patterns = 0, bytes = 0, most = 0, slow = 0;
    f64 last = 0; // nanoseconds per byte of the H line before, of the same pattern
    while (getline(&line, &cap, stdin) > 0) {
        char *f[8] = {0};
        int k = 0;
        line[strcspn(line, "\n")] = 0;
        for (char *p = line; p && k < 8; k++) {
            f[k] = p;
            p = strchr(p, ' ');
            if (p) *p++ = 0;
        }
        if (f[0][0] == 'P' && k == 3) {
            drop(pattern), drop(prog);
            pattern = unhex(f[1]), prog = unhex(f[2]);
            patterns++, bytes += prog->len, last = 0;
            if (prog->len > most) most = prog->len;
            continue;
        }
        if (f[0][0] == 'B' && k == 2) {
            Str *s = unhex(f[1]);
            f64 best = 1e9;
            i64 sum = 0;
            for (int turn = 0; turn < 5; turn++) {
                f64 t = now();
                for (int i = 0; i < 200000; i++) sum += rt_regex(prog, s), reset();
                t = now() - t;
                if (t < best) best = t;
            }
            printf("  %7.1f ns  %4lld bytes  %.*s%s\n", best / 200000 * 1e9, (long long)prog->len, (int)pattern->len, pattern->p, sum ? "" : "  (no match)");
            drop(s);
            continue;
        }
        Str *s;
        bool want;
        if (f[0][0] == 'T' && k == 3) {
            s = unhex(f[1]), want = f[2][0] == '1';
        } else if (f[0][0] == 'H' && k == 6) {
            Str *a = unhex(f[1]), *u = unhex(f[2]), *z = unhex(f[4]);
            i64 c = atoll(f[3]);
            u8 *q;
            s = str_buf(a->len + c * u->len + z->len, &q);
            memcpy(q, a->p, (size_t)a->len), q += a->len;
            for (i64 i = 0; i < c; i++) memcpy(q, u->p, (size_t)u->len), q += u->len;
            memcpy(q, z->p, (size_t)z->len);
            drop(a), drop(u), drop(z);
            want = f[5][0] == '1';
        } else {
            printf("bad line %s\n", f[0]);
            return 1;
        }
        f64 t = now();
        bool got = rt_regex(prog, s) != 0;
        t = now() - t;
        for (int i = 0; i < 2 && f[0][0] == 'H' && !quiet; i++) { // the best of three
            f64 u = now();
            rt_regex(prog, s);
            u = now() - u;
            if (u < t) t = u;
        }
        if (rule_pattern(s, prog, msg) != (got ? 0 : msg)) got = !want;
        if (got != want && bad++ < 10)
            printf("DIFFERENT: %.*s on %lld bytes \"%.*s\": %d, Go says %d\n", (int)pattern->len, pattern->p, (long long)s->len, s->len < 100 ? (int)s->len : 100, s->p, got, want);
        if (f[0][0] == 'H' && !quiet) {
            f64 per = t * 1e9 / (f64)s->len;
            bool worse = last > 0 && per > 3 * last + 1;
            printf("  %9lld bytes %8.2f ns a byte  %.*s%s\n", (long long)s->len, per, (int)(pattern->len < 60 ? pattern->len : 60), pattern->p, worse ? "  NOT LINEAR" : "");
            slow += worse, last = per;
        }
        n++, yes += want;
        drop(s), reset();
    }
    if (n) printf("%lld pairs, %lld patterns, %lld%% match, %lld different, programs of %lld bytes on average, %lld at most%s\n", (long long)n, (long long)patterns,
               (long long)(yes * 100 / n), (long long)bad, (long long)(bytes / patterns), (long long)most, slow ? ", NOT LINEAR" : "");
    drop(pattern), drop(prog), drop(msg), free(line);
    return bad != 0 || slow != 0 || patterns == 0;
}
