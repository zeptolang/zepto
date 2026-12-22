// Checks native/rt/password.c against the cases of cases.gz (stdin), makes hashes for Python to check, and measures:
//
//	harness check <cases     harness make N SEED     harness bench
#include "../password.c"
#include "../test_replay/off.h"

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

i64 rt_os;
char **rt_envp;

// --- the rest of the runtime: every block is freed after a case ---

static void *blocks[64];
static int nblocks, fail_in; // the allocation that finds no memory: 0 none, 1 the next
static jmp_buf no_memory;

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (nblocks == 64) abort();
    if (fail_in && --fail_in == 0) longjmp(no_memory, 1);
    return blocks[nblocks++] = calloc(1, size ? size : 1);
}

static void reset(void) {
    while (nblocks > 0) free(blocks[--nblocks]);
}

Str *str_buf(i64 len, u8 **p) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    *p = rt_alloc((u64)len, ATOMIC);
    s->len = len, s->p = *p;
    return s;
}

Str *str_new(const u8 *b, i64 len) {
    u8 *p;
    Str *s = str_buf(len, &p);
    memcpy(p, b, (size_t)len);
    return s;
}

_Noreturn void failc(const char *msg) {
    printf("failed: %s\n", msg);
    exit(3);
}

static Str *unhexed(const char *h) {
    u8 *q;
    Str *s = str_buf((i64)strlen(h) / 2, &q);
    if (!unhex((const u8 *)h, (i64)strlen(h), q)) abort();
    return s;
}

static u64 seed = 1;
static u64 rnd(u64 n) {
    seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
    return (seed >> 11) % n;
}

// in slices of random sizes
static void run(PwJob *j, i64 most) {
    while (!pw_step(j, (i64)rnd((u64)most))) {
    }
}

static f64 now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (f64)t.tv_sec + (f64)t.tv_nsec / 1e9;
}

static int check(void) {
    static char line[1 << 20];
    i64 n = 0, bad = 0, yes = 0, keys = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *f[6] = {0};
        int k = 0;
        line[strcspn(line, "\n")] = 0;
        for (char *p = line; p && k < 6; k++) {
            f[k] = p;
            p = strchr(p, ' ');
            if (p) *p++ = 0;
        }
        bool ok;
        if (f[0][0] == 'K' && k == 5) { // K password salt rounds key: PBKDF2 itself, any number of rounds
            PwJob *j = rt_alloc(sizeof(PwJob), ATOMIC);
            Str *salt = unhexed(f[2]), *key = unhexed(f[4]);
            start(j, unhexed(f[1]), salt->p, salt->len, atoll(f[3]));
            run(j, 300);
            u8 got[32];
            for (int i = 0; i < 32; i++) got[i] = (u8)(j->sum[i / 4] >> (24 - 8 * (i % 4)));
            ok = memcmp(got, key->p, 32) == 0;
            keys++;
        } else if (f[0][0] == 'C' && k == 4) { // C password hash 0|1, both as hex
            Str *p = unhexed(f[1]), *h = unhexed(f[2]);
            i64 want = f[3][0] == '1';
            ok = check_password_(p, h) == want;
            if (want) {
                PwJob *j = pw_begin_check(p, h);
                run(j, 50000);
                ok = ok && pw_check(j) == 1;
                yes++;
            }
        } else {
            printf("bad line\n");
            return 1;
        }
        if (!ok && bad++ < 10) printf("DIFFERENT: %s %s %s %s\n", f[0], f[1], f[2], f[3]);
        n++;
        reset();
    }
    printf("%lld cases (%lld keys, %lld right passwords), %lld different\n", (long long)n, (long long)keys, (long long)yes, (long long)bad);
    return bad != 0 || n == 0;
}

static void make(i64 n) {
    for (i64 i = 0; i < n; i++) {
        u8 *q;
        i64 len = rnd(4) == 0 ? (i64)rnd(300) : (i64)rnd(70);
        Str *p = str_buf(len, &q);
        for (i64 k = 0; k < len; k++) q[k] = (u8)rnd(256);
        Str *h;
        if (i % 2) {
            h = hash_password_(p);
        } else {
            PwJob *j = pw_begin_hash(p);
            run(j, 100000);
            h = pw_hash(j, pw_hash_room());
        }
        printf("M ");
        for (i64 k = 0; k < len; k++) printf("%02x", q[k]);
        printf(" %.*s\n", (int)h->len, h->p);
        reset();
    }
}

static void bench(void) {
    Str *p = unhexed("70617373776f726431");
    f64 best = 1e9;
    for (int i = 0; i < 20; i++) {
        f64 t = now();
        hash_password_(p);
        t = now() - t;
        if (t < best) best = t;
        reset();
        p = unhexed("70617373776f726431");
    }
    printf("%s: one hash of 600,000 rounds %.1f ms (best of 20), %.1f ns a round\n", have_fast() ? "SHA-256 instructions" : "plain", best * 1e3, best * 1e9 / ROUNDS);
    i64 slices[4] = {5000, 10000, 20000, 50000};
    for (int s = 0; s < 4; s++) {
        f64 total = 1e9, worst = 0;
        i64 turns = 0;
        for (int i = 0; i < 10; i++) {
            PwJob *j = pw_begin_hash(p);
            f64 t0 = now(), w = 0;
            i64 done = 0;
            turns = 0;
            while (!done) {
                f64 t = now();
                done = pw_step(j, slices[s]);
                t = now() - t;
                if (t > w) w = t;
                turns++;
            }
            f64 t = now() - t0;
            if (t < total) total = t, worst = w;
        }
        printf("slices of %lld rounds: %lld turns, the longest %.2f ms, together %.1f ms\n", (long long)slices[s], (long long)turns, worst * 1e3, total * 1e3);
        reset();
        p = unhexed("70617373776f726431");
    }
}

// A route catches "out of memory" of hash_password or check_password and calls it again with the same arguments: what the first
// call has left behind is no result.
static jmp_buf left;
static bool may_leave(void) { return true; }
static void leave(void) { longjmp(left, 1); }

static int caught(void) {
    static int bad, nth, hash; // static: longjmp keeps them
    static Str *known;
    static Str right;
    right = (Str){5, (const u8 *)"right"};
    Str *const p = &right;
    pw_may_leave = may_leave, pw_leave = leave;
    for (nth = 1; nth <= 5; nth++)
        for (hash = 0; hash < 2; hash++) {
            pw_run = 0;
            known = hash_password_(p);
            static PwRun r;
            r = (PwRun){0}, pw_run = &r;
            static int fail;
            for (fail = nth;; fail = 0) {
                pw_again(&r);
                if (setjmp(left)) {
                    pw_step(r.job, r.job->left);
                    int before = nblocks;
                    pw_finish(&r);
                    bad += nblocks != before; // the server would end if there were no memory
                    continue;
                }
                fail_in = fail;
                if (!setjmp(no_memory)) hash ? (void)hash_password_(p) : (void)check_password_(p, known);
                fail_in = 0;
                Str *made = hash ? hash_password_(p) : known;
                bool ok = made && check_password_(p, made);
                if (!ok) printf("%s after allocation %d has failed: %s\n", hash ? "hash_password" : "check_password", nth, made ? "refused" : "no hash");
                bad += !ok;
                break;
            }
            pw_run = 0, reset();
        }
    printf("out of memory caught: %d wrong\n", bad);
    return bad > 0;
}

int main(int argc, char **argv, char **envp) {
    rt_envp = envp;
#ifdef __APPLE__
    rt_os = 1;
#endif
    if (argc > 1 && strcmp(argv[1], "bench") == 0) return bench(), 0;
    if (argc > 1 && strcmp(argv[1], "caught") == 0) return caught();
    if (argc > 3 && strcmp(argv[1], "make") == 0) return seed = strtoull(argv[3], 0, 10) * 7919 + 1, make(atoll(argv[2])), 0;
    return check();
}
