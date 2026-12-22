#define _GNU_SOURCE
// The search for the clock in the vDSO (wait.c) in libraries made here: both kinds of hash table, any distance between file and
// memory, the name at any place among others, and what must not be found.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "../wait.c"

i64 rt_os;
char **rt_envp;

#if defined(__aarch64__)
#define NAME "__kernel_clock_gettime"
#else
#define NAME "__vdso_clock_gettime"
#endif
enum { NONE, SYSV = 1, GNU = 2 };
static u64 room[2048];

static void u32_at(u64 at, u32 v) { memcpy((u8 *)room + at, &v, 4); }
static void u64_at(u64 at, u64 v) { memcpy((u8 *)room + at, &v, 8); }
static u32 gnu_hash(const char *s) { u32 h = 5381; while (*s) h = h * 33 + (u8)*s++; return h; }

// A library with the names, and `extra` symbols before those that DT_GNU_HASH counts. The clock is at the value 0x700 + its place.
static void make(const char **names, i64 count, int kinds, u64 shift, u32 extra, u32 buckets) {
    memset(room, 0, sizeof room);
    memcpy(room, "\177ELF\2\1\1", 7);
    u64_at(32, 64), u32_at(52, 64 | 56u << 16), u32_at(56, 3); // three parts: a note, PT_LOAD, PT_DYNAMIC
    u32_at(64, 4);
    u32_at(120, 1), u64_at(128, 0), u64_at(136, shift);
    u32_at(176, 2), u64_at(184, 0x200), u64_at(192, shift + 0x200);
    const char *order[64];
    i64 n = 0;
    if (kinds & GNU) { // sorted by bucket
        for (u32 b = 0; b < buckets; b++)
            for (i64 i = 0; i < count; i++) if (gnu_hash(names[i]) % buckets == b) order[n++] = names[i];
    } else for (; n < count; n++) order[n] = names[n];
    u64 text = 1, first = 1 + extra;
    for (i64 i = 0; i < n; i++) {
        u64 at = 0x1000 + 24 * (first + (u64)i);
        u32_at(at, (u32)text), u32_at(at + 4, 0x12 | 7u << 16), u64_at(at + 8, shift + 0x700 + (u64)i);
        strcpy((char *)room + 0x2000 + text, order[i]), text += strlen(order[i]) + 1;
    }
    u64 d = 0x200;
#define DYN(tag, v) (u64_at(d, tag), u64_at(d + 8, v), d += 16)
    if (kinds & SYSV) DYN(4, shift + 0x3000), u32_at(0x3000, 1), u32_at(0x3004, (u32)(first + (u64)n));
    if (kinds & GNU) {
        DYN(0x6ffffef5, shift + 0x3400);
        u32_at(0x3400, buckets), u32_at(0x3404, (u32)first), u32_at(0x3408, 2), u32_at(0x340C, 6);
        for (i64 i = 0; i < n; i++) {
            u32 h = gnu_hash(order[i]), b = h % buckets, zero = 0;
            u64 chain = 0x3420 + 4 * (u64)buckets + 4 * (u64)i;
            bool last = i + 1 == n || gnu_hash(order[i + 1]) % buckets != b;
            u32_at(chain, last ? h | 1 : h & ~1u);
            if (memcmp((u8 *)room + 0x3420 + 4 * b, &zero, 4) == 0) u32_at(0x3420 + 4 * b, (u32)(first + (u64)i));
        }
    }
    DYN(5, shift + 0x2000), DYN(6, shift + 0x1000);
}

static u64 found(u64 shown_at) {
    static u64 env[8];
    env[0] = (u64) "A=b", env[1] = 0, env[2] = 6, env[3] = 4096, env[4] = shown_at ? 33 : 7, env[5] = shown_at, env[6] = 0;
    rt_envp = (char **)env;
    return (u64)vdso_clock();
}

int main(int argc, char **argv, char **envp) {
    static const char *others[] = {"__vdso_gettimeofday", "__vdso_time", "__vdso_getcpu", "__kernel_rt_sigreturn", "__kernel_clock_getres", "clock_gettime", NAME "64", "a", "LINUX_2.6"};
    i64 tried = 0, wrong = 0;
    for (int kinds = 1; kinds <= 3; kinds++)
        for (i64 others_n = 0; others_n <= 9; others_n++)
            for (i64 place = -1; place <= others_n; place++) // -1: it is not in the library
                for (u32 extra = 0; extra < 3; extra++)
                    for (u32 buckets = 1; buckets <= 5; buckets++)
                        for (int s = 0; s < 3; s++) {
                            const char *names[16];
                            i64 n = 0;
                            for (i64 i = 0; i <= others_n; i++) {
                                if (i == place) names[n++] = NAME;
                                if (i < others_n) names[n++] = others[i];
                            }
                            make(names, n, kinds, (u64[]){0, 0x10000, 0xffffffffff700000ull}[s], extra, buckets);
                            u64 got = found((u64)room);
                            if (got) {
                                u32 name;
                                memcpy(&name, (u8 *)room + 0x1000 + 24 * (1 + extra + (got - (u64)room - 0x700)), 4);
                                if (strcmp((char *)room + 0x2000 + name, NAME) != 0) got = 1;
                            }
                            tried++;
                            if (place < 0 ? got != 0 : got <= 1) wrong++, printf("kinds %d, %lld others, place %lld, extra %u, buckets %u, shift %d: %llx\n", kinds, (long long)others_n, (long long)place, extra, buckets, s, (unsigned long long)got);
                        }
    const char *one[] = {NAME};
#define NOT(what, change) do { make(one, 1, SYSV, 0, 0, 1); change; tried++; if (found((u64)room)) wrong++, puts(what); } while (0)
    make(one, 1, SYSV, 0, 0, 1);
    tried++; if (found(0)) wrong++, puts("found without a library");
    NOT("no ELF", u32_at(0, 0));
    NOT("32 bits", ((u8 *)room)[4] = 1);
    NOT("no part that is loaded", u32_at(120, 4));
    NOT("no dynamic part", u32_at(176, 4));
    NOT("no hash table", u64_at(0x200, 99));
    NOT("a name that is not defined here", u32_at(0x1000 + 24 + 4, 0x12));
    rt_envp = 0;
    tried++; if (vdso_clock()) wrong++, puts("found without an environment");
    // A name that begins like ours and ends where the memory ends (a page without rights follows)
    u8 *end = (u8 *)mmap(0, 1 << 17, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0) + (1 << 16);
    if (mprotect(end - (1 << 16), 1 << 16, PROT_READ | PROT_WRITE)) return perror("mprotect"), 1;
    const char *cut[] = {"__k"};
    make(cut, 1, SYSV, 0, 0, 1);
    memcpy((u8 *)room + 0x3803, "\0__k", 5), u64_at(0x218, 0x3803); // the names, behind all the rest
    u8 *lib = end - 0x3808;
    memcpy(lib, room, 0x3808);
    tried++; if (found((u64)lib)) wrong++, puts("found a name that is cut off");
#ifdef __linux__
    // the clock of this machine itself, between two system calls; a clock that does not exist asks the system
    rt_envp = envp, rt_os = 0;
    for (int i = 0; i < 100000; i++) {
        struct timespec a, b;
        i64 ts[2] = {0, 0};
        syscall(SYS_clock_gettime, 1, &a), rt_clock_linux(1, ts), syscall(SYS_clock_gettime, 1, &b);
        i64 t = ts[0] * 1000000000 + ts[1];
        tried++; if (t < a.tv_sec * 1000000000 + a.tv_nsec || t > b.tv_sec * 1000000000 + b.tv_nsec) wrong++, puts("the clock is wrong");
    }
    puts(vdso_clock() ? "the vDSO of this system has the clock" : "this system has no clock in a vDSO");
#endif
    printf("test_vdso: %lld libraries, %lld wrong\n", (long long)tried, (long long)wrong);
    return wrong != 0;
}
