// rt_wait for programs without an event loop, and the clock that goes with it (wait.h).
#include "wait.h"
#include "rt.h"
#include "sys.h"

#define LINUX (rt_os == 0)

extern char **rt_envp;

i64 (*rt_wait_loop)(FdWait *w, i64 n, i64 ms);
Str *rt_wait_why;

// Linux gives every program code that reads the clock without a system call (the vDSO: a small library in memory, found
// through the values behind the environment). 0 if there is none, or if it does not look as expected.
typedef i64 (*ClockFn)(i64 id, i64 *ts);
static ClockFn vdso_clock(void) {
#if defined(__aarch64__)
    static const char name[] = "__kernel_clock_gettime";
#else
    static const char name[] = "__vdso_clock_gettime";
#endif
    char **e = rt_envp;
    if (!e) return 0;
    while (*e) e++;
    u64 at = 0;
    for (u64 *a = (u64 *)(e + 1); a[0]; a += 2)
        if (a[0] == 33) at = a[1]; // AT_SYSINFO_EHDR
    if (!at || memcmp((u8 *)at, "\177ELF\2\1", 6) != 0) return 0;
    u64 load = 0, *dyn = 0;
    bool loaded = false;
    u8 *ph = (u8 *)(at + *(u64 *)(at + 32));
    for (i64 n = *(u16 *)(at + 56); n > 0; n--, ph += *(u16 *)(at + 54)) {
        u32 type = *(u32 *)ph;
        u64 offset = *(u64 *)(ph + 8), vaddr = *(u64 *)(ph + 16);
        if (type == 1 && !loaded) load = at + offset - vaddr, loaded = true; // PT_LOAD
        if (type == 2) dyn = (u64 *)(at + offset);                           // PT_DYNAMIC
    }
    if (!loaded || !dyn) return 0;
    u8 *str = 0, *sym = 0;
    u32 *hash = 0, *gnu = 0;
    for (; dyn[0]; dyn += 2) {
        u8 *p = (u8 *)(load + dyn[1]);
        if (dyn[0] == 5) str = p;                       // DT_STRTAB
        else if (dyn[0] == 6) sym = p;                  // DT_SYMTAB
        else if (dyn[0] == 4) hash = (u32 *)p;          // DT_HASH
        else if (dyn[0] == 0x6ffffef5) gnu = (u32 *)p;  // DT_GNU_HASH
    }
    if (!str || !sym) return 0;
    u64 n = 0; // how many names there are
    if (hash) n = hash[1];
    else if (gnu) {
        u32 *bucket = gnu + 4 + 2 * (u64)gnu[2], *chain = bucket + gnu[0];
        for (u32 i = 0; i < gnu[0]; i++)
            if (bucket[i] > n) n = bucket[i];
        if (n < gnu[1]) return 0;
        while (!(chain[n - gnu[1]] & 1)) n++;
        n++;
    }
    for (u64 i = 0; i < n; i++, sym += 24) { // name, info, other, section, value, size
        const u8 *s = str + *(u32 *)sym;
        u64 same = 0; // byte by byte: behind a shorter name the memory may end
        while (same < sizeof name && s[same] == (u8)name[same]) same++;
        if (same == sizeof name && *(u16 *)(sym + 6)) return (ClockFn)(load + *(u64 *)(sym + 8));
    }
    return 0;
}

void rt_clock_linux(i64 id, i64 *ts) {
    static ClockFn fn;
    static bool looked;
    if (!looked) fn = vdso_clock(), looked = true;
    if (!fn || fn(id, ts) != 0) sys_call(113, 0, id, (i64)ts, 0, 0, 0, 0); // clock_gettime
}

i64 rt_now(void) {
    if (LINUX) {
        i64 ts[2] = {0, 0};
        rt_clock_linux(1, ts); // CLOCK_MONOTONIC
        return ts[0] * 1000000000 + ts[1];
    }
#if defined(__aarch64__)
    u64 t, f; // macOS has no system call for it; the counter can be read directly
    __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tmrs %1, cntfrq_el0" : "=r"(t), "=r"(f));
    return (i64)(t / f * 1000000000 + t % f * 1000000000 / f);
#else
    i64 tv[2] = {0, 0}, us, s = sys_darwin_pair(116, (i64)tv, 0, 0, &us);
    if (tv[0] == 0 && s != 0) tv[0] = s, tv[1] = us;
    static i64 last;
    i64 ns = tv[0] * 1000000000LL + tv[1] * 1000LL;
    if (ns < last) ns = last;
    return last = ns;
#endif
}

i64 rt_wait_poll(FdWait *w, i64 n, i64 ms) {
    struct {
        i32 fd;
        short events, revents;
    } p[WAIT_MAX]; // struct pollfd: POLLIN is 1 and POLLOUT is 4 on both systems
    if (n < 0) n = 0;
    if (n > WAIT_MAX) n = WAIT_MAX;
    if (ms < 0) ms = 0;
    if (ms > 1000000000) ms = 1000000000;
    for (i64 i = 0; i < n; i++) {
        p[i].fd = (i32)w[i].fd, p[i].revents = 0;
        p[i].events = (short)((w[i].want & WAIT_READ ? 1 : 0) | (w[i].want & WAIT_WRITE ? 4 : 0));
        w[i].ready = 0;
    }
    i64 r;
    if (LINUX) {
        i64 ts[2] = {ms / 1000, ms % 1000 * 1000000};
        r = sys_call(73, 0, (i64)p, n, (i64)ts, 0, 8, 0); // ppoll
    } else {
        r = sys_call(0, 230, (i64)p, n, ms, 0, 0, 0); // poll
    }
    if (r <= 0) return 0; // the time is over, or a signal: too early, which is allowed
    i64 k = 0;
    for (i64 i = 0; i < n; i++) {
        if (!p[i].revents) continue;
        w[i].ready = (p[i].revents & 1 ? WAIT_READ : 0) | (p[i].revents & 4 ? WAIT_WRITE : 0);
        if (p[i].revents & ~5) w[i].ready = w[i].want; // POLLERR, POLLHUP, POLLNVAL
        k++;
    }
    return k;
}

i64 rt_wait(FdWait *w, i64 n, i64 ms) { return rt_wait_loop ? rt_wait_loop(w, n, ms) : rt_wait_poll(w, n, ms); }
