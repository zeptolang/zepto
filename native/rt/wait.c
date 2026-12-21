// rt_wait for programs without an event loop, and the clock that goes with it (wait.h).
#include "wait.h"
#include "rt.h"
#include "sys.h"

#define LINUX (rt_os == 0)

i64 (*rt_wait_loop)(FdWait *w, i64 n, i64 ms);
Str *rt_wait_why;

i64 rt_now(void) {
    if (LINUX) {
        i64 ts[2] = {0, 0};
        sys_call(113, 0, 1, (i64)ts, 0, 0, 0, 0); // clock_gettime(CLOCK_MONOTONIC)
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
