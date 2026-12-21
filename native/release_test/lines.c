// The two functions of core.c that write the lines "    at file:line in fn", for the table of the release build
// (native/lllines.go): an entry holds for all addresses up to the next one, and code that was inlined has several
// entries for one address, the innermost function first. rt.sh puts them in place of those of core.c.

// places finds the entries for the return address lr: the call is the instruction before it.
static const u32 *places(u64 lr, i64 *count) {
    *count = 0;
    if (!prog.lines || lr <= (u64)prog.text || lr - (u64)prog.text > 0xffffffffu) return 0;
    u64 n = *(u64 *)prog.lines, at = lr - (u64)prog.text - 1, lo = 0, hi = n;
    const u32 *es = (const u32 *)(prog.lines + 8);
    while (lo < hi) { // the first entry after at
        u64 m = (lo + hi) / 2;
        if (es[4 * m] <= at) lo = m + 1;
        else hi = m;
    }
    if (lo == 0) return 0;
    u64 first = lo - 1;
    while (first > 0 && es[4 * (first - 1)] == es[4 * first]) first--;
    if (es[4 * first + 1] == 0) return 0;
    *count = lo - first;
    return es + 4 * first;
}

static Str *trace(bool names, u64 *stop) {
    Buf b = {0};
    if (!prog.lines) return buf_done(&b);
    const char *strs = (const char *)(prog.lines + 8) + 16 * *(u64 *)prog.lines;
    u64 *fp = __builtin_frame_address(0);
    for (int shown = 0, steps = 0; shown < 8 && steps < 100000; steps++) {
        if ((u8 *)fp < rt_stack_lo + (1u << 16) || (u8 *)fp >= rt_stack_hi || ((u64)fp & 15) || (stop && fp >= stop)) break;
        i64 k;
        const u32 *e = places(fp[1], &k);
        for (; k > 0 && shown < 8; k--, e += 4, shown++)
            buf_str(&b, names ? rt_sprintf("    at %c:%d in %c\n", strs + e[2], (i64)e[1], strs + e[3]) : rt_sprintf("    at %c:%d\n", strs + e[2], (i64)e[1]));
        u64 *next = (u64 *)fp[0];
        if (next <= fp) break;
        fp = next;
    }
    return buf_done(&b);
}
//---
static i64 overflow_trace(u64 *fp, u64 lr, u64 *stop, bool names) {
    if (!prog.lines) return 0;
    const char *strs = (const char *)(prog.lines + 8) + 16 * *(u64 *)prog.lines;
    const u32 *last[BOTTOM];
    i64 n = 0, cap = sizeof ovf_buf, count = 0;
    for (;;) {
        i64 k = 0;
        const u32 *e = lr ? places(lr, &k) : 0;
        for (; k > 0; k--, e += 4) {
            if (count < TOP) n = put_line(ovf_buf, n, cap, e, strs, names);
            last[count % BOTTOM] = e;
            count++;
        }
        if ((u8 *)fp < rt_stack_lo + GUARD || (u8 *)fp >= rt_stack_hi || ((u64)fp & 15) || (stop && fp >= stop)) break;
        lr = fp[1];
        u64 *next = (u64 *)fp[0];
        fp = next > fp ? next : 0;
    }
    i64 from = count - BOTTOM > TOP ? count - BOTTOM : TOP;
    if (from > TOP) {
        u8 num[24];
        i64 k = fmt_int(num + 24, from - TOP);
        n = put(ovf_buf, n, cap, "    ... ", 8);
        n = put(ovf_buf, n, cap, (const char *)num + 24 - k, k);
        n = put(ovf_buf, n, cap, " more calls\n", 12);
    }
    for (i64 i = from; i < count; i++) n = put_line(ovf_buf, n, cap, last[i % BOTTOM], strs, names);
    return n;
}
