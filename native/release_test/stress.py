#!/usr/bin/env python3
"""stress.py OUT.elf: a runtime of this checkout for tests of the collector and of places in frames (ZEPTO_RT=OUT.elf when a program is built).
A program with it collects at every Nth allocation if STRESS=N is set, and whatever is freed (by a collection, by rt_free of 16 bytes and more, a
row of a table, the old elements of a list) is overwritten at once: who still reads it gets other values, not by luck the old ones. ARCH=arm64 (the default) or amd64."""
import glob, os, shutil, subprocess, sys, tempfile
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
with tempfile.TemporaryDirectory() as d:
    for f in glob.glob(f"{ROOT}/native/rt/*.[ch]"): shutil.copy(f, d)
    def change(name, *pairs):
        s = open(f"{d}/{name}").read()
        for old, new in pairs:
            if s.count(old) != 1: sys.exit(f"stress.py: {name} has {s.count(old)} times: {old!r}. Change this script with it")
            s = s.replace(old, new)
        open(f"{d}/{name}", "w").write(s)
    change("gc.c",
        ("void *rt_alloc(u64 size, int kind) {\n", '''Str *env_(Str *name);
i64 strToInt(Str *s);
static i64 stress = -1, stress_n;
void *rt_alloc(u64 size, int kind) {
    if (stress < 0) {
        stress = 0;
        Str *v = env_(S("STRESS"));
        stress = v ? strToInt(v) : 0;
    }
    if (stress > 0 && ++stress_n % stress == 0) rt_gc();
'''),
        ("void rt_gc_poll(void) {\n", "void rt_gc_poll(void) {\n    if (stress > 0 && ++stress_n % stress == 0) rt_gc();\n"),
        # what a collection finds dead; so a run that is handed out again must be cleared, whatever kind it had
        ("        if (!k) memset(r + 2, 0, sz - 16);\n        r[0] = ~(u64)runs", "        memset(r + 2, 0xDB, sz - 16);\n        r[0] = ~(u64)runs"),
        ("if (!kind) memset(run + 2, 0, end - (u64)run - 16);", "memset(run + 2, 0xDC, end - (u64)run - 16);"),
        ("    if (k) memset(r, 0, end - (u64)r);\n    else r[0] = r[1] = 0;", "    memset(r, 0, end - (u64)r);"),
        # what rt_free gives back
        ("        if (off || a->lsize[pg] != size) return;\n", "        if (off || a->lsize[pg] != size) return;\n        memset(p, 0xDD, size);\n"))
    # the old elements of a list, when it grows or is cleared: whoever still points to them reads nonsense, also where the block stays (by layout)
    change("list.c",
        ("static __attribute__((noinline)) void grow(List *l, i64 need) {\n", '''static __attribute__((noinline)) void spoil(List *l) {
    volatile u8 *b = l->data;
    volatile u64 *w = l->data;
    if (l->esz == 8) for (i64 i = 0; i < l->cap; i++) w[i] = 0x5a5a5a5a5a5a5a58;
    else for (i64 i = 0; i < l->cap; i++) b[i] = 1;
}
static __attribute__((noinline)) void grow(List *l, i64 need) {
'''),
        ("    if (in_place(l)) place_left(l);\n    else if (l->cap) rt_free(", "    spoil(l);\n    if (!in_place(l) && l->cap) rt_free("),
        ("void list_clear(List *l) {\n    if (in_place(l)) place_left(l);\n", "void list_clear(List *l) {\n    spoil(l);\n"))
    # a place that is given back though nothing was made in it (ZEPTO_ESCAPE=check fills it with 0xDE at the start)
    change("escape.c", ("void list_drop_full(List *l) {\n", 'void list_drop_full(List *l) {\n    if (l->cap < 0) failc("list_drop: nothing was made here");\n'))
    change("map.c", ("void map_drop_full(Map *m) {\n", 'void map_drop_full(Map *m) {\n    if (m->n == 0xDEDEDEDE && m->cap == 0xDEDEDEDE) failc("map_drop: nothing was made here");\n'))
    change("rt.h", ("if (size >= 128) rt_free_block(p, size);", "if (size >= 16) rt_free_block(p, size);"))
    s = open(f"{d}/store.c").read(); open(f"{d}/store.c", "w").write("#define STORE_POISON\n" + s)
    out = os.path.abspath(sys.argv[1])
    r = subprocess.run(["sh", f"{ROOT}/native/x86/build.sh", out], env={**os.environ, "RT_DIR": d, "ARCH": os.environ.get("ARCH", "arm64")}, capture_output=True, text=True)
    if r.returncode or not os.path.exists(out): sys.exit(r.stdout[-1500:] + r.stderr[-1500:])
