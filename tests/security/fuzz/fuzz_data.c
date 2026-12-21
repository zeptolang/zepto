// Fuzzer of the data file: table.c, journal.c, schema.c and json.c open whatever tables.jsonl holds, on the simulated
// disk of native/rt/test_accept (sim.c, with the tables of acc.zepto). The file is opened, and then holds the same rows
// when it is opened again, or it is refused and stays as it is. Every opening is a child, for the runtime keeps its
// tables as long as it lives: the child gives its coverage back through shared memory.
//     SCRIPT=ops.txt OUT=file fuzz_data     writes the data file that the transactions of a script leave (seeds.py)
#include <mach-o/getsect.h>
#include <mach-o/ldsyms.h>
#include <unistd.h>
static void covered(void);
#include <errno.h>
#include <sys/wait.h>
static pid_t wait_for(pid_t p, int *st, int how) { // libFuzzer's alarm clock interrupts it
    pid_t r;
    while ((r = waitpid(p, st, how)) < 0 && errno == EINTR) {}
    return r;
}
#define waitpid wait_for
#define _exit(code) (covered(), _exit(code))
#define main sim_main
void write_file(void *path, void *text);
#include "sim.c"
#undef main

// what the runtime has asked of core.c since sim.c was written
bool rt_in_route, rt_in_test;
_Noreturn void overflow(void) { failc("integer overflow"); }

static char *counters, *shared; // libFuzzer's counters of this process, and of the last child
static unsigned long ncounters;

static void covered(void) {
    if (shared) memcpy(shared, counters, ncounters);
}

static int child(void (*f)(void)) {
    int c = run_child(f);
    for (unsigned long i = 0; i < ncounters; i++)
        if (shared[i]) counters[i] = shared[i];
    return c;
}

static void finding(const char *what, int code) {
    fprintf(stderr, "FINDING: %s (%d): %.300s\n", what, code, D->said);
    abort();
}

static void play(void) {
    acc_declare();
    data_open(S("d"));
    for (i64 i = 0; i < nlines; i++) {
        Answer a;
        acc_route(str_c(lines[i]), &a);
        request_over();
    }
    data_sync();
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc, (void)argv;
    D = mmap(0, sizeof(Disk), PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
    counters = (char *)getsectiondata(&_mh_execute_header, "__DATA", "__sancov_cntrs", &ncounters);
    shared = mmap(0, ncounters, PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
    if (getenv("SCRIPT")) {
        reset_disk();
        read_script(getenv("SCRIPT"));
        int c = child(play);
        FILE *f = fopen(getenv("OUT"), "w");
        for (i64 k = 0; k < NFILES; k++)
            if (D->f[k].used && !strcmp(D->now.name[0], "tables.jsonl") && D->now.file[0] == k) fwrite(D->f[k].data, 1, D->f[k].len, f);
        fclose(f);
        exit(c);
    }
    return 0;
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    static char first[sizeof D->opened];
    if (size > sizeof D->f[0].data) return 0;
    reset_disk();
    D->f[0].used = 1, memcpy(D->f[0].data, data, size), D->f[0].len = (i64)size;
    snprintf(D->now.name[0], 40, "tables.jsonl"), D->now.file[0] = 0;
    power_off(1, 0);
    int c = child(open_only);
    if (c == 0) {
        strcpy(first, D->opened);
        c = child(open_only);
        if (c || strcmp(first, D->opened)) finding("a file that was opened is another one when it is opened again", c);
    } else if (c == 1 || c == 4) {
        if (D->f[0].len != (i64)size || memcmp(D->f[0].data, data, size)) finding("a file that was refused has changed", c);
    } else finding("opening a file crashed", c);
    return 0;
}
