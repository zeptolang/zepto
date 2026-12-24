// The real journal.c, with table.c, json.c and the rest of the runtime, on a simulated disk: random transactions, failures of
// system calls, kills, power losses, starts. Every step is one line of text, and Replay.lean runs Model.lean with the same
// choices and compares.
//   drive VARIANT FIRST N      the runs FIRST, FIRST+1, ...: N of them, or with "20s" as many as fit in 20 seconds
// A line holds, between tabs:
//   run SEED ORDERED TABLES    an empty folder; ORDERED: a power loss tears only the last write that it leaves
//   STEP CALLS END VARIABLES FILE OLDFILES ANSWERS BEFORE NOW
// STEP: commit T, compact, sync, read, start, startNew (it writes the file anew), kill, power FATES NAME (d: that change is on
// the disk, t: torn, b: only its end; 0: the name stands for the newest file, n: for the n-th of OLDFILES). CALLS: + done,
// - failed, / failed after some bytes, ! killed before it. END: what the function returned, ok, killed, or exit. FILE: the lines
// after its beginning (h: a piece of one, b: with its line end), those that the last fsync made last, the changes since, whether an
// fsync that failed has made it lie, whether its beginning is on the disk. OLDFILES: what can come back under the name. ANSWERS:
// for each that waited its number and + told, - refused. BEFORE and NOW: the tables, as tx_commit saw them, and after the step.
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "journal.c" // its variables are compared; build.sh has put tie_limit() in the place of the 1000 of mostly_history, and small pieces
void request_over(void), run_over(void), new_process(void), tx_new_process(void);
#ifdef STORE // build.sh
void pack_new_process(void);
#else
static void pack_new_process(void) {}
#endif
#ifdef JPROC
void jproc_new_process(void), tie_kept(i64 *vars); // build.sh: the bytes and the lines that are kept, and whether they could not be written
static void forget_folders(void) { folders = 0, nfolders = 0; }
#else
static void forget_folders(void) {}
static void tie_kept(i64 *vars) { (void)vars; }
static void jproc_new_process(void) {}
#endif
Str *showInt(i64 v);
void __sanitizer_set_death_callback(void (*f)(void));
#define N(a) (i64)(sizeof(a) / sizeof *(a))

static u64 seed;
static i64 rnd(i64 n) { seed = seed * 6364136223846793005ull + 1442695040888963407ull; return (i64)(seed >> 33) % n; }
static bool chance(i64 permille) { return rnd(1000) < permille; }

// --- the disk ---

enum { CAP = 1 << 16, NOPS = 400, LINE = 600, NLINES = 200, NOLD = 8 };
typedef struct Op { char kind; i64 off, n, lines; u8 b[LINE]; } Op; // 'w': n bytes at off; 't': the length becomes off
typedef struct File {
    bool there, safe, lies, written; // it exists; its beginning is on the disk; an fsync failed and forgot changes; a write is not said yet
    i64 start, len, blen, nops;
    u8 now[CAP], base[CAP]; // as the running system shows it; what the last fsync has made last
    Op ops[NOPS];           // the changes since
} File;
static File files[NOLD + 3], *file, *newer, *old[NOLD]; // tables.jsonl, tables.jsonl.new, and what a power loss can bring back:
static i64 nold;                                        // the files that had the name since the last fsync of the folder
static struct { bool open, folder, fresh; File *f; i64 pos; } fds[16];
static struct { i64 n; u8 b[LINE]; } line[NLINES]; // of each transaction, as it was given to write
static struct { const u8 *p; i64 left, done, t; bool doomed; } part; // a line that is written in pieces: one call of the model
static bool ordered, locked, running;
static bool anew; // this start writes the file anew
static enum { OTHER, START, COMMIT, COMPACT, SYNC } step_;
static jmp_buf server;
enum { KILLED = 1, EXITED };

static char calls[4096];
static void say(const char *f, ...) {
    i64 n = strlen(calls);
    if (n) calls[n++] = ',';
    va_list ap;
    va_start(ap, f), vsnprintf(calls + n, sizeof calls - n, f, ap), va_end(ap);
}

static char what[600]; // the step
static i64 current;    // the run
static void dying(void) { fflush(stdout), fprintf(stderr, "drive: died in run %lld, after: %s %s\n", (long long)current, what, calls); }
static _Noreturn void give_up(const char *why) { fprintf(stderr, "drive: %s\n", why), dying(), exit(3); }

enum { WRITE, CUT, SYNC_, NEWOPEN, NEWWRITE, NEWSYNC, NEWDROP, RENAME, DIRSYNC, REOPEN, NKINDS };
static i64 stormy, storm, calm, deadly; // which calls fail often now, how often, how often the others, how often a kill comes
static bool fails(int kind) { return chance(stormy >> kind & 1 ? storm : step_ == COMPACT ? 3 * calm : calm); }
static void begin(int kind, const char *text) { // a call that the model knows: before it the program may be killed
    if (part.left) say("write %lld~", (long long)part.t), part.left = 0; // the rest of a line never came
    if (newer && newer->written && kind != NEWWRITE) say("newWrite+"), newer->written = false;
    if (chance(deadly)) say("%s!", text), longjmp(server, KILLED);
}

// The bytes from `at` on: the number of the transaction whose whole line stands there, or 0.
static i64 line_at(File *f, i64 at) {
    i64 t = 0;
    for (i64 i = at; i < f->len && i < at + 40 && !t; i++) if (!strncmp((char *)f->now + i, "\"no\": ", 6)) t = atoi((char *)f->now + i + 6);
    return t > 0 && t < NLINES && line[t].n && at + line[t].n <= f->len && !memcmp(f->now + at, line[t].b, line[t].n) ? t : 0;
}
static i64 lines_to(File *f, i64 end) { // how many lines after the beginning, or -1 if it is not the end of one
    i64 at = f->start, n = 0;
    for (i64 t; at < end; n += t > 0) // an empty line (by_hand) is none
        if ((t = line_at(f, at))) at += line[t].n; else if (f->now[at] == '\n') at++; else break;
    return at == end ? n : -1;
}
static void show_lines(File *f) {
    const char *comma = "";
    for (i64 at = f->start, t; at < f->len;) {
        if (f->now[at] == '\n') { at++; continue; }
        if ((t = line_at(f, at))) { at += line[t].n, printf("%s%lld", comma, (long long)t), comma = ","; continue; }
        bool end = false;
        while (at < f->len && !end && !line_at(f, at)) end = f->now[at++] == '\n';
        printf("%s%c", comma, end ? 'b' : 'h'), comma = ",";
    }
}
static File image; // with other bytes, to show them
static void show_file(File *f) {
    show_lines(f), printf(";");
    memcpy(image.now, f->base, f->blen), image.len = f->blen, image.start = f->safe ? f->start : f->blen, show_lines(&image), printf(";");
    for (i64 i = 0; i < f->nops; i++) {
        Op *o = &f->ops[i];
        if (i) printf(",");
        if (o->kind == 't') { printf("-%lld", (long long)o->lines); continue; }
        memcpy(image.now, o->b, o->n), image.len = o->n, image.start = 0;
        printf("+"), show_lines(&image);
    }
    printf(";%d;%d", f->lies, f->safe);
}

static bool in_use(File *f) {
    bool is = f == file || f == newer;
    for (i64 i = 0; i < nold; i++) is = is || f == old[i];
    return is;
}
static void put(File *f, i64 off, const u8 *p, i64 n) {
    if (off + n >= CAP) give_up("the file is too large");
    if (off > f->len) memset(f->now + f->len, 0, off - f->len);
    memcpy(f->now + off, p, n);
    if (off + n > f->len) f->len = off + n;
}
static void set_len(File *f, i64 n) {
    if (n > f->len) memset(f->now + f->len, 0, n - f->len);
    f->len = n;
}
static Op *new_op(File *f, char kind, i64 off, i64 n) {
    if (f->nops == NOPS || n > LINE) give_up("too many changes");
    Op *o = &f->ops[f->nops++];
    o->kind = kind, o->off = off, o->n = n;
    return o;
}
static void settled(File *f) { memcpy(f->base, f->now, f->len), f->blen = f->len, f->nops = 0; }

static i64 write_new(i64 fd, const u8 *p, i64 n) {
    begin(NEWWRITE, "newWrite");
    i64 k = n > 1 && chance(200) ? 1 + rnd(n - 1) : n;
    if (fails(NEWWRITE)) { say("newWrite-"), newer->written = false; return -28; }
    put(newer, fds[fd].pos, p, k), fds[fd].pos += k, newer->written = true;
    return k;
}
static i64 write_line(i64 fd, const u8 *p, i64 n) { // one line or the rest of one
    if (!(part.left == n && part.p == p)) { // not the rest of a line
        char *no = strstr((char *)p, "\"no\": "), text[40];
        i64 t = no ? atoi(no + 6) : 0;
        snprintf(text, sizeof text, "write %lld", (long long)t), begin(WRITE, text);
        if (n > LINE || t >= NLINES) give_up("a long line");
        memcpy(line[t].b, p, line[t].n = n), part.done = 0, part.t = t, part.doomed = false;
    }
    bool whole = true, no = part.doomed || fails(WRITE);
    if (no && !part.doomed && n > 1 && chance(500)) part.doomed = true, no = whole = false; // first some bytes, then the error
    part.left = 0;
    if (no) { say("write %lld%c", (long long)part.t, part.done ? '/' : '-'); return chance(100) ? 0 : chance(500) ? -5 : -28; }
    i64 k = n > 1 && (!whole || chance(200)) ? 1 + rnd(n - 1) : n, pos = fds[fd].pos;
    File *f = fds[fd].f;
    Op *o = part.done ? &f->ops[f->nops - 1] : new_op(f, 'w', pos, 0);
    put(f, pos, p, k), memcpy(o->b + o->n, p, k), o->n += k, fds[fd].pos += k, part.done += k;
    if (k == n) { say("write %lld+", (long long)part.t); return k; }
    if (chance(4 * deadly)) say("write %lld/", (long long)part.t), longjmp(server, KILLED);
    part.p = p + k, part.left = n - k;
    return k;
}

static struct { const u8 *p; i64 error; } owed; // some lines went, and the call that goes on from here fails
static i64 write_lines(i64 fd, const u8 *p, i64 n) { // one call for all lines of a turn: it may end early, within a line or between two
    for (i64 at = 0; at < n;) {
        const u8 *q = p + at, *end = memchr(q, '\n', n - at);
        if (owed.p == q) return owed.p = 0, owed.error;
        if (at && chance(50)) return at;
        i64 m = part.left && part.p == q ? part.left : end ? end + 1 - q : n - at, k = write_line(fd, q, m);
        if (k <= 0 && at) return owed.p = q, owed.error = k, at;
        if (k <= 0) return k;
        at += k;
        if (k < m) return at;
    }
    return n;
}

i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d) {
    const char *name = n == 56 || n == 35 || n == 38 || n == 79 ? strrchr((char *)b, '/') : 0;
    bool is_new = name && !strcmp(name, "/tables.jsonl.new"), is_main = name && !strcmp(name, "/tables.jsonl");
    bool again = n == 56 || n == 46 || n == 63 || n == 64 || n == 82 || n == 35;
    if (again && chance(20)) return -4; // EINTR: nobody may notice it
    switch (n) {
    case 134: return 0;                                                                        // sigaction
    case 278: memset((u8 *)a, 7, b); return b;                                                 // getrandom
    case 34: return -17;                                                                       // mkdirat: it is there
    case 32: locked = true; return 0;                                                          // flock
    case 79: memset((u8 *)c, 0, 128), *(u32 *)(c + STAT_MODE_LINUX) = 0x4000; return name ? -2 : 0; // newfstatat: the folder
    case 57: fds[a].open = false; return 0;                                                    // close
    case 62: fds[a].pos = b; return b;                                                         // lseek
    case 56: {                                                                                 // openat
        i64 fd = 3;
        while (fds[fd].open) fd++;
        bool reopen = is_main && step_ == COMPACT && (c & 2);
        if (!name && locked) { begin(DIRSYNC, "dirSync"); if (fails(DIRSYNC)) { say("dirSync-"); return -24; } }
        if (is_new) {
            begin(NEWOPEN, "newOpen");
            if (fails(NEWOPEN)) { say("newOpen-"); return -28; }
            File *f = files;
            while (in_use(f)) f++;
            if (!newer || (c & 0x200)) newer = f, f->len = 0; // O_TRUNC; one may be left that could not be removed
            newer->there = true, newer->start = newer->blen = newer->nops = 0, newer->safe = newer->lies = newer->written = false;
            say("newOpen+");
        } else if (is_main && !file->there) return -2;
        if (reopen) { begin(REOPEN, "reopen"); if (fails(REOPEN)) { say("reopen-"); return -23; } }
        fds[fd].open = true, fds[fd].folder = !name, fds[fd].f = is_new ? newer : file, fds[fd].pos = 0, fds[fd].fresh = reopen;
        return fd;
    }
    case 63: {                                                                                 // read
        File *f = fds[a].f;
        i64 k = f->len - fds[a].pos;
        if (k > c) k = c;
        if (k > 1 && chance(300)) k = 1 + rnd(k - 1);
        if (k > 0) memcpy((u8 *)b, f->now + fds[a].pos, k), fds[a].pos += k;
        return k > 0 ? k : 0;
    }
    case 64: return fds[a].f == newer ? write_new(a, (u8 *)b, c) : write_lines(a, (u8 *)b, c);
    case 222: {                                                                                // mmap: the place for the lines of a turn
        static u8 *place;
        free(place), place = 0;
        return chance(50) ? -12 : (i64)(place = malloc(b));
    }
    case 261: ((u64 *)d)[0] = chance(20) ? (u64)(file->len + rnd(800)) : 1ull << 40; return 0; // prlimit64: ulimit -f
    case 47: return chance(20) ? -4 : chance(10) ? -95 : fails(WRITE) ? -28 : 0;               // fallocate: room behind the end, which nobody sees
    case 46: {                                                                                 // ftruncate
        File *f = fds[a].f;
        i64 k = lines_to(f, b);
        char text[40];
        if (fds[a].fresh) { // of the new file, which has this length: a part of the opening
            fds[a].fresh = false, snprintf(text, sizeof text, b == f->len ? "reopen" : "reopen at another length");
            bool no = fails(REOPEN);
            say("%s%c", text, no ? '-' : '+');
            return no ? -5 : 0;
        }
        snprintf(text, sizeof text, "cut %lld", (long long)k), begin(CUT, text);
        if (fails(CUT)) { say("%s-", text); return -5; }
        say("%s+", text), set_len(f, b), new_op(f, 't', b, 0)->lines = k;
        if (b <= f->blen && !memcmp(f->now, f->base, b)) f->lies = false; // all that was forgotten is cut off
        return 0;
    }
    case 82: {                                                                                 // fsync
        File *f = fds[a].f;
        if (fds[a].folder) {
            bool no = fails(DIRSYNC);
            say(no ? "dirSync-" : "dirSync+");
            if (!no) nold = 0;
            return no ? -5 : 0;
        }
        bool fresh = f == newer;
        begin(fresh ? NEWSYNC : SYNC_, fresh ? "newSync" : "sync");
        bool no = fails(fresh ? NEWSYNC : SYNC_);
        say("%s%c", fresh ? "newSync" : "sync", no ? '-' : '+');
        for (i64 i = 0; no && !fresh && i < f->nops; i++) f->lies = f->lies || f->ops[i].kind == 'w'; // it forgets the writes
        if (!no && !f->lies) settled(f), f->safe = true;
        return no ? -5 : 0;
    }
    case 35:                                                                                   // unlinkat
        if (c & 0x200) return -20;
        if (!is_new) return -2;
        if (step_ == COMPACT) {
            begin(NEWDROP, "newDrop");
            if (newer && fails(NEWDROP)) { say("newDrop-"); return -5; } // it stays, and is written over the next time
            say("newDrop+");
        }
        newer = 0;
        return 0;
    case 38:                                                                                   // renameat
        begin(RENAME, "rename");
        if (nold == NOLD || fails(RENAME)) { say("rename-"); return -5; }
        say("rename+"), memmove(old + 1, old, nold++ * sizeof *old), old[0] = file, file = newer, newer = 0;
        if (file->safe) settled(file);
        file->start = file->len, file->nops = 0;
        return 0;
    }
    give_up("an unknown system call");
}
_Noreturn void sim_exit(i64 code) { (void)code; longjmp(server, EXITED); }

// What a power loss leaves: of the changes since the last fsync the first ones, some of the writes torn.
static i64 lose_power(char *fates) {
    i64 name = chance(500) ? 0 : rnd(nold + 1);
    File *f = name ? old[name - 1] : file;
    i64 k = chance(250) ? 0 : chance(250) ? f->nops : rnd(f->nops + 1);
    memcpy(f->now, f->base, f->blen), f->len = f->blen;
    for (i64 i = 0; i < k; i++) {
        Op *o = &f->ops[i];
        bool torn = ordered ? i == k - 1 && chance(400) : chance(300);
        fates[i] = torn ? 't' : 'd';
        if (o->kind == 't') { set_len(f, o->off); continue; }
        if (torn && !ordered && o->b[o->n - 1] == '\n' && chance(300)) { // its end is there, its beginning not
            i64 z = 1 + rnd(o->n - 1);
            fates[i] = 'b', put(f, o->off, (u8[LINE]){0}, z), put(f, o->off + z, o->b + z, o->n - z);
            continue;
        }
        i64 n = !torn ? o->n : o->n < 2 ? 1 : 1 + rnd(o->n - 1), zeros = torn && chance(500) ? 1 + rnd(n) : 0;
        put(f, o->off, o->b, n - zeros), put(f, o->off + n - zeros, (u8[LINE]){0}, zeros);
    }
    fates[k] = 0;
    if (!f->safe) f->len = f->start = 0;
    if (!f->len) f->there = false; // an empty file is one that is not there, to the model and to the C code
    settled(f), f->safe = true, f->lies = false, file = f, newer = 0, nold = 0;
    return name;
}

static void by_hand(File *f) { // while nothing runs, somebody has put an empty line somewhere into the file: it means nothing
    if (!f->there || f->nops || f->lies || !f->safe || f->len + 1 >= CAP) return;
    i64 ends = 0, at = 0;
    for (i64 i = 0; i < f->len; i++) ends += f->now[i] == '\n';
    if (!ends) return;
    for (i64 k = 1 + rnd(ends); k > 0; k -= f->now[at++] == '\n') {}
    memmove(f->now + at + 1, f->now + at, f->len++ - at), f->now[at] = '\n', f->start += at < f->start, settled(f);
}

// --- the program: two tables, and a migrate that ran before the first run began ---

static TableDecl Item, Mark;
static ProgramDecl prog;
static Desc *desc(i64 kind, i64 n, i64 words) { Desc *d = rt_alloc(16 + 8 * words, SCAN); d->kind = kind, d->n = n; return d; }
static void declare(TableDecl *t, const char *name, i64 n, const char *const *cols) { // "name:type"
    *t = (TableDecl){.name = str_c(name), .at = S("main.zepto:1"), .ncols = n};
    t->cols = rt_alloc(n * sizeof(ColumnDecl), SCAN), t->row = desc(K_STRUCT, n, 1 + 4 * n);
    t->row->args[0] = (Desc *)t->name;
    for (i64 i = 0; i < n; i++) {
        const char *type = strchr(cols[i], ':') + 1;
        i64 flags = COL_INDEX | (*type == 's' ? COL_UNIQUE : 0);
        t->cols[i] = (ColumnDecl){.name = str_new((u8 *)cols[i], type - 1 - cols[i]), .type = str_c(type), .at = t->at, .flags = flags};
        t->row->args[1 + 2 * i] = (Desc *)t->cols[i].name, t->row->args[2 + 2 * i] = desc(*type == 's' ? K_STR : K_INT, 0, 0);
    }
}
static Row any_row(TableDecl *t) { List *l = table_list(t); return l->len ? (Row)list_get(l, rnd(l->len)) : 0; }
static void change(TableDecl *t, Row r, i64 col, u64 v) { table_before(t, r), r[col] = v, table_after(t, r); }
static u64 some_name(void) {
    static const char *const names[] = {"a", "b", "c", "a \"b\"\\", "two\nlines", "caf\xc3\xa9", "\xff", ""};
    return (u64)str_c(names[rnd(chance(100) ? N(names) : N(names) - 2)]);
}
// Every line of the file says whose it is: the first thing that transaction t does is to write its number into `Mark`.
static void route(i64 t) {
    Row r = any_row(&Mark), m = r;
    if (!r || chance(300)) m = table_add(&Mark, (u64[]){0, t}); else change(&Mark, r, 1, t);
    for (i64 k = rnd(4); k > 0; k--)
        switch (rnd(5)) {
        case 0: case 1: table_add(&Item, (u64[]){0, some_name(), rnd(100)}); break;
        case 2: if ((r = any_row(&Item))) chance(500) ? change(&Item, r, 1, some_name()) : change(&Item, r, 2, rnd(100)); break;
        case 3: if ((r = any_row(&Item))) table_delete(&Item, r); break;
        case 4: if ((r = any_row(&Mark)) && r != m) table_delete(&Mark, r); break;
        }
    if (chance(80)) failc("the route has failed");
}
static char *tables(void) {
    Buf b = {0};
    for (i64 i = 0; i < prog.ntables; i++) {
        TableDecl *t = prog.tables[i];
        i64 pos = 0;
        buf_c(&b, " "), buf_str(&b, t->name), buf_c(&b, " "), buf_str(&b, showInt(table_last(t))), buf_c(&b, ":");
        for (Row r; (r = table_next(t, &pos));) buf_c(&b, " "), json_add(&b, t->row, (u64)r, false);
    }
    buf_add(&b, (u8 *)"", 1);
    return (char *)b.p + 1;
}

// --- the server ---

static i64 waiting[1000], nwaiting; // the numbers of the answers that have not left
static bool in_turn; // of the loop: data_rest was called, and data_sync will be
static char *before; // the tables when tx_commit was called
static void step(int s, const char *f, ...) { va_list ap; va_start(ap, f), vsnprintf(what, sizeof what, f, ap), va_end(ap); step_ = s, calls[0] = 0; }
static void done(const char *end, const char *answers, const char *tried) {
    printf("%s\t%s\t%s\t", what, calls, end);
    i64 kept[3] = {0}; // bytes, lines, whether writing them has failed
    tie_kept(kept);
    if (running && !in_turn && kept[0]) printf("%lld lines are kept outside of a turn\n", (long long)kept[1]);
    i64 vars[] = {lines_to(file, journal.size - kept[0]) + kept[1], journal.seq, journal.done, lines_to(file, journal.done_size),
                  journal.lost_from, journal.lost_to, journal.broken, journal.losses, kept[1], kept[2]};
    for (i64 i = 0; i < (running ? N(vars) : 0); i++) printf(i ? " %lld" : "%lld", (long long)vars[i]);
    if (!running) printf("-");
    printf("\t"), show_file(file), printf(nold ? "\t" : "\t-");
    for (i64 i = 0; i < nold; i++) printf(i ? " " : ""), show_file(old[i]);
    printf("\t%s\t%s\t%s\n", answers, tried, running ? tables() : "-");
}
static void over(void) { // the program has ended
    running = locked = in_turn = false, nwaiting = part.left = 0, owed.p = 0, memset(fds, 0, sizeof fds);
    if (newer) newer->written = false;
}
static bool ran(void (*f)(void)) { // or it was killed, or has ended itself
    int end = setjmp(server);
    if (!end) { f(); return true; }
    over(), done(end == KILLED ? "killed" : "exit", "", step_ == COMMIT ? before : "");
    return false;
}

static void open_data(void) { data_open(S("d")); }
static void new_program(void) {
    static const char *const items[] = {"id:int", "name:str", "n:int"}, *const marks[] = {"id:int", "no:int"};
    static TableDecl *both[] = {&Item, &Mark};
    static MigrateDecl ran, *migrates[] = {&ran}; // if the file forgets it, the next start wants to run it, which the model does not know
    memset(&journal, 0, sizeof journal), rewriting = -1, new_process(), tx_new_process(), pack_new_process(), jproc_new_process(), forget_folders();
    declare(&Item, "Item", N(items), items), declare(&Mark, "Mark", N(marks), marks);
    ran = (MigrateDecl){.name = S("first \"one\""), .hash = S("0123456789abcdef"), .at = S("main.zepto:9")};
    prog = (ProgramDecl){.ntables = 2, .tables = both, .nmigrates = 1, .migrates = migrates, .serves = 1}, tables_init(&prog);
}

static i64 now_t, compacting; // which transaction runs; how often a line is followed by writing the file anew
static bool committed;
i64 tie_limit(void) { // is the file written anew? The start asks, and journal_compact after a line was written
    if (step_ == START) return anew ? -(1ll << 40) : 1ll << 40;
    char no[24];
    snprintf(no, sizeof no, "%lld", (long long)journal.seq), done(no, "", before), committed = true;
    if (!chance(newer ? 500 : compacting)) return 1ll << 40; // soon again, if the last one has failed and left its file
    step(COMPACT, "compact");
    return -(1ll << 40);
}
static void transaction(void) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    bool arena = chance(500);
    if (e) { // web.c: tx_undo for every failure, and the answer waits for the last line
        i64 status = rt_caught_has ? rt_caught_status : 500;
        bool disk = step_ == COMMIT && (status == 503 || str_startswith(e, S("cannot store the data: ")));
        rt_arena_on = arena, tx_undo(), rt_arena_on = false;
        waiting[nwaiting++] = journal_last();
        if (!disk) step(OTHER, "read");
        done(!disk ? "ok" : status == 503 ? "-2" : "-1", "", disk ? before : "");
        return;
    }
    step(OTHER, "read"), committed = false;
    rt_arena_on = arena, route(now_t);
    rt_arena_on = false, before = tables(), step(COMMIT, "commit %lld", (long long)now_t), rt_arena_on = arena;
    i64 no = tx_commit();
    rt_arena_on = false, rt_try_leave(&f);
    if (!committed || no != journal.seq) printf("tx_commit returned %lld\n", (long long)no);
    if (step_ == COMPACT) done("ok", "", "");
    waiting[nwaiting++] = no;
}
static void sync_and_answer(void) {
    char answers[8000] = "", no[24];
    i64 r = data_sync();
    in_turn = false;
    for (i64 i = 0; i < nwaiting; i++) {
        i64 w = waiting[i];
        sprintf(answers + strlen(answers), "%s%lld%c", i ? "," : "", (long long)w, r < 0 ? data_lost(w) ? '-' : '+' : w <= r ? '+' : '?');
    }
    nwaiting = 0, snprintf(no, sizeof no, "%lld", (long long)r), done(no, answers, "");
}
static void weather(void) { // most of the time all is well, sometimes some kinds of calls fail again and again
    if (stormy ? !chance(150) : !chance(120)) return;
    i64 data = 1 << WRITE | 1 << CUT | 1 << SYNC_, all = (1 << NKINDS) - 1;
    stormy = stormy ? 0 : (i64[]){data, data, all, 1 << rnd(NKINDS) | 1 << rnd(3), 1 << rnd(3) | 1 << rnd(3)}[rnd(5)];
    storm = (i64[]){300, 300, 600, 950}[rnd(4)];
}

static void run(i64 no) {
    seed = no * 0x9e3779b97f4a7c15ull, rnd(1);
    file = files, newer = 0, nold = 0, over(), memset(line, 0, sizeof line), stormy = 0;
    file->there = file->lies = false, file->safe = true, file->start = file->len = file->blen = file->nops = 0;
    ordered = chance(700), calm = chance(300) ? 0 : 10, deadly = chance(300) ? 0 : 15, compacting = chance(300) ? 0 : 100;
    i64 turns = chance(200) ? 0 : 900; // how often the loop begins a turn before something else happens
    new_program(), tables_opened(), printf("run %lld %d\t%s\n", (long long)no, ordered, tables());
    now_t = 0;
    for (i64 n = 8 + rnd(60); n > 0; n--) {
        weather();
        if (running && !in_turn && chance(turns)) data_rest(), in_turn = true;
        i64 dice = n == 3 ? 60 : n == 2 ? 99 : rnd(100); // at the end: data_sync, a power loss, a start
        if (dice >= 96) {
            char fates[NOPS + 1];
            over();
            i64 name = lose_power(fates);
            step(OTHER, "power %s %lld", fates, (long long)name), done("ok", "", "");
        } else if (!running) {
            if (chance(60)) by_hand(file);
            anew = !file->len || chance(compacting), new_program(), step(START, anew ? "startNew" : "start");
            if (ran(open_data)) running = true, done("ok", "", "");
        } else if (dice < 50) now_t++, ran(transaction);
        else if (dice < 60) step(OTHER, "read"), waiting[nwaiting++] = tx_commit(), done("ok", "", "");
        else if (dice < 93) step(SYNC, "sync"), ran(sync_and_answer);
        else over(), step(OTHER, "kill"), done("ok", "", "");
        request_over();
    }
    tx_new_process(), pack_new_process(), run_over();
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: drive VARIANT FIRST N, or drive VARIANT FIRST SECONDSs\n"); return 2; }
    __sanitizer_set_death_callback(dying);
    bool timed = strchr(argv[3], 's');
    time_t end = time(0) + atoll(argv[3]);
    printf("variant %s\n", argv[1]);
    for (current = atoll(argv[2]); timed ? time(0) < end : current < atoll(argv[2]) + atoll(argv[3]); current++) run(current);
    printf("end\n");
    return 0;
}
