// The data file, tables.jsonl: opening the folder, reading and checking the file, appending one line per transaction,
// knowing when a line is on the disk, and writing the file anew. The bytes are those of version 0.2.7 and before.
// The server has one thread: the lines of a turn are kept while routes run, and data_sync writes them in one go and makes them last with
// one fsync. A recording, a line without room on the disk, or a very long one is written at once.
// With ZEPTO_WORKERS a second process appends and syncs (jproc.c); `given` is the last line that it got.
#include "journal.h"
#include "files.h"
#include "gc.h"
#include "jproc.h"
#include "limit.h"
#include "record.h"
#include "strings.h"

struct TryFrame;
typedef struct TryFrame {
    struct TryFrame *prev;
    u64 w[21];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern TryFrame *rt_try_top, *rt_fail_hook_frame;
extern void (*rt_fail_hook)(Str *msg);
extern i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;
extern bool rt_arena_on;

static _Noreturn void rethrow(Str *e) {
    if (rt_caught_has) rt_fail_status = rt_caught_status, rt_fail_has = 1;
    fail(e);
}
extern bool view_on;    // view.h
void commit_undo(void); // versions.h
_Noreturn void badIndex(i64 i, i64 n);
void flushOut(void);
void rt_err_str(Str *s);
void random_bytes(u8 *p, i64 n);
i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
#ifdef ZEPTO_RUNTIME_TESTS
Str *env_(Str *name);
#endif

enum { E_NOTSUP_DARWIN = 45 };

static ProgramDecl *program;

static struct {
    bool open;
    i64 fd;
    Str *path;
    i64 size;       // the length of the file: whole lines only
    i64 lines;      // the lines of the file, to see when it is mostly history
    i64 tried;      // so many lines had it when it could not be written anew
    i64 header;     // 1: the first line, which reading does not count, is one of them
    i64 seq;        // the number of the last line
    i64 done;       // the last line that an fsync covers
    i64 done_size;  // the length of the file at that fsync
    i64 lost_from, lost_to; // lines after the first up to the second were lost by the last fsync that failed
    bool broken;    // an fsync failed, and no write has reached the disk since
    i64 losses;     // the tables were read back so often
    Str *why;       // the last line could not be written
    i64 given;      // the last line that went to the journal process
    bool moved;     // since then fd does not stand at the end of the file
    bool anew;      // this start has written the file in a new form
    RanList migrated;
} journal;

void journal_init(ProgramDecl *p) { program = p; }
bool journal_open(void) { return journal.open; }
i64 journal_last(void) { return journal.seq; }
i64 journal_skip(void) { return ++journal.seq; }
Str *journal_why(void) { return journal.why; }
void journal_peek(Str **path, i64 *size, i64 **lines) {
    journal.lines -= journal.tried, journal.tried = 0; // a recording that begins here knows one number: from here on both count alike
    *path = journal.open ? journal.path : 0, *size = journal.size, *lines = &journal.lines;
}

// --- system calls; the texts are those of Go's *PathError: "write d/tables.jsonl: no space left on device" ---

enum { MAX_RW = 1 << 30, E_SHORT = -1000 }; // Go reads and writes at most 1 GB in one call; E_SHORT: write wrote nothing

static Str *path_error(const char *op, Str *path, i64 e) {
    return rt_sprintf("%c %s: %s", op, path, e == E_SHORT ? S("unexpected EOF") : rt_errno_text(-e));
}

i64 open_file(Str *path, i64 flags) {
    const char *p = cpath(path);
    return p ? rec_io(sys_open(p, flags, 0600)) : -E_INVAL;
}

static i64 sys_truncate(i64 fd, i64 size) { // and goes to the end
    i64 r;
    do r = sys_call(46, 201, fd, size, 0, 0, 0, 0);
    while (r == -E_INTR);
    if (r >= 0) r = sys_call(62, 199, fd, size, 0, 0, 0, 0);
    return rec_io(r < 0 ? r : 0);
}

static i64 write_whole(i64 fd, const u8 *p, i64 n) {
    while (n > 0) {
        i64 w = sys_write(fd, p, n < MAX_RW ? n : MAX_RW);
        if (w == -E_INTR) continue;
        if (w < 0) return w;
        if (w == 0) return E_SHORT;
        p += w, n -= w;
    }
    return 0;
}

i64 write_fully(i64 fd, const u8 *p, i64 n) { return rec_io(write_whole(fd, p, n)); }

// As Go's File.Sync: on macOS fsync does not reach the disk, F_FULLFSYNC does; not every file system there knows it.
i64 sys_fsync(i64 fd) {
    i64 r;
    if (rec_on == REC_PLAY) return rec_io(0); // a recording that is played back need not last
    do {
        if (rt_os == 0) r = sys_call(82, 0, fd, 0, 0, 0, 0, 0);
        else {
            r = sys_call(0, 92, fd, 51, 0, 0, 0, 0);
            if (r == -E_NOTSUP_DARWIN) r = sys_call(0, 95, fd, 0, 0, 0, 0, 0);
        }
    } while (r == -E_INTR);
    return rec_io(r < 0 ? r : 0);
}

i64 sys_rename(const char *from, const char *to) {
    if (rt_os == 0) return rec_io(sys_call(38, 0, -100, (i64)from, -100, (i64)to, 0, 0));
    return rec_io(sys_call(0, 128, (i64)from, (i64)to, 0, 0, 0, 0));
}

static void sleep_ms(i64 ms) {
    if (rt_os == 0) {
        i64 t[2] = {ms / 1000, ms % 1000 * 1000000};
        sys_linux(101, (i64)t, 0, 0, 0, 0, 0); // nanosleep
    } else {
        i64 t[2] = {ms / 1000, ms % 1000 * 1000}; // the second one is an i32, and little-endian
        sys_darwin(93, 0, 0, 0, 0, (i64)t, 0); // select
    }
}

// Makes the file last: 0, or what went wrong. The tests make it fail while the file named by ZEPTO_TEST_FSYNC exists, only
// once if there is something in it, and take ZEPTO_TEST_SYNC_MS longer. The file named by ZEPTO_TEST_SYNC_LOG gets 16 bytes for
// each fsync that has worked, before anybody hears of it: the time in ms, and how long the file was before.
enum { E_TEST = -2000 };

i64 journal_sync_fd(i64 fd) {
#ifdef ZEPTO_RUNTIME_TESTS
    i64 now_ms_(void);
    i64 at = sys_call(62, 199, fd, 0, 1, 0, 0, 0), done[2] = {0, sys_call(62, 199, fd, 0, 2, 0, 0, 0)}; // lseek
    sys_call(62, 199, fd, at, 0, 0, 0, 0);
    Str *ms = test_switch(S("ZEPTO_TEST_SYNC_MS"));
    if (ms) sleep_ms(strToInt(ms));
    Str *flag = test_switch(S("ZEPTO_TEST_FSYNC"));
    i64 t = flag && cpath(flag) ? sys_open(cpath(flag), 0, 0) : -1;
    if (t >= 0) {
        u8 c;
        bool once = sys_read(t, &c, 1) == 1;
        sys_close(t);
        if (once) sys_unlink(cpath(flag));
        rec_io(-5); // EIO
        return E_TEST;
    }
    Str *log = test_switch(S("ZEPTO_TEST_SYNC_LOG"));
    i64 r = log ? sys_fsync(fd) : 0;
    if (log && r == 0 && (t = sys_open(cpath(log), oflags(L_WRONLY | L_CREAT | L_APPEND, D_WRONLY | D_CREAT | D_APPEND), 0600)) >= 0) {
        done[0] = now_ms_();
        write_whole(t, (u8 *)done, 16), sys_close(t);
    }
    if (log) return r;
#endif
    return sys_fsync(fd);
}

static Str *sync_error(Str *path, i64 r) { return r == E_TEST ? S("fsync failed (test)") : path_error("sync", path, r); }

static Str *sync_file(i64 fd, Str *path) {
    i64 r = journal_sync_fd(fd);
    return r < 0 ? sync_error(path, r) : 0;
}

void journal_kill(const char *point) {
#ifdef ZEPTO_RUNTIME_TESTS
    Str *at = test_switch(S("ZEPTO_TEST_KILL"));
    if (at && strEq(at, str_c(point)))
        for (;;) sys_call(129, 37, sys_call(172, 20, 0, 0, 0, 0, 0, 0), 9, 1, 0, 0, 0); // kill(getpid(), SIGKILL)
#endif
    (void)point;
}

enum { E_BADF = 9, E_ACCES = 13 };

// Makes the names in the folder of the file last. A file system that cannot do it for a folder says EINVAL or EBADF, and
// a folder may be closed to reading: that is no failure of the disk (as in PostgreSQL).
static Str *sync_folder(Str *path) {
    Str *dir = folder_of(path);
    i64 d = open_file(dir, oflags(L_CLOEXEC, D_CLOEXEC)), r = d;
    if (d == -E_ACCES) return 0;
    if (d >= 0) {
        r = sys_fsync(d), sys_close(d);
        if (r == -E_INVAL || r == -E_BADF) r = 0;
    }
    return r < 0 ? path_error("sync", dir, r) : 0;
}

static void remove_quietly(Str *path) {
    const char *p = cpath(path);
    if (p && sys_unlink(p) < 0) sys_rmdir(p);
}

// filepath.Join(dir, name) for a name without slashes: the result is as short as it can be.
static Str *path_join(Str *dir, const char *name) {
    if (dir->len == 0) return str_c(name);
    Buf s = {0};
    buf_str(&s, dir), buf_c(&s, "/"), buf_c(&s, name);
    u8 *out;
    Str *r = str_buf(s.n, &out);
    bool rooted = s.p[0] == '/';
    i64 w = 0, up = 0; // up: what stands before must stay ("/" or "../..")
    if (rooted) out[w++] = '/', up = 1;
    for (i64 i = 0; i < s.n;) {
        i64 j = i;
        while (j < s.n && s.p[j] != '/') j++;
        i64 n = j - i;
        if (n == 2 && s.p[i] == '.' && s.p[i + 1] == '.') {
            if (w > up) {
                for (w--; w > up && out[w] != '/'; w--) {}
            } else if (!rooted) {
                if (w > 0) out[w++] = '/';
                out[w++] = '.', out[w++] = '.', up = w;
            }
        } else if (n > 0 && !(n == 1 && s.p[i] == '.')) {
            if (w != (rooted ? 1 : 0)) out[w++] = '/';
            memcpy(out + w, s.p + i, n), w += n;
        }
        i = j + 1;
    }
    r->len = w; // never empty: the name is there
    return r;
}

Str *folder_of(Str *path) { // filepath.Dir of a path that path_join has made
    i64 i = path->len;
    while (i > 0 && path->p[i - 1] != '/') i--;
    if (i == 0) return S(".");
    return str_new(path->p, i > 1 ? i - 1 : 1);
}

// --- types, as the data file records them ---

typedef struct TypeReader {
    const u8 *s;
    i64 n, i;
    bool bad;
} TypeReader;

static bool eat(TypeReader *r, const char *tok) {
    while (r->i < r->n && r->s[r->i] == ' ') r->i++;
    i64 k = 0;
    while (tok[k] && r->i + k < r->n && r->s[r->i + k] == (u8)tok[k]) k++;
    if (tok[k]) return false;
    r->i += k;
    return true;
}

static void need(TypeReader *r, const char *tok) { r->bad = r->bad || !eat(r, tok); }

static Str *word(TypeReader *r) {
    eat(r, "");
    i64 j = r->i;
    for (; j < r->n; j++) {
        u8 c = r->s[j];
        if (!(c == '_' || c == '.' || (c >= '0' && c <= '9') || ((c | 32) >= 'a' && (c | 32) <= 'z'))) break;
    }
    Str *w = str_new(r->s + r->i, j - r->i);
    r->i = j;
    return w;
}

static void *grown(void *p, i64 n, i64 *cap, i64 size) { // room for one more
    if (n < *cap) return p;
    *cap = *cap ? *cap * 2 : 4;
    void *b = rt_alloc(*cap * size, SCAN);
    if (n) memcpy(b, p, n * size);
    return b;
}

static SType *type_new(i64 k, Str *name) {
    SType *t = rt_alloc(sizeof(SType), SCAN);
    t->k = k, t->name = name;
    return t;
}

static SType *type_arg(SType *t, SType *a) {
    t->args = grown(t->args, t->n, &t->cap, 8);
    t->args[t->n++] = a;
    return t;
}

static SType *type(TypeReader *r) {
    SType *t;
    if (eat(r, "[")) {
        t = type_arg(type_new('[', 0), type(r));
        need(r, "]");
    } else if (eat(r, "{")) {
        SType *a = type(r);
        if (eat(r, ":")) t = type_arg(type_arg(type_new('{', 0), a), type(r));
        else t = type_arg(type_new('S', 0), a);
        need(r, "}");
    } else if (eat(r, "(")) {
        t = type_new('(', 0);
        do type_arg(t, type(r));
        while (!r->bad && eat(r, ","));
        need(r, ")");
    } else {
        static const char basic[5][6] = {"int", "float", "big", "bool", "str"};
        Str *w = word(r);
        t = type_new('N', w);
        for (i64 i = 0; i < 5; i++)
            if (strEq(w, str_c(basic[i]))) t->k = "ifgbs"[i];
        r->bad = r->bad || w->len == 0;
    }
    while (eat(r, "?")) t = type_arg(type_new('?', 0), t);
    return t;
}

static SFields fields(TypeReader *r, const char *end) {
    SFields fs = {0};
    while (!eat(r, end)) {
        if (r->bad || r->i >= r->n) {
            r->bad = true;
            return fs;
        }
        SField f = {S(""), 0, false};
        i64 save = r->i;
        Str *w = word(r);
        if (w->len && eat(r, ":")) f.name = w;
        else r->i = save;
        f.t = type(r);
        f.def = eat(r, "=");
        fs.f = grown(fs.f, fs.n, &fs.cap, sizeof(SField));
        fs.f[fs.n++] = f;
        if (!eat(r, ",")) {
            need(r, end);
            return fs;
        }
    }
    return fs;
}

SType *read_type(Str *s) {
    TypeReader r = {s->p, s->len, 0, false};
    SType *t = type(&r);
    eat(&r, "");
    return !r.bad && r.i == r.n ? t : type_new('o', s);
}

SDef *read_def(Str *s) {
    SDef *d = rt_alloc(sizeof(SDef), SCAN);
    if (strEq(s, S("json"))) {
        d->kind = 'j';
        return d;
    }
    TypeReader r = {s->p, s->len, 0, false};
    if (eat(&r, "struct{")) {
        d->kind = 's', d->fields = fields(&r, "}");
    } else if (eat(&r, "enum{")) {
        d->kind = 'e';
        while (!r.bad && !eat(&r, "}")) {
            SVariant v = {word(&r), {0}};
            r.bad = v.name->len == 0;
            if (eat(&r, "(")) v.fields = fields(&r, ")");
            d->variants = grown(d->variants, d->nvariants, &d->capvariants, sizeof(SVariant));
            d->variants[d->nvariants++] = v;
            if (!eat(&r, ",")) {
                need(&r, "}");
                break;
            }
        }
    } else return 0;
    return r.bad || r.i != r.n ? 0 : d;
}

static struct NamedType *env_find(TypeEnv *e, Str *name) {
    for (i64 i = 0; i < e->n; i++)
        if (strEq(e->t[i].name, name)) return &e->t[i];
    return 0;
}

void env_add(TypeEnv *e, Str *name, Str *text) {
    struct NamedType *t = env_find(e, name);
    if (!t) {
        e->t = grown(e->t, e->n, &e->cap, sizeof *e->t);
        t = &e->t[e->n++];
    }
    *t = (struct NamedType){name, text, 0, false};
}

SDef *env_def(TypeEnv *e, Str *name) {
    struct NamedType *t = env_find(e, name);
    if (!t) return 0;
    if (!t->read) t->def = read_def(t->text), t->read = true;
    return t->def;
}

// --- the schema of the program and of the file ---

static void reach(TypeEnv *all, TypeEnv *used, SType *t) {
    for (i64 i = 0; i < t->n; i++) reach(all, used, t->args[i]);
    if (t->k != 'N' || env_find(used, t->name)) return;
    SDef *d = env_def(all, t->name);
    if (!d || d->kind == 'j') return; // the file does not say what Json is
    env_add(used, t->name, env_find(all, t->name)->text);
    for (i64 i = 0; i < d->fields.n; i++) reach(all, used, d->fields.f[i].t);
    for (i64 k = 0; k < d->nvariants; k++)
        for (i64 i = 0; i < d->variants[k].fields.n; i++) reach(all, used, d->variants[k].fields.f[i].t);
}

StoredSchema *schema_declared(void) {
    StoredSchema *s = rt_alloc(sizeof(StoredSchema), SCAN);
    TypeEnv all = {0};
    for (i64 i = 0; i < program->ntypes; i++) env_add(&all, program->types[i].name, program->types[i].text);
    s->version = 2;
    s->ntables = program->ntables;
    s->tables = rt_alloc((s->ntables + 1) * sizeof(StoredTable), SCAN);
    for (i64 i = 0; i < s->ntables; i++) {
        TableDecl *d = program->tables[i];
        StoredTable *t = &s->tables[i];
        t->name = d->name, t->ncols = d->ncols;
        t->cols = rt_alloc((d->ncols + 1) * sizeof(StoredCol), SCAN);
        for (i64 c = 0; c < d->ncols; c++) {
            t->cols[c] = (StoredCol){d->cols[c].name, d->cols[c].type, (d->cols[c].flags & COL_UNIQUE) != 0};
            reach(&all, &s->types, read_type(d->cols[c].type));
        }
    }
    return s;
}

Str *schema_text(StoredSchema *s) {
    Buf b = {0};
    buf_c(&b, "\"tables\": {");
    for (i64 i = 0; i < s->ntables; i++) {
        if (i > 0) buf_c(&b, ", ");
        json_add_str(&b, s->tables[i].name), buf_c(&b, ": [");
        for (i64 c = 0; c < s->tables[i].ncols; c++) {
            StoredCol *col = &s->tables[i].cols[c];
            buf_c(&b, c > 0 ? ", [" : "["), json_add_str(&b, col->name), buf_c(&b, ", "), json_add_str(&b, col->type);
            buf_c(&b, col->unique ? ", \"unique\"]" : "]");
        }
        buf_c(&b, "]");
    }
    buf_c(&b, "}, \"types\": {");
    Str *last = 0;
    for (i64 i = 0; i < s->types.n; i++) { // sorted by name
        struct NamedType *next = 0;
        for (i64 k = 0; k < s->types.n; k++) {
            struct NamedType *t = &s->types.t[k];
            if ((!last || strCmp(t->name, last) > 0) && (!next || strCmp(t->name, next->name) < 0)) next = t;
        }
        if (i > 0) buf_c(&b, ", ");
        json_add_str(&b, next->name), buf_c(&b, ": "), json_add_str(&b, next->text);
        last = next->name;
    }
    buf_c(&b, "}");
    return buf_done(&b);
}

// What Go says when the header has another shape than it expects.
static JNode *there(JNode *n) {
    if (!n) failc("invalid memory address or nil pointer dereference");
    return n;
}

static JNode *item(JNode *n, i64 i) {
    if (i >= n->n) badIndex(i, n->n);
    return n->list[i];
}

static Str *key(JNode *n, i64 i) {
    if (n->kind != '{') badIndex(i, 0);
    return n->keys[i];
}

static JNode *body_field(JNode *n, const char *name) { return there(json_field(n, str_c(name))); }

static void header_schema(JNode *h, StoredSchema *s) {
    s->version = json_int(item(h, 1));
    if (s->version != 2) return;
    JNode *body = item(h, 2);
    s->epoch = json_str(body_field(body, "file"));
    JNode *ts = body_field(body, "tables");
    s->tables = rt_alloc((ts->n + 1) * sizeof(StoredTable), SCAN);
    for (i64 i = 0; i < ts->n; i++) {
        StoredTable *t = &s->tables[s->ntables++];
        JNode *cs = ts->list[i];
        t->name = key(ts, i);
        t->cols = rt_alloc((cs->n + 1) * sizeof(StoredCol), SCAN);
        for (; t->ncols < cs->n; t->ncols++) {
            JNode *c = cs->list[t->ncols];
            Str *name = json_str(item(c, 0)), *typ = json_str(item(c, 1));
            t->cols[t->ncols] = (StoredCol){name, typ, c->n > 2};
        }
    }
    JNode *types = body_field(body, "types");
    for (i64 i = 0; i < types->n; i++) {
        Str *text = json_str(types->list[i]);
        env_add(&s->types, key(types, i), text);
    }
    JNode *ran = body_field(body, "migrated");
    s->migrated.m = rt_alloc((ran->n + 1) * sizeof(Ran), SCAN);
    for (i64 i = 0; i < ran->n; i++) {
        JNode *m = ran->list[i];
        Ran one = {S(""), m->text}; // written before migrates had names
        if (m->kind != '"') one.name = json_str(item(m, 0)), one.hash = json_str(item(m, 1));
        s->migrated.m[s->migrated.n++] = one;
    }
}

static Str *read_header(JNode *h, StoredSchema *s) { // 0 or what is wrong
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e && rt_is_no_memory(e)) fail(e);
    if (e) return rt_sprintf("line 1 is damaged: %s", e);
    header_schema(h, s);
    rt_try_leave(&f);
    return 0;
}

static Str *header_line(RanList migrated) {
    u8 r[8];
    random_bytes(r, 8);
    if (rec_on) rec_bytes(r, 8);
    Buf b = {0};
    buf_c(&b, "[\"zepto-data\", 2, {\"file\": \"");
    for (i64 i = 0; i < 16; i++) buf_add(&b, (const u8 *)"0123456789abcdef" + (r[i / 2] >> (i % 2 ? 0 : 4) & 15), 1);
    buf_c(&b, "\", "), buf_str(&b, schema_text(schema_declared())), buf_c(&b, ", \"migrated\": [");
    for (i64 i = 0; i < migrated.n; i++) {
        buf_c(&b, i > 0 ? ", [" : "["), json_add_str(&b, migrated.m[i].name), buf_c(&b, ", ");
        json_add_str(&b, migrated.m[i].hash), buf_c(&b, "]");
    }
    buf_c(&b, "]}]\n");
    return buf_done(&b);
}

// --- reading ---

typedef struct Line { // what one line holds
    JNode *hdr;
    JournalRec *recs;
    i64 n, cap;
    // For a long line that is read twice, see read_long; recs stays empty:
    bool check; // it is only read
    void *with; // or every row goes to its table as soon as it is read
    i64 no;
} Line;

static i64 read_so_far; // bytes of the file

static TableDecl *table_named(Str *name) {
    for (i64 i = 0; i < program->ntables; i++)
        if (strEq(program->tables[i]->name, name)) return program->tables[i];
    return 0;
}

static void load_rec(void *with, i64 line, JournalRec *r);

static void parse_line(Parser *p, i64 off, Str *where, Line *l) {
    if (json_peek(p) != '[') json_fail(p, "expected `[`");
    p->i++;
    if (json_peek(p) == '"') {
        p->i = 0;
        JNode *h = l->hdr = json_value(p, where);
        if (h->n != 3 || !h->list[0]->text || !strEq(h->list[0]->text, S("zepto-data")) || h->list[1]->kind != 'i' || h->list[2]->kind != '{')
            json_fail(p, "expected [\"zepto-data\", version, {...}]");
    } else if (json_peek(p) == ']') {
        p->i++;
    } else {
        for (;;) {
            if (json_peek(p) != '[') json_fail(p, "expected `[`");
            p->i++;
            JNode *name = json_value(p, where);
            if (name->kind != '"' || json_peek(p) != ',') json_fail(p, "expected the name of a table and a row");
            p->i++;
            json_space(p);
            i64 start = p->i;
            if (l->with) read_so_far = off + start;
            TableDecl *t = l->with || l->check ? table_named(name->text) : 0;
            if (!t || !table_read(t, p, l->with != 0)) {
                JNode *v = json_value(p, where), *id = v->kind == '{' ? json_field(v, S("id")) : 0;
                JournalRec r = {name->text, 0, 0, off + start, p->i - start};
                if (v->kind == 'i') r.id = json_int(v);
                else if (v->kind == '{' && id && id->kind == 'i') r.id = json_int(id), r.row = v;
                else json_fail(p, "expected a row with an id, or an id");
                if (l->with) load_rec(l->with, l->no, &r);
                else if (!l->check) {
                    JournalRec *was = l->recs;
                    l->recs = grown(was, l->n, &l->cap, sizeof(JournalRec));
                    if (was && was != l->recs) rt_free(was, l->n * sizeof(JournalRec));
                    l->recs[l->n++] = r;
                }
            }
            if (json_peek(p) != ']') json_fail(p, "expected `]`");
            p->i++;
            u8 c = json_peek(p);
            if (c != ',' && c != ']') json_fail(p, "expected `,` or `]`");
            p->i++;
            if (c == ']') break;
        }
    }
    json_space(p);
    if (p->i < p->n) json_fail(p, "unexpected text after the end");
}

// Reads one line: 0 or what is wrong. l->hdr is there also if only the end of the header line is wrong.
static Str *read_line(const u8 *s, i64 n, i64 off, Str *where, Line *l) {
    TryFrame f;
    Parser p = {s, n, 0, 0};
    Str *e = rt_try_enter(&f);
    if (e && rt_is_no_memory(e)) fail(e); // nothing is wrong with the line
    if (e) return str_replace_(str_removeprefix(e, S("JSON: line 1, ")), S("the text ends"), S("the line ends"), 1);
    parse_line(&p, off, where, l);
    rt_try_leave(&f);
    return 0;
}

// A file read line by line.
typedef struct Input {
    i64 fd;
    u8 *b;
    i64 cap, from, to; // what is read and not used yet
    i64 left;          // bytes that may still be read
} Input;

#ifndef JOURNAL_CHUNK
#define JOURNAL_CHUNK (1 << 20) // the buffer, except for longer lines; the tests make it small
#endif
#define LONG_LINE (JOURNAL_CHUNK < 4096 ? JOURNAL_CHUNK : 4096)

// How many bytes from here to the end of the line, or of the file. The file is read on from here afterwards.
static i64 to_line_end(Input *in) {
    static u8 b[1 << 16];
    i64 at = sys_call(62, 199, in->fd, 0, 1, 0, 0, 0), n = 0, r = 0; // lseek, SEEK_CUR
    if (at < 0) return at;
    while (n < in->left) {
        do r = sys_read(in->fd, b, in->left - n < (i64)sizeof b ? in->left - n : (i64)sizeof b);
        while (r == -E_INTR);
        if (r <= 0) break;
        i64 i = 0;
        while (i < r && b[i] != '\n') i++;
        if (i < r) {
            n += i + 1;
            break;
        }
        n += r;
    }
    if (r >= 0) r = sys_call(62, 199, in->fd, at, 0, 0, 0, 0);
    return r < 0 ? r : n;
}

static void new_buffer(Input *in, i64 cap) {
    u8 *b = rt_alloc(cap, ATOMIC);
    if (in->to > in->from) memcpy(b, in->b + in->from, in->to - in->from);
    in->to -= in->from, in->from = 0;
    in->b = b, in->cap = cap;
}

// The next line with its line end: its length, 0 if there is no complete line any more, or a negative errno.
static i64 next_line(Input *in, const u8 **line) {
    for (i64 seen = in->from;;) {
        for (; seen < in->to; seen++)
            if (in->b[seen] == '\n') {
                *line = in->b + in->from;
                i64 n = seen + 1 - in->from;
                in->from = seen + 1;
                return n;
            }
        seen -= in->from;
        if (in->cap > JOURNAL_CHUNK && in->to - in->from < JOURNAL_CHUNK) new_buffer(in, JOURNAL_CHUNK); // a long line is over
        else if (in->from > 0) {
            memmove(in->b, in->b + in->from, in->to - in->from);
            in->to -= in->from, in->from = 0;
        }
        if (in->to == in->cap) {
            i64 more = in->cap ? to_line_end(in) : JOURNAL_CHUNK; // one buffer of the right size: near the limit for memory there is no room for two
            if (more <= 0) return more;
            new_buffer(in, in->cap + more);
        }
        i64 room = in->cap - in->to, r;
        if (room > in->left) room = in->left;
        if (room > MAX_RW) room = MAX_RW;
        if (room == 0) return 0;
        do r = sys_read(in->fd, in->b + in->to, room);
        while (r == -E_INTR);
        if (r <= 0) return r;
        in->to += r, in->left -= r;
    }
}

static Str *where_is(Str *path, i64 line) { return rt_sprintf("%s line %d ", path, line); }

static void load_line(void *with, i64 line, JournalRec *recs, i64 n);

// A line with a large row or many, for the tables: a tree of it would take many times the memory of its rows, and a service
// that is near its limit would not start again. So it is read once to see that it is whole, and then row by row.
static Str *read_long(const u8 *s, i64 n, i64 off, Str *path, i64 no, void *with) {
    Line l = {.check = true};
    Str *e = read_line(s, n, off, where_is(path, no), &l);
    if (e || l.hdr) return e ? e : S("a second header");
    load_line(with, no, 0, 0); // it counts
    Parser p = {s, n, 0, 0};
    l = (Line){.with = with, .no = no};
    parse_line(&p, off, where_is(path, no), &l);
    return 0;
}

static Str *read_lines(Input *in, Str *path, JournalReader f, void *with, i64 *whole) {
    *whole = 0;
    for (i64 no = 1;; no++) {
        const u8 *s;
        i64 n = next_line(in, &s);
        if (n < 0) return path_error("read", path, n);
        if (n == 0) return 0;
        Str text = {n - 1, s};
        if (str_strip(&text)->len > 0) {
            Line l = {0};
            bool lng = f == load_line && n > LONG_LINE && no > 1;
            Str *e = lng ? read_long(s, n - 1, *whole, path, no, with) : read_line(s, n - 1, *whole, where_is(path, no), &l);
            if (e) return rt_sprintf("line %d is damaged: %s", no, e);
            if (l.hdr && no > 1) return rt_sprintf("line %d is damaged: a second header", no);
            if (!l.hdr && !lng) f(with, no, l.recs, l.n);
            if (l.recs) rt_free(l.recs, l.cap * sizeof(JournalRec)); // at once: a pointer that is left on the stack would keep all rows of the line
        }
        *whole += n;
        read_so_far = *whole;
    }
}

Str *journal_read(Str *path, i64 limit, JournalReader f, void *with, i64 *whole) {
    *whole = 0;
    Input in = {open_file(path, oflags(L_CLOEXEC, D_CLOEXEC)), 0, 0, 0, 0, limit < 0 ? INT64_MAX : limit};
    if (in.fd == -E_NOENT) return 0;
    if (in.fd < 0) return path_error("open", path, in.fd);
    Str *e = read_lines(&in, path, f, with, whole);
    sys_close(in.fd);
    return e;
}

// The schema in the first line of the file; without a header, or without a file, it has version 0.
static Str *file_schema(Str *path, StoredSchema *s) {
    Input in = {open_file(path, oflags(L_CLOEXEC, D_CLOEXEC)), 0, 0, 0, 0, INT64_MAX};
    if (in.fd == -E_NOENT) return 0;
    if (in.fd < 0) return path_error("open", path, in.fd);
    const u8 *p;
    i64 n = next_line(&in, &p);
    sys_close(in.fd);
    if (n < 0) return path_error("read", path, n);
    if (n == 0) return 0;
    Line l = {0};
    read_line(p, n, 0, where_is(path, 1), &l); // what is wrong with the line is said when all lines are read
    return l.hdr ? read_header(l.hdr, s) : 0;
}

// --- refusing to start ---

_Noreturn void journal_refuse(Str *text) {
    flushOut();
    rt_err_str(strCat(text, journal.anew ? S("The program did not start, but the data has been written in its new form.\n")
                                         : S("The program did not start and the data was not changed.\n")));
    sys_exit(1);
}

_Noreturn void journal_refuse_damaged(Str *path, Str *dir, Str *why) {
    journal_refuse(rt_sprintf("%s: %s\n    `zepto repair %s` writes a copy without the lines that cannot be read and says what it left out.\n",
                              path, why, dir));
}

// There is no memory for the rest of the file.
static _Noreturn void refuse_large(void) {
    rt_fail_hook = 0;
    rt_reserve(true); // for the text
    i64 fd = open_file(journal.path, oflags(L_CLOEXEC, D_CLOEXEC)), size = fd < 0 ? 0 : sys_call(62, 199, fd, 0, 2, 0, 0, 0);
    i64 part = size > read_so_far ? read_so_far * 100 / size : 100;
    u64 enough = rt_limit / 2 * 3; // in any case more than now
    Str *so_far = rt_sprintf("The file has %s, and nearly nothing of it could be read", rt_size_text((u64)(size > 0 ? size : 0)));
    if (part >= 2) { // before that it would be a guess
        u64 need = (u64)((f64)store_held() * (f64)size / (f64)(read_so_far + 1));
        if (enough < need / 2 * 3) enough = need / 2 * 3; // with room for requests
        so_far = part == 100 ? rt_sprintf("The tables hold %s", rt_size_text(store_held()))
                             : rt_sprintf("The first %d%% of the file fill %s in the tables, so all of it may need about %s", part, rt_size_text(store_held()), rt_size_text(need));
    } else if (size > 0 && enough < (u64)size * 3) enough = (u64)size * 3; // one long line, and what is read of it
    Str *advice = S("    The system has no more memory to give.\n");
    if (!rt_limit_is_off())
        advice = rt_sprintf("    Give it more, for example ZEPTO_MEMORY=%dM if the machine or the container has that much.\n", (i64)((enough + (1 << 26) - 1) >> 26 << 6));
    journal_refuse(rt_sprintf("%s: the data needs more memory than the program may use, %s.\n    %s.\n%s",
                              journal.path, rt_limit_text(), so_far, advice));
}

// With no room for requests nobody could even delete a row. Asked before the file is written anew: it must not be changed then.
void data_fits(void) {
    if (!rt_room_to_serve()) refuse_large();
}

// A failure on the way out of data_open: a row that is not what its table holds is a reason to refuse.
static void refuse_row(Str *msg) {
    if (rt_is_no_memory(msg)) refuse_large();
    if (!str_startswith(msg, S("JSON: "))) return;
    Str *path = journal.path;
    journal_refuse(rt_sprintf("%s: %s\n    the line can be read, but not as a row of its table: correct it or remove it by hand.\n", path,
                              str_removeprefix(msg, rt_sprintf("JSON: %s ", path))));
}

static void clashes_text(Buf *b, Clash *c, i64 n) { // all but the first
    for (i64 k = 1; k < n; k++) buf_str(b, rt_sprintf("    and rows %d and %d: `%s` (%s)\n", c[k].a, c[k].b, c[k].col, c[k].value));
}

static Str *one_of_them(TableDecl *d, Clash *c) {
    return rt_sprintf("change or delete one of them, for example:    migrate \"one %s\" (row: %s) { if row.id == %d { row.delete() } }\n", c->col, d->name, c->b);
}

void data_check(Str *path) {
    Buf notes = {0}; // said only if the program starts
    for (i64 i = 0; i < program->ntables; i++) {
        TableDecl *d = program->tables[i];
        Clash cs[MAX_CLASHES], *c = cs;
        i64 n = table_collisions(d, cs, true), id;
        if (n > 0) {
            buf_str(&notes, rt_sprintf("%s: rows %d and %d of `%s` have the same `%s` (%s), but the column is `unique` (%s): an earlier version of Zepto did not compare such values.\n",
                                       path, c->a, c->b, d->name, c->col, c->value, d->at));
            clashes_text(&notes, c, n);
            buf_c(&notes, "    the program starts with them, and no other row can get a value that is there; to end this message, ");
            buf_str(&notes, one_of_them(d, c));
        }
        n = table_collisions(d, cs, false);
        if (n > 0) {
            Buf b = {0};
            buf_str(&b, rt_sprintf("%s: rows %d and %d of `%s` have the same `%s` (%s), and ", path, c->a, c->b, d->name, c->col, c->value));
            if (str_find(c->col, S(", ")) >= 0) buf_str(&b, rt_sprintf("the table says `unique(%s)`", c->col));
            else buf_c(&b, "the column is `unique`");
            buf_str(&b, rt_sprintf(" (%s).\n", d->at));
            clashes_text(&b, c, n);
            buf_c(&b, "    "), buf_str(&b, one_of_them(d, c));
            journal_refuse(buf_done(&b));
        }
        Str *why, *fix;
        if (table_broken(d, &id, &why, &fix))
            journal_refuse(rt_sprintf("%s: row %d of `%s` breaks a rule of the table (%s): %s.\n"
                                      "    change the rule, or the rows, for example:    %s\n", path, id, d->name, d->at, why, fix));
    }
    if (notes.n) rt_err_str(buf_done(&notes));
}

// --- opening the data ---

// flock on a file or folder that is open: whether this program holds it now.
enum { SHARED = 1, ALONE = 2 };
static i64 hold(i64 fd, i64 how) { return sys_call(32, 131, fd, how | 4, 0, 0, 0, 0); } // LOCK_NB
static bool taken(i64 r) { return r == -(rt_os == 0 ? 11 : 35); } // EWOULDBLOCK

// A running server holds its data file as well as the folder. Its journal process holds only the folder.
static void hold_file(i64 fd) {
    for (i64 i = 0; i < 100 && taken(hold(fd, ALONE)); i++) sleep_ms(1); // a second program may be looking just now
}

static bool server_runs(Str *path) {
    i64 fd = open_file(path, oflags(L_CLOEXEC, D_CLOEXEC));
    if (fd < 0) return false;
    bool runs = taken(hold(fd, SHARED));
    sys_close(fd);
    return runs;
}

// This program is the only one that works on the folder: a second one would not see the changes of the first and would
// write over them. The lock ends with the program, however it ends. After kill -9 of a server its journal process still
// writes what it has, and holds the folder until then: that is worth waiting for, a server that runs is not.
static i64 *folders, nfolders; // that are locked
static void lock_folder(Str *dir, Str *path) {
    i64 fd = open_file(dir, oflags(L_CLOEXEC, D_CLOEXEC));
    if (fd < 0) failf("%s: %s", dir, rt_errno_text(-fd));
    i64 r;
    for (i64 i = 0; (r = hold(fd, ALONE)) < 0; i++) {
        if (!taken(r) || i == 500 || server_runs(path))
            journal_refuse(rt_sprintf("%s: another program is running on this data folder.\n    stop it first, or give this one a folder of its own\n", dir));
        sleep_ms(10);
    }
    i64 *all = rt_alloc(8 * (u64)(nfolders + 1), ATOMIC); // it stays open
    if (nfolders) memcpy(all, folders, 8 * (u64)nfolders);
    folders = all, folders[nfolders++] = fd;
}

typedef struct Loading {
    i64 lines;
    bool lenient; // rows of tables that are not there are left out
} Loading;

static void load_rec(void *with, i64 line, JournalRec *r) {
    Loading *l = with;
    TableDecl *t = table_named(r->table);
    if (t && r->row) table_load(t, r->row);
    else if (t) table_drop(t, r->id);
    else if (!l->lenient)
        failf("JSON: %s line %d is damaged: the header does not name the table `%s`", journal.path, line, r->table);
}

static void load_line(void *with, i64 line, JournalRec *recs, i64 n) {
    Loading *l = with;
    l->lines++;
    for (i64 i = 0; i < n; i++) load_rec(with, line, &recs[i]);
}

typedef struct Check {
    StoredSchema *s;
    i64 recs;
    Str *bad;
} Check;

static void check_line(void *with, i64 line, JournalRec *recs, i64 n) {
    Check *c = with;
    c->recs += n;
    for (i64 i = 0; i < n && c->s->version == 2 && !c->bad; i++) {
        bool named = false;
        for (i64 k = 0; k < c->s->ntables; k++) named = named || strEq(c->s->tables[k].name, recs[i].table);
        if (!named) c->bad = rt_sprintf("line %d is damaged: the header does not name the table `%s`", line, recs[i].table);
    }
}

void journal_warn_edited(SchemaChange *c) {
    for (i64 i = 0; i < c->nedited; i++) {
        Buf name = {0};
        json_add_str(&name, c->edited[i]->name);
        rt_err_str(rt_sprintf("%s: the migrate %s (%s) has changed since it ran on this data and will not run again; give it a new name to run it\n",
                              c->path, buf_done(&name), c->edited[i]->at));
    }
}

static i64 rows_in_tables(void) {
    i64 n = 0;
    for (i64 i = 0; i < program->ntables; i++) n += table_size(program->tables[i]);
    return n;
}

static bool mostly_history(void) { return !rec_no_compact && journal.lines - journal.tried > 2 * rows_in_tables() + 1000; }

// With the switch: a file that has just been written anew, from rows that are in the memory of this worker, is read into the shared memory.
static i64 share_file(Str *path, i64 size) {
    if (!workers_wanted()) return size;
    tables_share(journal.seq);
    Loading l = {0, false};
    i64 whole;
    Str *e = journal_read(path, size, load_line, &l, &whole);
    if (e || whole != size) failf("%s cannot be read again: %s", path, e ? e : S("it is shorter than it was written"));
    tables_shared();
    return size;
}

// Reads the file into the tables. Returns the length of what counts.
static i64 open_journal(Str *dir, Str *path) {
    remove_quietly(strCat(path, S(".new"))); // left by a start that was killed while it wrote the file anew
    remove_quietly(strCat(path, S(".keep")));
    StoredSchema *s = rt_alloc(sizeof(StoredSchema), SCAN);
    Str *e = file_schema(path, s);
    if (e) journal_refuse_damaged(path, dir, e);
    if (s->version > 2)
        journal_refuse(rt_sprintf("%s: the file was written by a newer Zepto (data format %d); this program reads format 2.\n", path, s->version));
    for (i64 i = 0; i < program->ntables; i++) // a table that the file does not know
        for (i64 k = 0; k < program->tables[i]->ncols; k++) table_may_double(program->tables[i], k, false);
    SchemaChange c = {program, dir, path, s, 0, 0, 0, 0};
    c.pending = rt_alloc(8 * (program->nmigrates + 1), SCAN), c.edited = rt_alloc(8 * (program->nmigrates + 1), SCAN);
    for (i64 i = 0; i < program->nmigrates; i++) {
        MigrateDecl *m = program->migrates[i];
        Ran *ran = 0;
        for (i64 k = 0; k < s->migrated.n && !ran; k++)
            if (strEq(s->migrated.m[k].name, m->name)) ran = &s->migrated.m[k];
        if (!ran) c.pending[c.npending++] = m;
        else if (!strEq(ran->hash, m->hash)) c.edited[c.nedited++] = m;
    }
    // Which of the migrates in the source have run cannot be told if their names were not recorded.
    bool named = s->migrated.n == 0 || s->migrated.m[0].name->len > 0;
    if (!named && c.npending > 0)
        journal_refuse(rt_sprintf("%s: this data was written by a preliminary build that did not record the names of the %d %c that ran on it.\n"
                                  "    remove from the source, for good, every migrate that has already run on this data (it cannot come back for this folder),\n"
                                  "    start the program once, and add new ones after that\n",
                                  path, s->migrated.n, s->migrated.n == 1 ? "migrate" : "migrates"));
    i64 whole;
    if (s->version == 2 && named && c.npending == 0 && strEq(schema_text(s), schema_text(schema_declared()))) {
        Loading l = {0, false};
        for (i64 i = 0; i < program->ntables; i++) // the file has the same columns
            for (i64 k = 0; k < program->tables[i]->ncols; k++) table_may_double(program->tables[i], k, true);
        if (workers_wanted()) tables_share(journal.seq);
        e = journal_read(path, -1, load_line, &l, &whole);
        if (e) journal_refuse_damaged(path, dir, e);
        if (workers_wanted()) tables_shared();
        for (i64 i = 0; i < program->ntables; i++) table_doubles(program->tables[i], false);
        data_check(path), data_fits();
        journal_warn_edited(&c);
        journal.lines = l.lines, journal.header = 0, journal.migrated = s->migrated;
        if (mostly_history()) whole = journal_rewrite(path, s->migrated, 0);
        return whole;
    }
    Check k = {s, 0, 0};
    e = journal_read(path, -1, check_line, &k, &whole);
    if (!e) e = k.bad;
    if (e) journal_refuse_damaged(path, dir, e);
    if (s->version != 0 || k.recs > 0) {
        if (!named) s->migrated.n = 0;
        whole = schema_change(&c);
        journal.anew = workers_wanted();
        return share_file(path, whole);
    }
    // A new folder: there is nothing to change, and every migrate counts as run.
    journal_kill("planned");
    RanList all = {program->nmigrates, rt_alloc((program->nmigrates + 1) * sizeof(Ran), SCAN)};
    for (i64 i = 0; i < program->nmigrates; i++) all.m[i] = (Ran){program->migrates[i]->name, program->migrates[i]->hash};
    return share_file(path, journal_rewrite(path, all, 0));
}

static void say_full(Str *path) {
    if (store_held() > rt_limit / 16 * 11) // of the 14 that they may have
        rt_err_str(rt_sprintf("%s: the tables hold %s now and may hold %s: %c can be added. The limit is %s.\n", path, rt_size_text(store_held()),
                              rt_size_text(rt_limit_grow), store_held() > rt_limit_grow ? "nothing" : "soon nothing", rt_limit_text()));
}

void data_open(Str *dir) {
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) {
        rt_fail_hook = 0, rt_fail_hook_frame = 0;
        if (journal.fd < 0) journal.open = true; // the folder below was taken and has no file: nothing may be answered as if it were stored
        rt_arena_on = arena;
        rethrow(e);
    }
    u64 ignore[4] = {1, 0, 0, 0}; // SIGXFSZ: a file that may not grow (ulimit -f) fails the write, and does not end the program
    if (rt_os == 0) sys_linux(134, 25, (i64)ignore, 0, 8, 0, 0);
    else sys_darwin(46, 25, (i64)ignore, 0, 0, 0, 0);
    tables_opened(), tables_serving(false);
    make_dirs(dir, 0700);
    for (i64 i = 0; i < program->ntables; i++)
        if (table_size(program->tables[i]) > 0) failf("rows were added to `%s` before serve() opened the data", program->tables[i]->name);
    if (tables_migrating && workers_wanted()) // the rows of the folder above are not shared yet, and those of this one would be
        fail(S("serve() inside a migrate runs only in one process: start once without ZEPTO_WORKERS"));
    data_close(); // a serve() that failed after it had opened its folder: that one is over. (One that is refused above changes nothing.)
    tables_empty();
    journal.fd = -1; // until its file is open
    jproc_close();   // a folder that was lost before it was open for good
    journal.done = journal.given = journal.seq, journal.moved = journal.anew = false, journal.tried = 0; // the journal process has no line for it, whatever a folder before has left
    Str *path = journal.path = path_join(dir, "tables.jsonl");
    if (workers_wanted()) // descriptors 0 to 2 must not be the lock or the data: the journal process closes them
        for (i64 fd; (fd = open_file(S("/dev/null"), oflags(L_RDWR, D_RDWR))) >= 0;)
            if (fd > 2) { sys_close(fd); break; }
    lock_folder(dir, path);
    jproc_start();
    i64 early = open_file(path, oflags(L_CLOEXEC, D_CLOEXEC)); // reading it can take a while
    if (early >= 0) hold_file(early);
    rt_fail_hook = refuse_row, rt_fail_hook_frame = &f;
    i64 size = open_journal(dir, path);
    rt_fail_hook = 0, rt_fail_hook_frame = 0;
    if (store_held() > rt_limit / 16 * 11) rt_limit_look();
    say_full(path);
    journal.fd = open_file(path, oflags(L_CREAT | L_RDWR | L_CLOEXEC, D_CREAT | D_RDWR | D_CLOEXEC));
    i64 r = journal.fd < 0 ? journal.fd : sys_truncate(journal.fd, size); // a half-written last line never happened
    if (r < 0) {
        if (journal.fd >= 0) sys_close(journal.fd), journal.fd = -1;
        failf("%s: %s", path, rt_errno_text(-r));
    }
    if (early >= 0) sys_close(early); // it may be another file by now
    hold_file(journal.fd);
    // What was read may be only in the memory of the system, if the program before was killed: nobody may see it before it
    // is on the disk, and the name of the file too, if that program was writing it anew.
    e = sync_file(journal.fd, path);
    if (!e) e = sync_folder(path);
    if (e) {
        sys_close(journal.fd), journal.fd = -1;
        fail(rt_sprintf("cannot store the data: %s", e));
    }
    journal.size = journal.done_size = size;
    journal.broken = false;
    journal.open = true;
    tables_serving(true);
    jproc_open(path, journal.fd, size, journal.seq);
    rt_try_leave(&f);
    rt_arena_on = arena;
}

// --- writing ---

void journal_row(JournalLine *l, TableDecl *t, i64 id, Row r) {
    buf_c(&l->b, l->b.n == 0 ? "[[" : ", [");
    json_add_str(&l->b, t->name), buf_c(&l->b, ", ");
    if (r) json_add_at(&l->b, t->row, (u64)r, 2); // as deep as the Go build counts: [[ before the row
    else buf_str(&l->b, rt_sprintf("%d", id));
    buf_c(&l->b, "]");
}

// Brings the file back to a length, so that no half-written line stays: the next one would be glued to it.
static bool cut_file(i64 size) {
#ifdef ZEPTO_RUNTIME_TESTS
    if (test_switch(S("ZEPTO_TEST_CUT"))) return rec_io(-5), !(journal.broken = true);
#endif
    if (sys_truncate(journal.fd, size) == 0) return jproc_cut(size), true;
    journal.broken = true;
    return false;
}

// After an fsync that failed: cuts off what was refused and makes that last, or a power loss could bring it back. The
// disk has proved that it holds data again if both succeed. (proofs/journal/Model.lean: repair) Nothing is with the journal
// process then: it has stopped at the error, or all that it got is on the disk.
static bool repair(void) {
    if (cut_file(journal.size)) journal.broken = sync_file(journal.fd, journal.path) != 0;
    if (!journal.broken) journal.moved = false, jproc_open(journal.path, journal.fd, journal.size, journal.seq);
    return !journal.broken;
}

void journal_end(JournalLine *l) { buf_c(&l->b, "]\n"); }

#ifdef ZEPTO_RUNTIME_TESTS
// ZEPTO_TEST_LINE=N: something is wrong with every N-th line, by turns: no memory before it is written, a full disk, and no memory to say so.
static i64 test_line(void) {
    static i64 calls, n = -1;
    if (n < 0) {
        Str *v = test_switch(S("ZEPTO_TEST_LINE"));
        n = v ? strToInt(v) : 0;
    }
    return n && ++calls % n == 0 ? calls / n % 3 + 1 : 0;
}
#else
static i64 test_line(void) { return 0; }
#endif

static i64 put_line(JournalLine *l) {
    i64 wrong = test_line();
    if (wrong == 1) fail(S("out of memory"));
    // An fsync that fails here is not reported again to data_sync, so none is tried while lines of others wait for theirs.
    if (journal.broken && (journal.done != journal.seq || !repair())) return -2;
    if (rec_run) rec_wrote(l->b.p, l->b.n);
    i64 r = !wrong ? jproc_put(l->b.p, l->b.n) : jproc_write() < 0 ? E_LOST : -28;
    if (r == E_LOST) return -2;
    if (r == E_GONE) {
        if (journal.moved && !cut_file(journal.size)) return -2;
        journal.moved = false;
        r = jproc_keep(l->b.p, l->b.n, journal.size);
        if (r == E_LOST) return -2;
        if (r == E_GONE && (r = write_fully(journal.fd, l->b.p, l->b.n)) >= 0) jproc_grown(journal.size + l->b.n);
    } else if (r == 0) journal.moved = true, journal.given = journal.seq + 1;
    if (r < 0) {
        cut_file(journal.size); // before a text is made: there may be no memory for it
        if (wrong == 3) fail(S("out of memory"));
        Str *e = path_error("write", journal.path, r);
        bool arena = rt_arena_on;
        rt_arena_on = false;
        journal.why = rt_sprintf("cannot store the data: %s", e);
        rt_arena_on = arena;
        return -1;
    }
    journal.size += l->b.n;
    journal.lines++, journal.seq++;
    if (rec_run) rec_stored(l->b.p, l->b.n);
    return journal.seq;
}

i64 journal_write(JournalLine *l) {
    if (!view_on) return put_line(l);
    TryFrame f; // the next version is not published yet: it goes, whatever ends this
    Str *e = rt_try_enter(&f);
    if (e) {
        commit_undo();
        rethrow(e);
    }
    i64 no = put_line(l);
    rt_try_leave(&f);
    return no;
}

// record.c, a recording is played back: a line that a run stored which the recording does not hold. 0, or what is wrong.
Str *journal_take(const u8 *line, i64 n) {
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Line l = {0};
    Str *e = read_line(line, n - 1, 0, S("the recording "), &l);
    if (!e) e = rt_try_enter(&f);
    if (!e) {
        Loading to = {0, true};
        load_line(&to, 0, l.recs, l.n);
        i64 r = write_whole(journal.fd, line, n);
        if (r < 0) fail(path_error("write", journal.path, r));
        journal.size += n;
        journal.lines++, journal.seq++;
        journal_compact();
        rt_try_leave(&f);
    }
    rt_arena_on = arena;
    return e;
}

// Makes the tables hold what the file holds.
static void reload_tables(void) {
    journal.tried = 0;
    i64 back = tables_back(journal.lost_from);
    if (back < 0) {
        rt_err_str(rt_sprintf("%s: there is no memory to undo what could not be stored\n", journal.path));
        sys_exit(1);
    }
    if (back) {
        journal.lines -= journal.lost_to - journal.lost_from + journal.header, journal.header = 0; // as many as reading would count
        return;
    }
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (!e) {
        tables_reset();
        Loading l = {0, true};
        i64 whole;
        // only so far: if the file could not be cut, lines that are lost still stand behind it
        e = journal_read(journal.path, journal.size, load_line, &l, &whole);
        if (e) fail(e);
        journal.lines = l.lines, journal.header = 0;
        rt_try_leave(&f);
        return;
    }
    rt_err_str(rt_sprintf("%s: cannot read the data back: %s\n", journal.path, e));
    sys_exit(1);
}

i64 data_sync(void) {
    jproc_turn(false);
    if (!journal.open || journal.done == journal.seq) return journal.seq;
    Str *e = 0;
    if (journal.done < journal.given) { // lines are with the journal process
        i64 err;
        bool sync;
        jproc_go(journal.given);
        journal.done = jproc_done(&journal.done_size, &err, &sync);
        if (err) {
            e = sync ? sync_error(journal.path, err) : path_error("write", journal.path, err);
            sys_fsync(journal.fd); // Linux tells each descriptor once of a failed write: this one is told now
        } else if (journal.done < journal.given || journal.done == journal.seq) return journal.done;
    }
    i64 r = e ? 0 : jproc_write();
    if (r < 0) e = path_error("write", journal.path, r);
    if (!e) e = sync_file(journal.fd, journal.path);
    if (!e) {
        journal.done = journal.seq, journal.done_size = journal.size;
        return journal.done;
    }
    // The disk did not take the lines. Go back to what it holds. Routes that change something answer 503 until a write
    // succeeds.
    bool arena = rt_arena_on;
    rt_arena_on = false;
    rt_err_str(rt_sprintf("%s: cannot store the data: %s\n", journal.path, e));
    journal.size = journal.done_size;
    journal.lost_from = journal.done, journal.lost_to = journal.seq;
    journal.seq++; // what is read from here on is what the disk holds
    journal.done = journal.given = journal.seq, journal.broken = true;
    jproc_forget();
    repair(); // before anybody is told that a change did not happen
    journal.losses++;
    reload_tables();
    rt_arena_on = arena;
    return -1;
}

i64 data_losses(void) { return journal.losses; }

bool data_lost(i64 no) { return no > journal.lost_from && no <= journal.lost_to; }

bool data_wait(i64 *no) {
    if (!journal.open || journal.done >= journal.given) return false;
    i64 size, err;
    bool sync;
    jproc_go(journal.given), jproc_settle();
    *no = jproc_done(&size, &err, &sync);
    return !err && *no > journal.done;
}

// After data_sync has given -1: the lost lines could not be cut off for good, a power loss may bring them back. Then nobody
// can say that a change did not happen: such a request gets no answer (proofs/journal/Theorems.lean: refused_stays).
bool data_in_doubt(void) { return journal.broken; }

i64 data_fd(void) { return journal.open ? jproc_fd() : -1; }
bool data_rest(void) { return jproc_turn(journal.open), jproc_rest(); }
void data_news(void) { jproc_news(); }
void data_settle(void) { jproc_settle(); }

// In a process that is forked while the folder is open: the lock ends when the last one that has the file closes it, and the journal
// process ends when nobody has its socket any more.
void data_not_mine(void) {
    if (!journal.open) return;
    jproc_not_mine();
    sys_close(journal.fd);
    while (nfolders) sys_close(folders[--nfolders]);
    journal.open = false;
}

void data_close(void) {
    if (!journal.open) return;
    jproc_settle(), jproc_close();
    journal.open = false;
    sys_fsync(journal.fd);
    sys_close(journal.fd);
}

// --- writing the file anew ---

typedef struct Output {
    Str *path;
    i64 fd, n;
    Buf b;
} Output;

static i64 rewriting = -1; // the new file, while it is written

static void put_out(Output *o) {
    i64 r = write_fully(o->fd, o->b.p, o->b.n);
    if (r < 0) fail(str_removeprefix(path_error("write", o->path, r), S("write "))); // "path: text", as files.c says it
    o->n += o->b.n, o->b.n = 0;
}

i64 journal_rewrite(Str *path, RanList migrated, void (*keep)(Str *path)) {
    Output o = {strCat(path, S(".new")), 0, 0, {0}};
    o.fd = open_file(o.path, oflags(L_CREAT | L_TRUNC | L_WRONLY | L_CLOEXEC, D_CREAT | D_TRUNC | D_WRONLY | D_CLOEXEC));
    if (o.fd < 0) failf("%s: %s", o.path, rt_errno_text(-o.fd));
    rewriting = o.fd;
    buf_str(&o.b, header_line(migrated));
    for (i64 i = 0; i < program->ntables; i++) {
        TableDecl *t = program->tables[i];
        buf_c(&o.b, "[["), json_add_str(&o.b, t->name), buf_str(&o.b, rt_sprintf(", %d]]\n", table_last(t)));
        for (Row r = 0; (r = table_stored(t, r ? (i64)r[0] : 0, !r));) {
            buf_c(&o.b, "[["), json_add_str(&o.b, t->name), buf_c(&o.b, ", ");
            json_add(&o.b, t->row, (u64)r, true);
            buf_c(&o.b, "]]\n");
            if (o.b.n >= 1 << 20) put_out(&o);
        }
        if (i == 0) put_out(&o), journal_kill("half-written");
    }
    put_out(&o);
    i64 r = sys_fsync(o.fd);
    if (r < 0) failf("%s: %s", o.path, rt_errno_text(-r));
    sys_close(o.fd);
    rewriting = -1;
    journal_kill("written");
    if (keep) keep(path);
    journal_kill("kept");
    r = sys_rename(cpath(o.path), cpath(path));
    if (r < 0) failf("rename %s %s: %s", o.path, path, rt_errno_text(-r));
    journal.header = 1, journal.lines = journal.header + program->ntables + rows_in_tables(), journal.tried = 0, journal.migrated = migrated;
    journal_kill("renamed");
    Str *e = sync_folder(path);
    if (e) { // after a power loss the old file could be back, without what is promised from here on
        rt_err_str(rt_sprintf("cannot store the data: %s\n", e));
        sys_exit(1);
    }
    return o.n;
}

// The new file holds every change, also those that no fsync covers yet, and it is on the disk before it takes the place.
void journal_compact(void) {
    if (!journal.open || !mostly_history()) return;
    if (rec_on && rec_compact()) { // it is recorded that there was no room
        journal.tried = journal.lines;
        return;
    }
    jproc_settle();
    bool arena = rt_arena_on;
    rt_arena_on = false;
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) { // no room for a second file: go on with the old one, and try again later
        if (rewriting >= 0) sys_close(rewriting), rewriting = -1;
        remove_quietly(strCat(journal.path, S(".new")));
        journal.tried = journal.lines;
        rt_arena_on = arena;
        if (rec_on) rec_compacted(e);
        return;
    }
    i64 n = journal_rewrite(journal.path, journal.migrated, 0);
    rt_try_leave(&f);
    if (rec_on) rec_compacted(0);
    i64 fd = open_file(journal.path, oflags(L_RDWR | L_CLOEXEC, D_RDWR | D_CLOEXEC)), r = fd;
    if (fd >= 0) r = sys_truncate(fd, n);
    if (r < 0) { // everything that was promised is in the new file
        rt_err_str(rt_sprintf("%s: open %s: %s\n", journal.path, journal.path, rt_errno_text(-r)));
        sys_exit(1);
    }
    hold_file(fd);
    sys_close(journal.fd);
    journal.fd = fd, journal.size = journal.done_size = n, journal.done = journal.given = journal.seq;
    journal.moved = false;
    jproc_open(journal.path, fd, n, journal.seq);
    rt_arena_on = arena;
}
