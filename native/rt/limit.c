// The limit for the memory of the program.
//
// ZEPTO_MEMORY=512M sets it and ZEPTO_MEMORY=off takes it away. Without it the limit is 75% of the memory of the cgroup (a
// container, a unit of systemd), or of the machine. gc.c counts what the heap, the requests and the tables have from the
// system (rt_held) and compares only where one of them asks the system for more:
//   - The heap may take all of it while a route runs, and an eighth more for the server itself: it has to answer when a
//     route has used up everything.
//   - The tables stop growing an eighth before it: when they are full, routes that read still have room, and those that
//     delete too, which need some for what an undo would bring back. Reading the data at the start may use all of it.
//     A delete also needs the indexes of the columns that refer to its table: they are made while half is free, and who finds
//     no room for an index goes through all rows (table.c: index_ahead, row_scan).
//   - One request may hold a quarter (gc.c: rt_gc_from finds out what only the running route holds).
// Who finds no room collects, gives back what is not used, and only then fails: 500, and the changes of the route are undone.
//
// Most programs are small. Up to LOOK bytes nobody asks, and nothing is read from the system at the start.
// Nothing here allocates: it runs in the middle of an allocation.
#include "limit.h"
#include "files.h"
#include "strings.h"
#include "sys.h"

#define LOOK ((u64)12 << 20)
#define LEAST ((u64)32 << 20)
#define NONE ((u64)1 << 60)

extern char **rt_envp;
void rt_err_str(Str *s);
u64 rt_limit = LOOK, rt_limit_one = LOOK, rt_limit_grow = LOOK;
static bool looked;
static u64 whole;     // what the 75% are of
static bool of_group; // of a cgroup, not of the machine
static const char *setting;

static void set(u64 limit) { looked = true, rt_limit = limit, rt_limit_one = limit / 4, rt_limit_grow = limit - limit / 8; }

static bool starts(const char *s, const char *with) {
    while (*with)
        if (*s++ != *with++) return false;
    return true;
}

static _Noreturn void bad_setting(void) {
    rt_err_str(rt_sprintf("ZEPTO_MEMORY=%c is not a size of at least 32M: write for example ZEPTO_MEMORY=512M or ZEPTO_MEMORY=4G, or ZEPTO_MEMORY=off for no limit\n", setting));
    sys_exit(2);
}

void rt_limit_init(void) {
    for (char **e = rt_envp; e && *e; e++) {
        if (!starts(*e, "ZEPTO_MEMORY=") || !(*e)[13]) continue;
        const char *s = setting = *e + 13;
        set(NONE);
        if (s[0] == 'o' && s[1] == 'f' && s[2] == 'f' && !s[3]) return;
        u64 n = 0;
        if (*s < '0' || *s > '9') bad_setting();
        for (; *s >= '0' && *s <= '9'; s++)
            if ((n = n * 10 + (u64)(*s - '0')) > NONE) bad_setting();
        i64 shift = *s == 'K' || *s == 'k' ? 10 : *s == 'M' || *s == 'm' ? 20 : *s == 'G' || *s == 'g' ? 30 : 0;
        if (s[shift ? 1 : 0] || n > NONE >> shift || n << shift < LEAST) bad_setting();
        set(n << shift);
        return;
    }
}

// --- how much memory there is ---

static i64 read_small(const char *path, char *b, i64 size) { // the length, or 0
    i64 fd = sys_open(path, oflags(L_CLOEXEC, D_CLOEXEC), 0), n = 0, r;
    if (fd < 0) return 0;
    while (n < size - 1 && (r = sys_read(fd, (u8 *)b + n, size - 1 - n)) > 0) n += r;
    sys_close(fd);
    b[n] = 0;
    return n;
}

static u64 number(const char *s) { // the first number of a text; NONE if it begins with another word ("max")
    while (*s == ' ') s++;
    if (*s < '0' || *s > '9') return NONE;
    u64 n = 0;
    for (; *s >= '0' && *s <= '9' && n < NONE; s++) n = n * 10 + (u64)(*s - '0');
    return n < NONE ? n : NONE;
}

// The smallest limit of a cgroup and of those that it is in. In a container the path that the system names may belong to the
// world outside: then only the root counts, which is the container's own.
static u64 group_limit(const char *root, const char *path, i64 len, const char *file) {
    char p[600], b[64];
    u64 least = NONE;
    i64 r = 0;
    while (root[r]) p[r] = root[r], r++;
    if (len > (i64)sizeof p - r - 40) len = 0;
    memcpy(p + r, path, (u64)len);
    for (;;) {
        while (len > 0 && p[r + len - 1] == '/') len--;
        i64 k = r + len;
        p[k++] = '/';
        for (i64 i = 0; (p[k] = file[i]); i++) k++;
        if (read_small(p, b, sizeof b)) {
            u64 n = number(b);
            if (n < least) least = n;
        }
        if (len <= 0) return least;
        while (len > 0 && p[r + len - 1] != '/') len--;
    }
}

static u64 linux_group(void) {
    char b[4096];
    u64 least = NONE;
    if (!read_small("/proc/self/cgroup", b, sizeof b)) return NONE;
    for (char *l = b; *l;) { // "0::/a/b" (version 2) or "7:cpu,memory:/a/b"
        char *end = l, *names = 0, *path = 0;
        for (; *end && *end != '\n'; end++)
            if (*end == ':' && !path) {
                if (!names) names = end + 1;
                else path = end + 1;
            }
        if (path) {
            bool memory = false;
            for (char *n = names; n < path - 1; n++)
                memory = memory || ((n == names || n[-1] == ',') && starts(n, "memory") && (n[6] == ',' || n[6] == ':'));
            u64 n = NONE;
            if (names == path - 1) n = group_limit("/sys/fs/cgroup", path, end - path, "memory.max");
            else if (memory) n = group_limit("/sys/fs/cgroup/memory", path, end - path, "memory.limit_in_bytes");
            if (n < least) least = n;
        }
        l = *end ? end + 1 : end;
    }
    return least;
}

static u64 machine(void) {
    if (rt_os == 0) {
        char b[256];
        i64 n = read_small("/proc/meminfo", b, sizeof b);
        for (i64 i = 0; i < n; i++)
            if ((i == 0 || b[i - 1] == '\n') && starts(b + i, "MemTotal:")) {
                u64 kb = number(b + i + 9);
                return kb < NONE >> 10 ? kb << 10 : NONE;
            }
        return NONE;
    }
    i32 name[2] = {6, 24}; // CTL_HW, HW_MEMSIZE
    u64 bytes = 0, size = 8;
    return sys_darwin(202, (i64)name, 2, (i64)&bytes, (i64)&size, 0, 0) < 0 || !bytes ? NONE : bytes;
}

bool rt_limit_look(void) {
    if (looked) return false;
    whole = machine();
    u64 group = rt_os == 0 ? linux_group() : NONE;
    if (group < whole) whole = group, of_group = true;
    u64 l = whole == NONE ? NONE : whole / 4 * 3;
    set(l < LEAST ? LEAST : l);
    return true;
}

// --- saying it ---

Str *rt_size_text(u64 bytes) {
    if (bytes < (u64)10 << 30) return rt_sprintf("%d MB", (i64)((bytes + (1 << 19)) >> 20));
    return rt_sprintf("%d GB", (i64)((bytes + (1 << 29)) >> 30));
}

bool rt_limit_is_off(void) { return rt_limit >= NONE; }
bool rt_is_no_memory(Str *msg) { return msg->len >= 13 && !memcmp(msg->p, "out of memory", 13); } // makes nothing: there may be no room

Str *rt_limit_words; // a playback has other limits than this machine gives (record.c)
Str *rt_limit_text(void) {
    if (rt_limit_words) return rt_limit_words;
    if (setting) return rt_sprintf("ZEPTO_MEMORY=%c", setting);
    return rt_sprintf("%s: 75%% of the %s of this %c, unless ZEPTO_MEMORY sets another", rt_size_text(rt_limit), rt_size_text(whole), of_group ? "container" : "machine");
}
