// The memory that the workers share (shared.h): pages of 16 KB. A page has blocks of one size and a bit for each of them; larger
// blocks are runs of pages, and free runs that touch each other become one.
//
//   Head, words of others | notes | a Page for each page | the pages
//
// Only the range of addresses is reserved at the start; the system gives memory for what is written.
#include "shared.h"
#include "sys.h"

u8 *shared_base;
u64 shared_bytes;
i64 shared_shift;

enum { SPAGE = 16 << 10, SMALL = SPAGE / 2, CLASSES = 39, BINS = 32, HEAD = 64 << 10, CALM = 64 };

typedef struct Word { // a word that is noted once in each commit
    u64 v, noted;
} Word;

typedef struct Note {
    u64 at, was; // the place counts from the beginning of the memory
} Note;

typedef struct Head {
    u64 attempt; // each commit has another number, also those that failed
    u64 version; // that this commit will publish
    u64 notes;   // how many there are; 0 between commits
    Word used; // bytes in blocks
    u64 top;   // the pages from here on nobody ever had. It is not taken back with a commit: the system has given them all the same
    u64 gone;  // so many of the pages before that have gone back to the system. The same holds for it
    u64 marks; // 1 while `gone` and the marks of the pages do not fit together: for a writer that dies while others go on. Today all end with it
    Word room[CLASSES]; // the first page of this size that has a free block
    Word runs[BINS];    // the first free run of 2^i pages or more, but fewer than twice as many
} Head;

typedef struct Page {
    u64 bits[8]; // one for each block that is taken, and for those that there is no room for
    u64 links;   // in the list of its size, or of free runs: the next page, and << 32 the one before
    u64 what;    // kind, << 8 size class, << 16 how many blocks are taken, << 32 how many pages
    u64 noted;   // links and what are noted in this attempt
    u64 gone;    // 1: free, and the system has it
    u64 none[4];
} Page;

// Of a run only the first and the last page say what it is.
enum { INSIDE, FREE, FREE_END, BLOCKS, LARGE };
#define KIND(w) ((w) & 0xFF)
#define CLASS(w) ((w) >> 8 & 0xFF)
#define LIVE(w) ((w) >> 16 & 0xFFFF)
#define PAGES(w) ((w) >> 32)
#define NEXT(l) ((l) & 0xFFFFFFFF)
#define PREV(l) ((l) >> 32)

// Sizes: in steps of at most an eighth, and those of which most fit into a page. The nodes of trees.c have 512, 528, 816 and up to 1,088.
static const u16 sizes[CLASSES] = {32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 256, 288, 320, 352, 384, 448, 512, 528,
                                   576, 640, 704, 768, 816, 896, 960, 1024, 1088, 1248, 1488, 1632, 2048, 2336, 2720, 3264, 4096, 5456, 8192};
static u8 class_of[SMALL / 16 + 1];

// All of these are addresses to write; every worker has them from the start.
static Head *head;
static Note *notes;
static Page *pages; // the first one is never used, so 0 means none
static u8 *data;
static u64 npages, most_notes;
static u64 may_come; // so many pages may still come from the system
static bool in_commit;
static u64 *last; // the word that was noted last

#ifdef SHARED_TEST
void shared_step(void); // before each store that the others would see
#else
#define shared_step() ((void)0)
#endif
#define ORDER() __asm__ volatile("" ::: "memory") // who looks at it after a death sees all stores up to one instruction, and none after it

static _Noreturn void damaged(const char *what) {
    static const char text[] = "error: the memory of the tables is damaged: ";
    sys_write(2, (const u8 *)text, sizeof text - 1);
    i64 n = 0;
    while (what[n]) n++;
    sys_write(2, (const u8 *)what, n);
    sys_write(2, (const u8 *)"\n", 1);
    sys_exit(70);
}

// --- notes ---

static bool calm(void) { return head->notes + CALM <= most_notes; } // what follows never needs more

static void note(u64 *at) {
    if (at == last) return;
    u64 n = head->notes;
    shared_step();
    notes[n] = (Note){(u64)((u8 *)at - (u8 *)head), *at};
    ORDER();
    shared_step();
    head->notes = n + 1;
    ORDER();
    last = at;
}

static void put(u64 *at, u64 v) { // it is noted
    shared_step();
    *at = v;
}

static void set(Word *w, u64 v) {
    if (w->noted != head->attempt) {
        note(&w->v);
        put(&w->noted, head->attempt);
    }
    put(&w->v, v);
}

static Page *page(u64 pg) { // to change its links or what it is
    Page *p = &pages[pg];
    if (p->noted != head->attempt) {
        note(&p->links);
        note(&p->what);
        put(&p->noted, head->attempt);
    }
    return p;
}

bool shared_busy(void) { return head->notes > most_notes / 2; }

bool shared_note(u64 *word) {
    if (!calm()) return false;
    note(word);
    return true;
}

void shared_begin(u64 version) {
    if (head->notes) damaged("a commit begins in another one");
    in_commit = true;
    last = 0;
    head->version = version;
    head->attempt++;
    ORDER();
}

void shared_done(void) {
    ORDER();
    shared_step();
    head->notes = 0;
    ORDER();
    in_commit = false;
}

static void set_gone(u64 pg, u64 n, u64 gone) { // the others see `marks` as long as it is not done
    put(&head->marks, 1);
    ORDER();
    for (u64 i = pg; i < pg + n; i++)
        if (pages[i].gone != gone) put(&pages[i].gone, gone), put(&head->gone, gone ? head->gone + 1 : head->gone - 1);
    ORDER();
    put(&head->marks, 0);
}

void shared_repair(u64 published) {
    if (published < head->version) // the last one first: a word that was noted twice gets its oldest value
        for (u64 n = head->notes; n-- > 0;) put((u64 *)((u8 *)head + notes[n].at), notes[n].was);
    if (head->marks) {
        u64 n = 0;
        for (u64 pg = 1; pg < head->top; pg++) n += pages[pg].gone;
        put(&head->gone, n);
        ORDER();
        put(&head->marks, 0);
    }
    shared_done();
}

// --- lists of pages ---

static void push(Word *list, u64 pg) {
    Page *p = page(pg);
    u64 next = list->v;
    put(&p->links, next);
    if (next) {
        Page *q = page(next);
        put(&q->links, NEXT(q->links) | pg << 32);
    }
    set(list, pg);
}

static void pull(Word *list, u64 pg) {
    u64 next = NEXT(pages[pg].links), prev = PREV(pages[pg].links);
    if (next) {
        Page *q = page(next);
        put(&q->links, NEXT(q->links) | prev << 32);
    }
    if (prev) {
        Page *q = page(prev);
        put(&q->links, next | PREV(q->links) << 32);
    } else set(list, next);
}

// --- pages that the system has ---

static void advise(u64 pg, u64 n, i64 what) { sys_call(233, 75, (i64)(data + pg * SPAGE), (i64)(n * SPAGE), what, 0, 0, 0); }

static void come_back(u64 pg, u64 n) {
    u64 end = pg + n < head->top ? pg + n : head->top;
    for (u64 i = pg, k; i < end; i += k) {
        for (k = 1; i + k < end && pages[i + k].gone == pages[i].gone; k++) {}
        if (!pages[i].gone) continue;
        if (rt_os) advise(i, k, 8); // MADV_FREE_REUSE: macOS counts them again
        set_gone(i, k, 0);
    }
}

bool shared_in_commit(void) { return in_commit; }

void shared_shrink(u64 keep) {
    if (!head || in_commit) return;
    u64 free = shared_free() / SPAGE, stay = (keep + SPAGE - 1) / SPAGE, most = free > stay ? free - stay : 0; // so many may go
    for (Word *b = head->runs + BINS; most && b-- > head->runs + 2;) // the long ones first, and none of less than 64 KB
        for (u64 pg = b->v; pg; pg = NEXT(pages[pg].links)) {
            u64 end = pg + PAGES(pages[pg].what);
            if (end > head->top) end = head->top;
            for (u64 i = pg, k; most && i < end; i += k) {
                for (k = 1; i + k < end && pages[i + k].gone == pages[i].gone; k++) {}
                if (pages[i].gone) continue;
                if (k > most) k = most;
                most -= k;
                advise(i, k, rt_os ? 7 : 9); // MADV_FREE_REUSABLE, MADV_REMOVE
                set_gone(i, k, 1);
            }
        }
}

// --- runs of pages ---

static Word *bin(u64 n) { return &head->runs[63 - __builtin_clzll(n)]; }

static void free_run(u64 pg, u64 n) { // it is in no list, and does not touch another free one
    put(&page(pg + n - 1)->what, FREE_END | n << 32);
    put(&page(pg)->what, FREE | n << 32);
    push(bin(n), pg);
}

static u64 to_come(u64 pg, u64 n) { // so many of these pages the system has. It does not count on when they are more than may come
    u64 end = pg + n, k = end <= head->top ? 0 : pg < head->top ? end - head->top : n;
    if (end > head->top) end = head->top;
    for (; head->gone && pg < end && k <= may_come; pg++) k += pages[pg].gone;
    return k;
}

static bool suits(u64 pg, u64 n) { return PAGES(pages[pg].what) >= n && to_come(pg, n) <= may_come; }

static u64 take_run(u64 n) { // 0: there is none
    Word *own = bin(n);
    u64 at = own->v, pg = 0;
    for (i64 tries = 32; at && tries && !suits(at, n); tries--) at = NEXT(pages[at].links);
    if (at && suits(at, n)) pg = at;
    for (Word *b = own + 1; !pg && b < head->runs + BINS; b++) // here all are long enough
        for (pg = b->v; pg && !suits(pg, n);) pg = NEXT(pages[pg].links);
    for (; !pg && at; at = NEXT(pages[at].links)) // the rest of the first list
        if (suits(at, n)) pg = at;
    if (!pg) return 0;
    u64 come = to_come(pg, n);
    if (come) {
        may_come -= come;
        if (head->gone) come_back(pg, n);
        if (pg + n > head->top) head->top = pg + n;
    }
    u64 has = PAGES(pages[pg].what);
    pull(bin(has), pg);
    if (has > n) free_run(pg + n, has - n);
    return pg;
}

static void give_run(u64 pg, u64 n) {
    u64 before = pages[pg - 1].what, after = pg + n < npages ? pages[pg + n].what : INSIDE;
    if (KIND(after) == FREE) pull(bin(PAGES(after)), pg + n), n += PAGES(after);
    if (KIND(before) == FREE || KIND(before) == FREE_END) pg -= PAGES(before), n += PAGES(before), pull(bin(PAGES(before)), pg);
    free_run(pg, n);
}

// --- blocks ---

static u64 new_page(u64 c) {
    u64 pg = take_run(1);
    if (!pg) return 0;
    Page *p = page(pg);
    u64 n = SPAGE / sizes[c];
    for (u64 i = 0; i < 8; i++, n -= n < 64 ? n : 64) {
        note(&p->bits[i]);
        put(&p->bits[i], n < 64 ? ~(u64)0 << n : 0);
    }
    put(&p->what, BLOCKS | c << 8 | (u64)1 << 32);
    push(&head->room[c], pg);
    return pg;
}

void *shared_take(u64 size) {
    if (!calm() || size > npages * SPAGE) return 0;
    if (size > SMALL) {
        u64 n = (size + SPAGE - 1) / SPAGE, pg = take_run(n);
        if (!pg) return 0;
        put(&page(pg + n - 1)->what, INSIDE);
        put(&page(pg)->what, LARGE | n << 32);
        set(&head->used, head->used.v + n * SPAGE);
        return data + pg * SPAGE;
    }
    u64 c = class_of[(size + 15) / 16], pg = head->room[c].v;
    if (!pg && !(pg = new_page(c))) return 0;
    Page *p = page(pg);
    u64 *w = p->bits;
    while (*w == ~(u64)0) w++;
    u64 b = (u64)__builtin_ctzll(~*w);
    note(w);
    put(w, *w | (u64)1 << b);
    put(&p->what, p->what + ((u64)1 << 16));
    if (LIVE(p->what) == SPAGE / sizes[c]) pull(&head->room[c], pg);
    set(&head->used, head->used.v + sizes[c]);
    return data + pg * SPAGE + ((u64)(w - p->bits) * 64 + b) * sizes[c];
}

static u64 page_of(const void *at) {
    u64 pg = (u64)((const u8 *)to_write(at) - data) / SPAGE;
    if (!is_shared(at) || !pg || pg >= npages) damaged("a block lies outside");
    return pg;
}

bool shared_give(const void *at) {
    if (!calm()) return false;
    u64 pg = page_of(at), in = (u64)((u8 *)to_write(at) - data) % SPAGE, what = pages[pg].what;
    if (KIND(what) == LARGE && !in) {
        give_run(pg, PAGES(what));
        set(&head->used, head->used.v - PAGES(what) * SPAGE);
        return true;
    }
    u64 c = CLASS(what), i = in / sizes[c], *w = &pages[pg].bits[i / 64], bit = (u64)1 << i % 64;
    if (KIND(what) != BLOCKS || in % sizes[c] || !(*w & bit)) damaged("a block is freed that is not there");
    Page *p = page(pg);
    note(w);
    put(w, *w & ~bit);
    put(&p->what, what - ((u64)1 << 16));
    if (LIVE(what) == SPAGE / sizes[c]) push(&head->room[c], pg);
    else if (LIVE(what) == 1 && p->links) pull(&head->room[c], pg), give_run(pg, 1); // the only one of its size stays, also without blocks
    set(&head->used, head->used.v - sizes[c]);
    return true;
}

u64 shared_size(const void *at) {
    u64 what = pages[page_of(at)].what;
    return KIND(what) == LARGE ? PAGES(what) * SPAGE : sizes[CLASS(what)];
}

u64 shared_used(void) { return head->used.v; }
u64 shared_free(void) {
    u64 n = 0;
    for (Word *b = head->runs; b < head->runs + BINS; b++)
        for (u64 pg = b->v; pg; pg = NEXT(pages[pg].links)) {
            u64 end = pg + PAGES(pages[pg].what);
            if (pg < head->top) n += (end < head->top ? end : head->top) - pg;
        }
    return (n - head->gone) * SPAGE;
}
u64 shared_held(void) { return (head->top - head->gone) * SPAGE; }
void shared_most(u64 more) { may_come = more / SPAGE; }

// --- the start ---

static bool ok(i64 r) { return r >= 0 || r < -4096; }

// The same memory at two addresses, the first one only to read.
static bool map_twice(u64 bytes, i64 *read, i64 *write) {
    if (rt_os == 0) {
        i64 r = sys_linux(222, 0, (i64)bytes, 3, 0x4021, -1, 0); // MAP_SHARED|MAP_ANONYMOUS|MAP_NORESERVE
        if (!ok(r)) return false;
        i64 w = sys_linux(216, r, 0, (i64)bytes, 1, 0, 0); // mremap with an old size of 0 maps shared memory once more
        // MADV_DONTDUMP: a worker that crashes would write all tables into its core file. A child has both settings from here.
        if (!ok(w) || sys_linux(226, r, (i64)bytes, 1, 0, 0, 0) < 0 || sys_linux(233, r, (i64)bytes, 16, 0, 0, 0) < 0 || sys_linux(233, w, (i64)bytes, 16, 0, 0, 0) < 0) {
            sys_linux(215, r, (i64)bytes, 0, 0, 0, 0);
            if (ok(w)) sys_linux(215, w, (i64)bytes, 0, 0, 0, 0);
            return false;
        }
        *read = r, *write = w;
        return true;
    }
    char name[24] = "/zepto-";
    u64 pid = (u64)sys_darwin(20, 0, 0, 0, 0, 0, 0);
    for (i64 i = 7; i < 23; i++, pid >>= 4) name[i] = "0123456789abcdef"[pid & 15];
    sys_darwin(267, (i64)name, 0, 0, 0, 0, 0);                    // shm_unlink, in case somebody with this number died here
    i64 fd = sys_darwin(266, (i64)name, 0xA02, 0600, 0, 0, 0);    // shm_open, O_RDWR|O_CREAT|O_EXCL
    if (fd < 0) return false;
    sys_darwin(267, (i64)name, 0, 0, 0, 0, 0);
    bool good = sys_darwin(201, fd, (i64)bytes, 0, 0, 0, 0) >= 0; // ftruncate
    i64 r = good ? sys_darwin(197, 0, (i64)bytes, 1, 1, fd, 0) : -1, w = good ? sys_darwin(197, 0, (i64)bytes, 3, 1, fd, 0) : -1;
    sys_darwin(6, fd, 0, 0, 0, 0, 0);
    if (!ok(r) || !ok(w)) {
        if (ok(r)) sys_munmap((void *)r, bytes);
        if (ok(w)) sys_munmap((void *)w, bytes);
        return false;
    }
    *read = r, *write = w;
    return true;
}

bool shared_open(u64 bytes) {
    i64 r, w;
    bytes = (bytes < 16 << 20 ? 16 << 20 : bytes) & ~(u64)(SPAGE - 1);
    if (!map_twice(bytes, &r, &w)) return false;
    shared_base = (u8 *)r, shared_bytes = bytes, shared_shift = w - r;
    head = (Head *)w;
    notes = (Note *)(w + HEAD);
    u64 for_notes = bytes / 8 & ~(u64)(SPAGE - 1);
    most_notes = for_notes / sizeof(Note);
    pages = (Page *)(w + HEAD + (i64)for_notes);
    npages = (bytes - HEAD - for_notes) / (SPAGE + sizeof(Page));
    data = (u8 *)w + bytes - npages * SPAGE;
    for (u64 i = 0, c = 0; i <= SMALL / 16; i++) {
        while (sizes[c] < i * 16) c++;
        class_of[i] = (u8)c;
    }
    head->top = 1, may_come = ~(u64)0 / SPAGE;
    shared_begin(1);
    free_run(1, npages - 1);
    shared_done();
    return true;
}

void shared_only_read(void) {
    if (head) sys_munmap((u8 *)head + HEAD, shared_bytes - HEAD);
}

void shared_close(void) {
    if (!head) return;
    sys_munmap(shared_base, shared_bytes), sys_munmap(shared_base + shared_shift, shared_bytes);
    head = 0, shared_base = 0, shared_bytes = 0;
}

void *shared_area(void) {
    _Static_assert(sizeof(Head) <= HEAD - SHARED_AREA, "the words of others have no room");
    return (u8 *)head + HEAD - SHARED_AREA;
}

// --- for tests ---

const char *shared_check(void (*each)(void *arg, const void *p, u64 size), void *arg) {
    u64 used = 0, rooms = 0, free = 0, gone = 0;
    if (head->notes || head->marks) return "there are notes";
    for (u64 pg = 1, n; pg < npages; pg += n) {
        u64 what = pages[pg].what, c = CLASS(what), live = 0;
        n = PAGES(what);
        if (!n || pg + n > npages) return "a run has no length";
        for (u64 i = pg; i < pg + n && i < head->top + 64; i++) { // to look at all that nobody ever had would take 128 MB for the table
            if (pages[i].gone && (KIND(what) != FREE || i >= head->top)) return "a page is in use, or never was, and counts as given back";
            gone += pages[i].gone;
        }
        if (KIND(what) != FREE && pg + n > head->top) return "a block lies in pages that nobody has counted";
        if (KIND(what) == FREE) {
            free++;
            if (n > 1 && pages[pg + n - 1].what != (FREE_END | n << 32)) return "a free run has another end";
            if (pg + n < npages && KIND(pages[pg + n].what) == FREE) return "two free runs touch each other";
        } else if (KIND(what) == LARGE) {
            if (n > 1 && KIND(pages[pg + n - 1].what) != INSIDE) return "a large block has another end";
            used += n * SPAGE;
            if (each) each(arg, to_read(data + pg * SPAGE), n * SPAGE);
        } else if (KIND(what) == BLOCKS && n == 1 && c < CLASSES) {
            u64 fit = SPAGE / sizes[c];
            for (u64 i = 0; i < 512; i++) {
                bool set = pages[pg].bits[i / 64] >> i % 64 & 1;
                if (i >= fit && !set) return "a block behind the last one";
                if (i >= fit || !set) continue;
                live++;
                if (each) each(arg, to_read(data + pg * SPAGE + i * sizes[c]), sizes[c]);
            }
            if (live != LIVE(what)) return "the number of blocks in a page is wrong";
            used += live * sizes[c], rooms += live < fit;
        } else return "a page is of no kind";
    }
    if (used != head->used.v) return "the sum of all blocks is wrong";
    if (gone != head->gone) return "the number of pages that were given back is wrong";
    for (u64 l = 0; l < CLASSES + BINS; l++) {
        bool run = l >= CLASSES;
        u64 before = 0, *count = run ? &free : &rooms;
        for (u64 pg = run ? head->runs[l - CLASSES].v : head->room[l].v; pg; before = pg, pg = NEXT(pages[pg].links)) {
            u64 what = pages[pg].what;
            if (pg >= npages || PREV(pages[pg].links) != before) return "a list is broken";
            if (run ? KIND(what) != FREE || bin(PAGES(what)) != &head->runs[l - CLASSES] : KIND(what) != BLOCKS || CLASS(what) != l || LIVE(what) == SPAGE / sizes[l]) return "a page is in a wrong list";
            if (!(*count)--) return "a page is in two lists";
        }
    }
    return rooms || free ? "a page is in no list" : 0;
}
