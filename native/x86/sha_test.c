// What the cases of native/rt/test_password cannot show about the SHA-256 instructions of x86-64 (sha.sh runs it):
//   sha_test decide          which processors get the instructions
//   sha_test image FILE      the machine code of the committed image, native/rt/rt_amd64.elf, against the plain code
//   sha_test ring            the software instructions of sha_emu.h under foreign code, of ring (with -DRING)
#define main harness_main
#include "../rt/test_password/harness.c"
#undef main
#include <sys/mman.h>

// The parts of ELF that are read here: macOS has no elf.h.
typedef struct { u8 ident[16]; u16 type, machine; u32 version; u64 entry, phoff, shoff; u32 flags; u16 ehsize, phentsize, phnum, shentsize, shnum, shstrndx; } Ehdr;
typedef struct { u32 type, flags; u64 offset, vaddr, paddr, filesz, memsz, align; } Phdr;
typedef struct { u32 name, type; u64 flags, addr, offset, size; u32 link, info; u64 align, entsize; } Shdr;
typedef struct { u32 name; u8 info, other; u16 shndx; u64 value, size; } Sym;

static int decide(void) {
    static const struct { u32 most, c1, b7; bool want; } t[] = {
        {7, 1 << 9, 1 << 29, true},   {13, ~0u, ~0u, true},          {32, 1 << 9, 1 << 29, true},          {6, ~0u, ~0u, false}, // no leaf 7
        {1, ~0u, ~0u, false},         {7, ~0u, ~(1u << 29), false},  {7, ~(1u << 9), ~0u, false},          {7, 0, 0, false},
    };
    int bad = 0, n = sizeof t / sizeof *t;
    for (int i = 0; i < n; i++) {
        emu_leaf[0][0] = t[i].most, emu_leaf[1][2] = t[i].c1, emu_leaf[7][1] = t[i].b7;
        if (have_fast() != t[i].want) bad++, printf("DIFFERENT: processor %d\n", i);
    }
    printf("%d kinds of processors, %d decided wrongly\n", n, bad);
    return bad != 0;
}

static void job(PwJob *j, i64 left) {
    for (u32 *w = (u32 *)j; w < (u32 *)(j + 1); w++) *w = (u32)rnd(1ull << 32);
    j->left = left;
}

static int image(const char *file) {
    FILE *f = fopen(file, "rb");
    static u8 b[4 << 20];
    size_t n = f ? fread(b, 1, sizeof b, f) : 0;
    Ehdr *h = (Ehdr *)b;
    if (n < sizeof *h || n == sizeof b || memcmp(b, "\177ELF", 4) != 0) return printf("%s: not an image\n", file), 1;
    u8 *at = mmap(0, 16 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    u64 text = 0;
    for (int i = 0; i < h->phnum; i++) {
        Phdr *p = (Phdr *)(b + h->phoff) + i;
        if (p->type != 1) continue;
        if (p->vaddr + p->memsz > 16 << 20) return printf("%s: too large\n", file), 1;
        memcpy(at + p->vaddr, b + p->offset, p->filesz);
        if (p->flags & 1) text = p->vaddr + p->memsz;
    }
    if (mprotect(at, (text + 0xfff) & ~0xfffull, PROT_READ | PROT_EXEC) != 0) return perror("mprotect"), 1;
    i64 (*step)(PwJob *, i64) = 0;
    u8 *fast = 0;
    int found = 0; // sha256rnds2 in rounds_fast
    Shdr *s = (Shdr *)(b + h->shoff);
    for (int i = 0; i < h->shnum; i++) {
        if (s[i].type != 2) continue;
        const char *names = (const char *)b + s[s[i].link].offset;
        for (Sym *y = (Sym *)(b + s[i].offset), *e = y + s[i].size / sizeof *y; y < e; y++) {
            if (strcmp(names + y->name, "pw_step") == 0) step = (i64(*)(PwJob *, i64))(void *)(at + y->value);
            if (strcmp(names + y->name, "pw_step.fast") == 0) fast = at + y->value;
            if (strcmp(names + y->name, "rounds_fast") != 0) continue;
            for (u8 *c = at + y->value; c < at + y->value + y->size; c++) found += c[0] == 0x0f && c[1] == 0x38 && c[2] == 0xcb;
        }
    }
    if (!step || !fast) return printf("%s: no pw_step\n", file), 1;
    if (found < 64) return printf("%s: %d times sha256rnds2 in rounds_fast: the image is older than password.c\n", file, found), 1;
    u32 r[4];
    __asm__("cpuid" : "=a"(r[0]), "=b"(r[1]), "=c"(r[2]), "=d"(r[3]) : "a"(7), "c"(0));
    int bad = 0, sha = r[1] >> 29 & 1; // by this processor; every one with SHA has SSSE3
    PwJob a, c;
    for (int way = 0; way < 3; way++) { // as the image decides, plain, the instructions
        if (way) *fast = (u8)way;
        for (int i = 0; i < 200; i++) {
            i64 left = i < 3 ? 100 : (i64)rnd(12), take = i % 2 ? (i64)rnd(12) : left;
            job(&a, left), c = a;
            i64 ended = step(&a, take);
            rounds_plain(&c, take < left ? take : left), c.left -= take < left ? take : left;
            if (memcmp(&a, &c, sizeof a) != 0 || ended != (c.left == 0)) bad++;
        }
        if (way == 0) printf("the image finds %s here", *fast == 2 ? "SHA instructions" : *fast == 1 ? "no SHA instructions" : "NOTHING"), bad += *fast != 1 + sha;
    }
    printf("; 600 jobs (as it decides, plain, with the instructions) against the plain code of this test: %d different\n", bad);
    return bad != 0;
}

#ifdef RING
void sha256_ring(u32 *state, const u8 *data, size_t blocks) __asm__("_" RING);

static int ring(void) {
    int bad = 0;
    static u8 data[64 * 9];
    for (int i = 0; i < 200; i++) {
        u32 a[8], c[8];
        size_t n = 1 + (size_t)rnd(8), off = (size_t)rnd(16);
        for (size_t k = 0; k < sizeof data; k++) data[k] = (u8)rnd(256);
        for (int k = 0; k < 8; k++) a[k] = c[k] = (u32)rnd(1ull << 32);
        sha256_ring(a, data + off, n);
        for (size_t k = 0; k < n; k++) block_bytes(c, data + off + 64 * k);
        if (memcmp(a, c, 32) != 0) bad++;
    }
    printf("200 messages through ring's code for the instructions: %d different\n", bad);
    return bad != 0;
}
#endif

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "decide") == 0) return decide();
    if (argc == 3 && strcmp(argv[1], "image") == 0) return image(argv[2]);
#ifdef RING
    if (argc == 2 && strcmp(argv[1], "ring") == 0) return ring();
#endif
    return 2;
}
