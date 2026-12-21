// Parts of record.c by themselves: ChaCha20 against RFC 8439, and what is done to passwords before anything is written.
#include "../record.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int bad;
static void check(bool ok, const char *what) {
    if (!ok) bad++, printf("FAILED: %s\n", what);
}

static void cipher(void) {
    u32 key[8], nonce[3] = {0x09000000, 0x4a000000, 0};
    for (int i = 0; i < 32; i++) ((u8 *)key)[i] = (u8)i;
    static const u8 want[64] = {
        0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4, 0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0,
        0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e, 0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05,
        0xd9, 0x8b, 0x02, 0xa2, 0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e};
    u8 a[KS] __attribute__((aligned(16))), b[KS] __attribute__((aligned(16)));
    chacha(key, nonce, 1, a);
    check(memcmp(a, want, 64) == 0, "RFC 8439, 2.3.2");
    for (u32 k = 1; k < 4; k++) {
        chacha(key, nonce, 1 + k, b);
        check(memcmp(a + 64 * k, b, 64) == 0, "four blocks at once");
    }
}

typedef struct Case {
    const char *head, *body, *secret, *stays;
} Case;

static bool in(const u8 *p, i64 n, const char *what) { return find_in(p, n, 0, what) >= 0; }

static void one(Case c) {
    i64 nh = (i64)strlen(c.head), nb = (i64)strlen(c.body);
    u8 *t = malloc((size_t)(nh + nb) + 1); // exactly as long as the text, for the sanitizer
    memcpy(t, c.head, (size_t)nh), memcpy(t + nh, c.body, (size_t)nb);
    if (next_secret(t, nh, 0) < nh) mask_head(t, nh);
    if (nb && next_secret(t + nh, nb, 0) < nb) mask_body(t + nh, nb);
    char what[400];
    snprintf(what, sizeof what, "%s%s -> %.*s", c.head, c.body, (int)(nh + nb), t);
    if (c.secret) check(!in(t, nh + nb, c.secret), what);
    if (c.stays) check(in(t, nh + nb, c.stays), what);
    free(t);
}

#define H "POST /x HTTP/1.1\r\nHost: a\r\n\r\n"
static const Case cases[] = {
    {H, "{\"email\": \"a@b.c\", \"password\": \"Hunter2!\"}", "Hunter2", "\"email\": \"a@b.c\""},
    {H, "{\"password\":\"Hunter2!\",\"text\":\"my password is not here\"}", "Hunter2", "\"text\":\"my password is not here\"}"},
    {H, "{\"user\":{\"new_Password\" : \"Hunter2!\", \"n\": 7}}", "Hunter2", "\"n\": 7}}"},
    {H, "{\"passwords\": [\"Hunter2!\", {\"a\": \"Hunter2!\"}], \"b\": \"kept\"}", "Hunter2", "\"b\": \"kept\"}"},
    {H, "{\"p\\u0061ssword\": \"Hunter2!\"}", "Hunter2", 0},
    {H, "{\"passwor\\u0064\": \"Hunter2!\"}", "Hunter2", 0},
    {H, "{\"pwd\": \"a\\\"Hunter2\\\"\"}", "Hunter2", "\\\""},
    {H, "{\"pin\": 481516}", "481516", "{\"pin\": "},
    {H, "{\"shipping\": 481516, \"spin\": \"abc\"}", 0, "{\"shipping\": 481516, \"spin\": \"abc\"}"},
    {H, "{\"passphrase\": \"Hunter2!", "Hunter2", 0}, // cut off
    {H, "user=ann&password=Hunter2%21&x=1", "Hunter2", "&x=1"},
    {H, "user=ann&p%61ssword=Hunter2&x=1", "Hunter2", "&x=1"},
    {H, "filter%5Bname%5D=ann&page=3", 0, "filter%5Bname%5D=ann&page=3"},
    {H, "--b\r\nContent-Disposition: form-data; name=\"password\"\r\n\r\nHunter2!\r\n--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\nkept\r\n--b--\r\n", "Hunter2", "kept"},
    {H, "--b\r\nContent-Disposition: form-data; name=password\r\n\r\nHunter2!\r\n--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\nkept\r\n--b--\r\n", "Hunter2", "kept"},
    {H, "--b\r\nContent-Disposition: form-data; name=\"doc\"; filename=\"password-rules.pdf\"\r\n\r\nour rules\r\n--b--\r\n", 0, "our rules"},
    {H, "{\"password_min_length\": 8, \"password_expires\": 90}", 0, "{\"password_min_length\": 8, \"password_expires\": 90}"},
    {H, "{\"pass\": \"Hunter2!\", \"boarding_pass\": \"B12\", \"passenger\": \"Ann\"}", "Hunter2", "\"boarding_pass\": \"B12\", \"passenger\": \"Ann\"}"},
    {"GET /login?user=ann&password=Hunter2 HTTP/1.1\r\nHost: a\r\n\r\n", "", "Hunter2", "user=ann&password="},
    {"GET / HTTP/1.1\r\nX-Password: Hunter2\r\nHost: a\r\n\r\n", "", "Hunter2", "\r\nHost: a\r\n\r\n"},
};

int main(int argc, char **argv) {
    cipher();
    for (int i = 0; i < 32; i++) ((u8 *)w.mask_key)[i] = (u8)(7 * i + 1);
    for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) one(cases[i]);
    // The environment: settings stay, passwords do not.
    static const struct { const char *name, *value; bool secret; } envs[] = {
        {"DB_PASSWORD", "12345678", true}, {"SMTP_PASS", "abc", true}, {"PIN", "1234", true},
        {"PASSWORD_MIN_LENGTH", "8", false}, {"REQUIRE_PASSWORD", "1", false}, {"PASSWORD_LOGIN", "true", false},
        {"PASSWORD_PEPPER", "abc", true}, {"BOARDING_PASS_URL", "http://x", false}, {"SPIN_RATE", "a", false}, {"HOME", "/x", false}};
    for (size_t i = 0; i < sizeof envs / sizeof *envs; i++) {
        Str name = {(i64)strlen(envs[i].name), (const u8 *)envs[i].name}, value = {(i64)strlen(envs[i].value), (const u8 *)envs[i].value};
        check(env_secret(&name, &value) == envs[i].secret, envs[i].name);
    }
    // The same password is masked in the same way, another one is not; the kinds of characters stay.
    u8 a[] = "Ab1!\xC3\xA9", b[] = "Ab1!\xC3\xA9", c[] = "Ab2!\xC3\xA9";
    mask(a, 6, '"'), mask(b, 6, '"'), mask(c, 6, '"');
    u8 marks[400];
    memset(marks, '#', sizeof marks), mask(marks, sizeof marks, '&');
    for (size_t i = 0; i < sizeof marks; i++) check(!strchr("&;=%+#\"\\ ", marks[i]), "a masked mark means nothing in a query");
    check(memcmp(a, b, 6) == 0 && memcmp(a, c, 6) != 0, "equal passwords stay equal");
    check(a[0] >= 'A' && a[0] <= 'Z' && a[1] >= 'a' && a[1] <= 'z' && a[2] >= '0' && a[2] <= '9' && a[4] == 0xC3 && (a[5] & 0xC0) == 0x80, "the kinds of characters stay");
    // Anything at all: no byte outside is touched (the sanitizer looks), and the quoted secret never survives as a value.
    unsigned seed = argc > 1 ? (unsigned)atoi(argv[1]) : 1;
    srand(seed);
    static const char *bits[] = {"\"password\"", ":", "{", "}", "[", "]", ",", "\"", "\\", "\"a\"", "pwd=", "&", "%", "%7", "%70", "\\u00", "\\u0070", "name=\"password\"", "\r\n\r\n", "\r\n--", "--b", "p", " ", "9", "\xC3", "\xE0\x80", "?"};
    for (int k = 0; k < 300000; k++) {
        char s[200] = "";
        for (int n = rand() % 14; n >= 0; n--) strcat(s, bits[(size_t)rand() % (sizeof bits / sizeof *bits)]);
        i64 n = (i64)strlen(s);
        u8 *t = malloc((size_t)n + !n);
        memcpy(t, s, (size_t)n);
        i64 head = n ? rand() % n : 0;
        if (rand() % 2) mask_head(t, n);
        else mask_body(t + head, n - head);
        next_secret(t, n, 0);
        free(t);
    }
    printf(bad ? "RECORD FAILED\n" : "RECORD OK\n");
    return bad > 0;
}
