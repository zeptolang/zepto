// Writes the stored rows of the service of tests/memory:   data ROWS > file
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t s = 42;
static uint64_t rnd(void) { uint64_t z = (s += 0x9e3779b97f4a7c15u); z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u; z = (z ^ z >> 27) * 0x94d049bb133111ebu; return z ^ z >> 31; }
int main(int argc, char **v) {
    if (argc != 2) return 2;
    long long n = atoll(v[1]);
    static char out[1 << 20];
    setvbuf(stdout, out, _IOFBF, sizeof out);
    printf("[\"zepto-data\", 2, {\"file\": \"971fd245637a721a\", \"tables\": {\"Item\": [[\"id\", \"int\"], [\"sku\", \"str\", \"unique\"], [\"owner_id\", \"int\"], [\"name\", \"str\"], [\"note\", \"str\"], [\"status\", \"str\"], [\"price\", \"float\"], [\"qty\", \"int\"], [\"updated\", \"int\"]]}, \"types\": {}, \"migrated\": []}]\n[[\"Item\", 0]]\n");
    for (long long i = 1; i <= n; i++) {
        printf("[[\"Item\", {\"id\": %lld, \"sku\": \"sku-%09lld\", \"owner_id\": %lld, \"name\": \"name %llx\", \"note\": \"%0*d\", \"status\": \"%s\", \"price\": %d.5, \"qty\": %d, \"updated\": %lld}]]\n", i, i,
               (long long)(rnd() % (uint64_t)(n / 20 + 1)), (unsigned long long)rnd(), 20 + (int)(rnd() % 100), 7, rnd() % 2 ? "open" : "closed", (int)(rnd() % 1000), (int)(rnd() % 1000), 1766000000000ll + i);
    }
    return 0;
}
