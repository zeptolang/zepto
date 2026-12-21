// Fuzzer of dns.c: the answer of a name server (the question is ours, the rest is the input), and the files
// /etc/hosts and /etc/resolv.conf.
#include "dns.c"

#include "host.h"
#include <stdlib.h>

typedef struct In {
    const u8 *p;
    i64 n;
} In;

static void answer(void *arg) {
    In *in = arg;
    Question *q = rt_alloc(sizeof(Question), SCAN);
    q->type = in->n & 1 ? T_AAAA : T_A;
    make_query(q, S("www.example.com."), false);
    // the answer: our id and question, then what the input says; or all of it from the input
    i64 head = 12, asked = q->qlen - 11; // without the additional record
    Buf m = {0};
    if (in->n >= head - 2) {
        buf_add(&m, q->query + 2, 2);
        buf_add(&m, in->p, head - 2);
        buf_add(&m, q->query + 2 + head, asked - head);
        buf_add(&m, in->p + head - 2, in->n - (head - 2));
    } else buf_add(&m, in->p, in->n);
    q->msg = rt_alloc(m.n, ATOMIC), q->len = q->cap = m.n;
    memcpy(q->msg, m.p, m.n);
    NetAddr *out = rt_alloc(DNS_MAX * sizeof(NetAddr), ATOMIC);
    i64 n = 0;
    if (is_answer(q)) read_answer(q, out, &n);
    if (n < 0 || n > DNS_MAX) host_bug("too many addresses");
    for (i64 i = 0; i < n; i++) net_show(&out[i], 53);
    NetAddr one;
    net_parse_ip(in->p, in->n, &one);
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    u8 *copy = malloc(size ? size : 1);
    memcpy(copy, data, size);
    In in = {copy, (i64)size};
    host_run(answer, &in);
    free(copy);
    return 0;
}
