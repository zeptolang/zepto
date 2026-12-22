// base64.c without its vector loops, under other names, for fuzz_base64.c to compare.
#define ZEPTO_PLAIN_BASE64
#define base64_encode_ plain_encode_
#define base64_decode_ plain_decode_
#include "base64.c"
