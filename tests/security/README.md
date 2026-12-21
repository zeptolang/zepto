# Security tests

| what | how | says |
|---|---|---|
| `costs.py` | `python3 tests/security/costs.py zepto` | one request, or one answer to `fetch`, of about 1 to 10 MB that is built to make the runtime repeat work must be answered within a second |
| `connections.py` | `python3 tests/security/connections.py zepto` | one client with tiny packets, endless chunk extensions or trailers, thousands of header lines, requests whose answers it never reads, more connections than files: little time, little memory, others are served (0.2.6 passes; most cases wait for `web.c`) |
| `limits.py` | `python3 tests/security/limits.py zepto` | endless recursion, values nested a million deep and sizes that no machine has end the request with a 500, not the service |
| `big_function.py` | `python3 tests/security/big_function.py zepto` | a function of more than 1 MB of code is refused or right (fails today: `selfnative/arm64.zepto`) |
| `fuzz/` | `sh tests/security/fuzz/build.sh OUT [NAME...]`, `python3 tests/security/fuzz/seeds.py CORPUS`, `OUT/fuzz_NAME CORPUS/NAME` | libFuzzer with ASan and UBSan over the C of the runtime |

The fuzzers link the files of `native/rt` as they are. Only two are replaced: `host.c` stands for `gc.c` (every block is a
`calloc` of its own, so that ASan sees its ends) and `sys.h` for the system calls (one client, a clock and an event loop
in memory). They need the LLVM of Homebrew on a Mac.

- `web`: requests to a service; whole and in pieces, the answers must be the same.
- `form`, `json`: media types, multipart forms, cookies, JSON both ways; `OLD=DIR build.sh` compares with another version.
- `fetch`: answers of a server, whole and in pieces, gzip, addresses. `dns`: answers of a name server.
- `data`: a damaged data file, on the simulated disk of `native/rt/test_accept`; a child for each input, so it is slow.
- `text`: links, escaping, CSV, dates, numbers, urls, string functions.
