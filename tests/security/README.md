# Security tests

| what | how | says |
|---|---|---|
| `costs.py` | `python3 tests/security/costs.py zepto` | one request, or one answer to `fetch`, of about 1 to 10 MB that is built to make the runtime repeat work must be answered within a second |
| `connections.py` | `python3 tests/security/connections.py zepto` | 26 cases: one client with tiny packets, endless chunk extensions or trailers, thousands of header lines, requests whose answers it never reads or reads slowly, more connections than files, sixty large requests that stop in the middle (503): little time, little memory, others are served (0.2.6 passes all but `slow_download`: it cuts an answer after 60 s; most cases wait for `web.c`; `--slow` adds that one, 150 s) |
| `limits.py` | `python3 tests/security/limits.py zepto` | endless recursion, values nested a million deep and sizes that no machine has end the request with a 500, not the service |
| `rules.py` | `python3 tests/security/rules.py zepto` | values in requests that a service refuses by itself: path parameters that lead out of a folder, `big` numbers of more than 10,000 digits, and addresses that `fetch` does not ask (`native/rt/test_fetch/public_test.py` has the list) |
| `passwords.py` | `python3 tests/security/passwords.py zepto` | a route that hashes a password runs beside others and yet as if it ran alone: what it did before the hash happens once, answers are those of one request after the other, a flood of logins does not slow down the rest, too many get 503, the stop is in time, and an unknown user costs the same time |
| `big_function.py` | `python3 tests/security/big_function.py zepto` | a function of more than 1 MB of code is refused or right |
| `fuzz/` | `sh tests/security/fuzz/build.sh OUT [NAME...]`, `python3 tests/security/fuzz/seeds.py CORPUS`, `OUT/fuzz_NAME CORPUS/NAME` | libFuzzer with ASan and UBSan over the C of the runtime |

The fuzzers link the files of `native/rt` as they are. Only two are replaced: `host.c` stands for `gc.c` (every block is a
`calloc` of its own, so that ASan sees its ends) and `sys.h` for the system calls (one client, a clock and an event loop
in memory). They need the LLVM of Homebrew on a Mac.

- `web`: requests to a service; whole and in pieces, the answers must be the same.
- `form`, `json`: media types, multipart forms, cookies, JSON both ways; `OLD=DIR build.sh` compares with another version.
- `fetch`: answers of a server, whole and in pieces, gzip, addresses. `dns`: answers of a name server.
- `data`: a damaged data file, on the simulated disk of `native/rt/test_accept`; a child for each input, so it is slow.
- `text`: links, escaping, CSV, dates, numbers, urls, string functions.
- `base64`: both directions, the vector loops beside the plain ones, and what the decoder takes and refuses beside a slow decoder; it has no
  corpus: `mkdir -p build/corpus/base64 && build/fuzz/fuzz_base64 -max_total_time=60 build/corpus/base64`.

`fuzz/corpus.tar.xz` holds the inputs that the runs so far found interesting, reduced to those that together reach the same
code. After a change of the runtime this takes a minute:

```sh
sh tests/security/fuzz/build.sh build/fuzz && mkdir -p build/corpus && tar -xJf tests/security/fuzz/corpus.tar.xz -C build/corpus
for f in web form json fetch dns text data; do build/fuzz/fuzz_$f -runs=0 build/corpus/$f || break; done
```

A longer run: `build/fuzz/fuzz_web -max_len=8000 -max_total_time=3600 -dict=tests/security/fuzz/web.dict build/corpus/web`.
