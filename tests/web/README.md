# Tests of web services and tables

The older tests (`webtest.py`, `test_store.py`, `test_parallel.py`, `test_compact.py`, `store.zepto`)
check `store.zepto` against a model. The `hunt_*` tests attack the promises of SPEC.md ("Web
services") on a richer service, `hunt.zepto`: five tables, unique columns, lists of lists and maps of
maps in rows, partial updates, pages, CSV, redirects, passwords, tokens, and a route (`/mess`) that
makes a dozen changes and then fails in one of eleven ways. They test promises, not the present
runtime, so they also run on a new one. `found/` holds the broken promises: each test there fails
until the problem is fixed.

`zepto` is the compiler:

| command | what | time |
|---|---|---|
| `tests/run.sh zepto hunts` | the five fast hunts with `--quick`, and the findings that are fixed | 30 s |
| `python3 tests/web/hunt_http.py zepto` | 64 broken or extreme raw requests (header of 2 MB, 1,000 equal headers, two Content-Length, chunked with bad sizes, NUL and `..` in paths, TLS and HTTP/2 bytes, body of exactly 1,000,000 and 1,000,001 bytes, 20 MB); bodies cut in the middle; 3,000 silent, slowloris, half-body and idle keep-alive connections; clients that do not read: never a 5xx, the service lives, `/health` answers within 0.5 s and writes go on | 2 s |
| `python3 tests/web/test_loop.py zepto` | the loop and the fast ways through a request: 3,000 idle clients cost the others nothing; the limits of 10 s hold while others are busy; `Date`; 21 sizes of a body around 2,048 and 64 KB with and without headers of the program; which route takes 34 paths; wrong bytes at each place of eight in names and values of headers; 14 rows of requests behind an answer that waits (disk, fetch, Events, a client that has not read a megabyte), while nobody else speaks to the service | 25 s |
| `python3 tests/web/hunt_json.py zepto` | JSON: depth 10,000 and 500,000, ints of 1,000 digits, 2^53 ± 1, 2^63, `1e400`, `-0`, `01`, NaN, duplicate keys, lone and swapped surrogates, NUL, bad UTF-8, BOM; every field rule at and beyond its edges (characters, not bytes); query parameters | 1 s |
| `python3 tests/web/hunt_escape.py zepto` | html"..." in text, attributes, links (`javascript:` in 12 spellings), comments, textarea, nested Html and lists of Html; csv_text with 20 kinds of formulas; line breaks in `redirect`, `Response(headers=...)` and `type` (response splitting); hash_password/check_password with broken hashes; random_token (all 62 characters, chi-square); `req.bearer()` with 11 kinds of headers | 1 s |
| `python3 tests/web/hunt_atomic.py zepto` | every failure of `/mess` leaves all tables, unique indexes, find/all and ids as before, also after a restart; then 16 clients buy (check, then four changes), transfer, count, fail and read for 15 s; every read is consistent, nothing lost or counted twice, stock never below 0, 20 equal registrations give one 201 | 25 s |
| `python3 tests/web/hunt_kill.py zepto [--lose-ms=0]` | 25 times `kill -9` at a random moment under load from 6 clients, with an exact model (see the file); `kill -9` during 90 starts after much history (while the file is rewritten); a file cut at the end, zeros after the last line, empty files, read-only files, garbage in the middle; a data directory of 200 MB | 1 min |
| `python3 tests/web/hunt_soak.py zepto --minutes=15` | long mixed load: RSS, threads, descriptors, file size and latency every 15 s | 15 min |
| `python3 tests/web/hunt_bench.py zepto path/to/zepto-bench` | the 60 web services that models wrote (zepto-bench `results/*web*`): build, the task's tests and attacks, then about 4,000 generic malformed requests per service | 1 h |
| `sh tests/web/found/run.sh zepto` | the findings: says "N of M reproduce" | 2 min |
| `sh tests/web/hunt_all.sh zepto [--long] [--bench=DIR]` | all of the above for a branch such as `next` | 3 min (+15, +60) |
| `python3 tests/web/test_full.py zepto` | a service whose memory is full, filled in four ways: routes that read answer 200 again and again, those that add rows 500; a client that stores all it can does not get past the limit, every request gets an answer, streams go on, and when the data is dropped all goes on | 12 s |

Some tests make fsync fail or end the service at a named point. The runtime of a release does not have these switches:
`tests/test_runtime.sh` makes one that has them, and the tests take it from `ZEPTO_TEST_RT` (`tests/run.sh` does both).
Without it they leave these checks out and say so.

`--lose-ms` of `hunt_kill.py`: how much of what a client was told is stored may be lost by `kill -9`.
The default 0 holds both for the old promise ("a power failure loses at most the last second": a
killed process, unlike a machine without power, keeps what it wrote) and for the new one ("what was
confirmed to a client is on disk"). Only a runtime that keeps confirmed changes in its own memory
needs `--lose-ms=1000`.

## What was run (20 December 2026, branch t6-web = main of 0.1, in the container)

This and the findings below are about 0.1, whose runtime was written in Go: the race detector, gctrace and goroutines
are tools of Go, and the files named as owners are its files.

| test | result |
|---|---|
| `tests/run.sh` with the hunt line | all tests pass, 83 s in all |
| `hunt_http.py` (full) | 147 checks pass: no 5xx, 3,000 stuck connections of each kind leave `/health` under 0.5 s |
| `hunt_json.py` | 325 checks pass |
| `hunt_escape.py` | 215 checks pass (the unsafe places are in `found/07`) |
| `hunt_atomic.py` (full, race detector) | 52 checks pass; 25,798 consistent reads during 15 s of 16 clients, 0 data races |
| `hunt_kill.py` (full) | 983 checks pass: 25 kills under load, 90 kills during starts that rewrite 9.4 MB to 4.0 MB, damaged files; 171 MB of data: start 0.2 s, peak memory 351 MB |
| `hunt_soak.py`, 15 min | 5 checks pass, numbers below |
| `hunt_bench.py` | 24 of 60 services (the run `web-zepto-tokens`, w1-w8, 3 samples each; stopped to free the shared heavy slot): 23 build, 0 data races, about 66,000 malformed requests without a 5xx or a dead service; the task attacks find the known 500s of the programs (file name too long for the disk, an own int parser that overflows) |
| `found/run.sh` | 14 of 14 reproduce |

## Long load

16 clients on persistent connections, 15 minutes (`hunt_soak.py --minutes=15`), 6.11 million
requests, 0 unexpected answers. On a busy machine, so latencies are rough.

| | steady phase (9 min, ~283 rows) | growth phase (6 min) |
|---|---|---|
| RSS | 27.3 to 28.2 MB after warm-up; fitted slope 0.02 MB/min (0.8% per 10 min) | 27.9 to 103 MB for 284 to 34,224 rows |
| live heap (gctrace, 5-minute run with 1,000 new rows/s) | about 1 MB | 1 to 26 MB for 287 to 38,077 rows: **about 700 bytes per row** |
| RSS per row | | 2.2 to 2.7 KB: about 4-5 times the live heap, as `SetGCPercent(400)` lets the heap grow to 5 times what is live before a collection |
| data file | **grows 25 MB a minute** (165 MB in 6.5 min) with the same rows: it is only made small at a start (`found/11`) | 373 MB at the end |
| latency p50 / p99 | 0.7-0.8 ms / 12-17 ms | 0.9-1.7 ms / 15-21 ms: `/stats` and `/products` go over all rows |
| threads, descriptors | 20 threads (Go keeps them), 23 descriptors (16 clients) | same |
| after the clients left | descriptors back to 7, 17 goroutines (a SIGQUIT listing) | |

So memory does not grow while the rows stay the same, and grows linearly with them (about 700 bytes
of live heap per row of this service, times the GC factor of 5 in RSS). What grows without bound is
the data file.

## Findings

Each has a test in `found/`.

| # | importance | what | owner |
|---|---|---|---|
| 01 | data loss | `row.tags += [x]` and `row.seen \|= {x}` are neither stored nor undone | `gen.go` `assign()` |
| 02 | data loss | changing a field of a struct inside a row's list or map (`row.parts[0].qty += 1`) is neither stored nor undone | `gen.go` `place()` |
| 03 | other | a row's list passed to a function (`heappush(row.heap, x)`) is silently a copy | `gen.go`, `builtins.go` |
| 04 | race | a GET route that changes a struct in a row through its method runs as read-only: data races, lost updates | `fast.go` `readOnly()`, `builtins.go` |
| 05 | crash | endless recursion in one route (a comment that is its own parent) kills the whole service: Go's stack overflow cannot be recovered | `gen.go`, `runtime/rt.go` |
| 06 | other | a damaged line in the data file: the message names neither the file nor the line | `runtime/table.go` `openData()` |
| 07 | other (XSS) | html"..." accepts values as attribute or tag names, after `javascript:` in the template, in `srcdoc`, `object data`, SVG `values`, after `<a/` | `web.go` `html()` |
| 08 | leak | the login of SPEC's example tells by its time (10 ms against 0.1 ms) whether a name exists | `SPEC.md`, `runtime/web.go` |
| 09 | other (DoS) | password hashes run under the lock of the whole service: one client with 32 connections makes other writes 600 times slower | `runtime/web.go` `answer()` |
| 10 | other | `check_password` believes cut hashes (1 byte of key), 1 round, no salt | `runtime/web.go` |
| 11 | leak (disk) | the data file grows without bound while the service runs (25 MB a minute here); a start reads it all into memory | `runtime/table.go` |
| 12 | 500 | a float query parameter accepts `inf`, `nan`, `1e999`: storing or returning it gives 500 | `runtime/web.go` `queryFloat()` |
| 13 | data loss | a caught error in `row.tags.pop()` (or `remove`, map `pop`) drops the row from the indexes: find() misses it, a unique column takes a duplicate, which is stored | `runtime/table.go` `before()`, `builtins.go` |
| 14 | data loss | after a full disk, the next confirmed change is written after half a line: the service no longer starts | `runtime/table.go` `commit()` |

Found on 22 December 2026 in the runtime of 0.2.7, which is written in C; 0.2.6 did not have them:

| # | importance | what | owner |
|---|---|---|---|
| 15 | other (DoS) | one request of 300 KB with 50,000 different query parameters or form fields, or with 50,000 headers of one name, keeps the service busy for 3 to 5 seconds, and all other clients wait; 700 KB: 10 s and more; 100,000 headers and 200,000 parameters are answered instead of refused | `native/rt/web.c` (parsing of a query, `web_request`) |
| 16 | leak | `zepto backup` and `zepto repair` write files that every user of the machine can read (fixed before the release) | `compiler/ir/backup.zepto`, `release/zepto.sh` |
| 17 | other | `zepto backup` copies into a folder on which a service runs, if its `tables.jsonl` was moved away meanwhile: it does not ask for the lock of the folder | `compiler/ir/backup.zepto` |
