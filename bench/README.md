# Zepto Real-Service Benchmark & Correctness Suite (`bench/`)

Measures real Zepto web services end-to-end against a baseline compiler (`--a`, e.g. Go 0.2.6) and a candidate compiler (`--b`, e.g. native backend).

## Components

- `bench/load.c`: Zero-dependency plain-C HTTP/1.1 keep-alive load generator (and fast local C mock upstream server via `--mock-port`). Builds cleanly with `clang` on macOS and `gcc` on Linux (`-O2 -Wall -Wextra -pthread -lm`). Supports closed-loop max throughput, coordinated-omission-free open-loop fixed-rate mode (`--rate`), HDR-style microsecond latency histograms (`p50`, `p90`, `p95`, `p99`, `p99.9`, `max`, `mean`), separate status-class/error accounting, and JSON output.
- `bench/run.py`: Python 3.9+ stdlib-only runner. For each service:
  1. Compiles with `--a` and `--b`, recording compile time and binary size (unsupported native features are recorded cleanly with exact compiler diagnostics and skipped).
  2. Runs a full functional correctness check against both binaries in fresh empty temp folders; any mismatch stops benchmarking that service and reports a bug (`exit 1`).
  3. Seeds a prepared dataset through the service's own HTTP routes (`--rows`, default `10000`).
  4. Runs 5 alternating repeats (A/B/B/A/...) under the same CPU limit (`GOMAXPROCS=1`; `taskset -c 0` on Linux, load generator pinned to other cores), measuring closed-loop RPS & latency, open-loop 50% & 80% latency, peak RSS (`VmHWM` on Linux, `wait4` `ru_maxrss` on macOS), CPU ms per 1,000 requests, start-up time, and data file size.
  5. Writes `results.json` and a Markdown summary table with per-service `b/a` ratios and geometric means.
- `bench/services/`: 26 services with `src/` and `scenario.json`:
  - `s01-load` .. `s08-uploads`: 8 stateless / table-free services (JSON, HTML templates, forms, query strings, nested structs, cookies, PATCH partial updates, 128 KB bodies & multipart uploads).
  - `s09-fetch`: HTTP proxy & JSON aggregator using `fetch()` against a local `127.0.0.1` fake HTTP server.
  - `s10-every`: Periodic background rollup using `every` alongside active HTTP reads/writes.
  - `m01-notes` .. `m16-workshops`: 16 real model-written table-backed services copied verbatim from `zepto-bench/results/` (covering `w1`–`w8`, `x1`–`x4`, `y2`, `y4`, `y8`, and multi-file projects `p1-allotments` [7 files, 667L] and `p1-workshops` [31 files, 2,661L, 88 routes, 26 tables]).

## Usage (Step 8 One-Liners)

**Linux container (via `../bin/heavy`):**
```sh
../bin/heavy python3 bench/run.py \
    --a /path/to/zepto-026 --a-label="go-0.2.6" \
    --b /path/to/zepto-step7 --b-args="--native" --b-label="native" \
    --repeats 5 --cpus 1 --rows 10000 \
    --out results-linux.json --md results-linux.md
```

**macOS host (`darwin/arm64` — Go baseline auto-cross-built via `../bin/dx`):**
```sh
python3 bench/run.py \
    --a /path/to/zepto-026 --a-label="go-0.2.6" \
    --b /path/to/zepto-step7-mac --b-args="--native" --b-label="native" \
    --repeats 5 --cpus 1 --rows 10000 \
    --out results-mac.json --md results-mac.md
```
