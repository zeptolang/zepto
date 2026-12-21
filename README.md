# Zepto

A small language for backend services, designed for code that LLMs write. Routes, stored tables, input rules and escaped HTML are part of the language. A program compiles to one native binary.

```
table Note { owner_id: int, title: str, text: str }
struct NewNote { title: str(1..200), text: str(..10000) = "" }

route POST "/notes" (me: User = auth, body: NewNote) -> 201 Note {
    return Note.add(owner_id=me.id, title=body.title, text=body.text)
}

route GET "/notes/{id}" (me: User = auth, id: int) -> Note {
    let n = Note.get(id)
    if n == none or n.owner_id != me.id { fail(404, "no such note") }
    return n
}
```

(`auth` is an ordinary function of the program; [examples/polls](examples/polls) is a complete service with its tests.)

The question behind it: **can a model write a language it has never seen, from a description that fits in the prompt?** [SPEC.md](SPEC.md) is that description, the whole language in about 3,500 words. Paste it into the prompt and ask for a program.

**Status: an experiment, version 0.2.6.** New in 0.2.6: changing tables no longer loses rows whose ids were stored out of order, a new column may be a struct with rules or a recursive enum, and a renamed column that a migrate reads but never sets is refused instead of starting empty. New in 0.2.5: the rules of struct fields inside a column are checked whenever a row is written, and a value nested too deeply to be read back is not stored (both could stop a service from starting on its own data). New in 0.2.4: a service with `unique(a, b)` over a column of an enum type starts again on its own data (it refused it before), and rows or requests that take a list from a default no longer share it. New in 0.2.3: what is stored into a row is the row's own (`row.tags = xs` shared the list with `xs` before). New in 0.2.2: columns refer to rows of other tables (`poll_id: Poll.id cascade`), routes can send events bit by bit (`-> Events`), and a long report no longer holds up the other requests. New in 0.2.1: tables enforce rules (`stock: int(0..)`, `unique(poll_id, user_id)`), and access checks stand in one place. New in 0.2: programs of several files, tests in the language, tables that change without losing data, answers only after the changes are on the disk, `fetch`, `every`, forms, cookies and uploads. There are no packages besides Go's standard library and no editor support. The language will change. What is known to be wrong is in [KNOWN-ISSUES.md](KNOWN-ISSUES.md).

## Try it

You need [Go](https://go.dev/dl/) 1.27 or newer, also for compiling Zepto programs: the compiler translates to Go.

```
git clone https://github.com/zeptolang/zepto
cd zepto
go build -o build/zepto .
build/zepto run tests/example.zepto < tests/example.in
build/zepto run examples/polls 8000 data
build/zepto test examples/polls
```

The last line starts a web service on port 8000 that keeps its tables in the folder `data`.

| command | |
|---|---|
| `zepto run PATH` | compile and run; `PATH` is a file, or a folder whose `.zepto` files are one program |
| `zepto build PATH -o PROGRAM` | compile to a native program |
| `zepto check PATH` | only report errors |
| `zepto test PATH` | run the `test` blocks of the program |
| `zepto fmt PATH` | rewrite in the standard style, which has no options |
| `zepto emit PATH` | print the generated Go |

## What the measurements say

Eight services that neither the language nor its designer had seen, written by Claude Haiku 5.5, three samples each, 24 programs per tool. Every tool came with an equally detailed reference sheet:

| | Zepto | Django | FastAPI + SQLModel | Go |
|---|---|---|---|---|
| work on the first try / after feedback | 19 / 24 | 21 / 24 | 19 / 24 | 12 / 24 |
| cost per service, cents | 2.07 | 1.99 | 2.81 | 3.68 |
| lines per service | 350 | 333 | 394 | 612 |
| attacks that found something, of 288 | 0 | 11 | 20 | 6 |

Requests per second for the same service with 10,000 rows, 32 clients, one laptop:

| | Zepto | Go + SQLite | Django | SQLModel |
|---|---|---|---|---|
| list the newest 20 | 9,300 | 22,300 | 480 | 460 |
| search in all rows | 26,000 | 1,070 | 16 | 19 |
| HTML page of one row | 202,000 | 63,700 | 780 | 1,300 |
| create a row | 39,000 | 12,500 | 970 | 920 |
| memory, MB | 180 | 30 | 81 | 117 |

What to read into it:

- **Django is as cheap and as short.** The difference in cost is within noise (1.04x, 0.88-1.22). Zepto's advantages over it are speed and a single binary, not tokens.
- **The speed has a price.** Zepto keeps all rows in memory, so the data must fit into memory. The others store in SQLite. An answer waits until its changes are on the disk; requests that finish together share one `fsync`, so with a single client only about 4,100 rows per second are created, and on a Mac about 250, because macOS waits for the drive itself.
- **Outside web services the unfamiliar language costs more.** On plain algorithm tasks Haiku needs 1.48x the output tokens of Go and gets 44 of 48 right on the first try (Go 48).
- It is one model, small programs and one run per comparison, made with version 0.1 and its description of 2,700 words. The language was designed by Claude, the family that was then measured.

All tasks, prompts, replies and scripts: [zepto-bench](https://github.com/zeptolang/zepto-bench).

## Storage

A route runs alone, or together with others that provably change nothing. If it fails, nothing it changed is stored. Changes are appended to `tables.jsonl` in the data folder, and the answer is sent after they are on the disk. The file records the tables it was written with: when the program's tables change, a start either carries every stored value into the new shape or refuses, changes nothing and prints the line to write ([SPEC.md](SPEC.md), "Changing tables"). `zepto backup DATA DEST` copies the data of a running service, `zepto repair DATA` deals with a damaged line ([SPEC-ops.md](SPEC-ops.md)). `tests/web/test_store.py` compares the storage with a model over random operations, restarts and kills; `test_schema.py` does the same for chains of table changes, and `test_crash.py` for a full disk and a failing `fsync`.

## Speed of plain code

Best of five runs, seconds, the same algorithms in three languages (`build` with default settings, GCC 14 with -O2, ARM64 container on a laptop):

| | Zepto | Go | C | Zepto vs Go |
|---|---|---|---|---|
| prime sieve | 0.19 | 0.19 | 0.17 | 1.0x |
| matrix product | 0.09 | 0.07 | 0.03 | 1.4x |
| counting in a map | 0.31 | 0.18 | 0.04 (hand-written table) | 1.7x |
| longest common subsequence | 0.57 | 0.28 | 0.08 | 2.0x |

`tests/perf` has the programs. The distance to Go is overflow checks and insertion-ordered maps. Four small kernels say little about other programs.

## Examples

| | written by | lines |
|---|---|---|
| [polls](examples/polls) a service of three files with accounts, polls and pages, and [its tests](examples/polls/tests.zepto) | Claude, with the language; the example in SPEC.md | 96 |
| [shop.zepto](examples/shop.zepto) a shop with stock, coupons, orders and pages | Haiku 5.5 | 253 |
| [notes.zepto](examples/notes.zepto) a notes service on Go's `net/http` | Haiku 5.5 | 130 |
| [logstat.zepto](examples/logstat.zepto) a log analyser | Haiku 5.5 | 212 |
| [site.zepto](examples/site.zepto) a static site generator | Haiku 5.5 | 276 |
| [crawl.zepto](examples/crawl.zepto) a link checker | Haiku 5.5 | 122 |

## Go packages

`import go "net/http"` makes a package of the Go standard library available. The compiler reads its types from the Go toolchain, so there are no bindings to write (`golib.go`). Errors can't be ignored, pointers that may be nil are optionals, and functions that Go calls from several threads take turns under a lock, so Zepto code has no data races. What a Go library does inside is as safe as Go is.

## Design

- **If a name exists in Python, it behaves as in Python.** One sentence replaces most of the library reference. `tests/diff_python.py` checks it on about 1,900 expressions.
- **One way to write each thing.** `and`, not `&&`; `len(x)`, not `x.len()`; `true`, not `True`. Other spellings are errors that name the right one. The exceptions are the two second spellings Haiku really used in 253 programs, `else if` and `a if c else b`: they compile, and `zepto fmt` rewrites them.
- **One look.** `zepto fmt` has no options and gives the same result whatever the input looked like. `tests/fmt_check.py` checks on collected model programs that it never changes their meaning or comments.
- **Errors name the fix**: `[int] has no method push_back` / `help: use append(x)`.
- **Known traps are designed out** instead of documented: integer overflow stops the program, maps keep insertion order, `pop(0)` is fast, `[[0] * 3] * 2` does not compile, optionals must be checked, `match` on an enum must be complete, and operands are evaluated left to right.

## Code

| file | |
|---|---|
| `lexer.go`, `parser.go`, `ast.go` | text to syntax tree |
| `types.go`, `check.go`, `builtins.go` | type inference, optional tracking, built-ins |
| `gen.go`, `runtime/rt.go` | Go output and its runtime |
| `fmt.go` | the formatter |
| `fast.go` | partial sorting, routes that may run in parallel |
| `html.go` | where `html"..."` takes values, and how they are made safe |
| `lost.go` | refuses changes of a copy of a part of a row that nobody would see |
| `golib.go`, `json.go` | Go packages ([SPEC-go.md](SPEC-go.md)), JSON |
| `web.go`, `runtime/web.go`, `runtime/table.go` | routes, tables, HTML |
| `schema.go`, `runtime/schema.go`, `datafile.go` | changing tables, the data file, `backup` and `repair` |
| `runtime/test.go` | `zepto test` |
| [SPEC-ops.md](SPEC-ops.md), [SPEC-python.md](SPEC-python.md) | running a service; known differences from Python |
| `tests/run.sh build/zepto` | all tests; needs Go and Python 3.12 |

## Name

Search for "zeptolang". It has nothing to do with Zepto.js, the zepto Lisp or the delivery service.

MIT license.
