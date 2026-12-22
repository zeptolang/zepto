# Zepto

A small language for backend services, designed for code that LLMs write. Routes, stored tables, input rules and escaped HTML are part of the language. A program compiles to one native binary that needs nothing installed (only `fetch` over https reads the root certificates of the system).

```
table Item { name: str unique, stock: int(0..) }
struct NewItem { name: str(1..80), stock: int(0..) }

route POST "/items" (body: NewItem) -> 201 Item {
    return Item.add(name=body.name, stock=body.stock)
}

route POST "/items/{id}/buy" (id: int, qty: int(1..10) = body) -> Item {
    let item = Item.get(id) ?? fail(404, "no such item")
    if item.stock < qty { fail(409, "not enough left") }
    item.stock -= qty
    return item
}

route GET "/items" (q: str = "") -> [Item] {
    return [i for i in Item if q.lower() in i.name.lower()]
}

fn main() {
    serve(port=8000, data="data")
}
```

This is the whole service. It checks its input, answers in JSON and keeps the rows in the folder `data`. A route runs alone and completely, so two buyers cannot take the last item, and an answer is sent only after its changes are on the disk.

The question behind it: **can a model write a language it has never seen, from a description that fits in the prompt?** [SPEC.md](SPEC.md) is that description, the whole language in about 3,500 words. Paste it into the prompt and ask for a program.

**An experiment, version 0.2.7.** The code was written with LLM agents, and nobody independent has audited it. Do not trust it with data you cannot lose, and do not put it on the open internet. The language will change.

- All rows are in memory, so the data has to fit there.
- A service has one thread and its routes run one at a time: one that computes for long holds up the others.
- There are no packages and no editor support.
- It runs on Macs with Apple processors and on Linux, not on Windows.
- What is known to be wrong is in [KNOWN-ISSUES.md](KNOWN-ISSUES.md).

New in 0.2.7: the compiler is written in Zepto and makes machine code itself, so nothing needs Go any more, and a program is built in a fraction of a second; `zepto build --release` lets LLVM optimize it. New commands look for mistakes and give a model what it has to know (below). `import go` and `zepto emit` are gone. Data files of 0.2.6 open as they are.

## Try it

```
curl -fsSL https://raw.githubusercontent.com/zeptolang/zepto/main/install.sh | sh
export PATH="$HOME/.zepto/bin:$PATH"
```

The script ([install.sh](install.sh)) downloads one archive from the [releases](https://github.com/zeptolang/zepto/releases), checks its SHA-256 sum and unpacks it into `~/.zepto`; to uninstall, delete that folder and `~/.cache/zepto`. Save the program above as `shop.zepto`, start it, and call it from another terminal:

```
zepto run shop.zepto

curl localhost:8000/items -d name=lamp -d stock=3    # {"id": 1, "name": "lamp", "stock": 3}
curl localhost:8000/items/1/buy -d qty=5             # {"error": "not enough left"}
```

Or with the examples of this repository:

```
git clone https://github.com/zeptolang/zepto
cd zepto
zepto run tests/example.zepto < tests/example.in
zepto test examples/polls
zepto run examples/polls 8000 data
```

The last line starts a web service on port 8000 that keeps its tables in the folder `data`.

Nothing else has to be installed, except for `zepto build --release`: on a Mac clang 17 or newer (`xcode-select --install`), on Linux clang and lld 18 or newer (`apt install clang lld`). Tested with clang 18 (Ubuntu 24.04) to 22. On x86-64 the tests of the language and of services pass on a real processor; the long tests ran on an emulated one only.

The compiler takes about 20 ms for `examples/shop.zepto` on an Apple processor, the whole command `zepto build` less than 0.2 seconds, and with `--release` 1 to 5 seconds. The first build with `--release` takes some seconds more, because it compiles the runtime once and keeps it in `~/.cache/zepto`. There is no Zepto for Intel Macs or Windows.

| command | |
|---|---|
| `zepto run PATH` | compile and run; `PATH` is a file, or a folder whose `.zepto` files are one program |
| `zepto build PATH -o PROGRAM` | compile to a native program |
| `zepto build --release PATH -o PROGRAM` | the same, optimized by LLVM |
| `zepto build --target linux/arm64 PATH -o PROGRAM` | compile for another system: `linux/arm64`, `linux/amd64` or `darwin/arm64` |
| `zepto check PATH` | only report errors |
| `zepto test PATH` | run the `test` blocks of the program |
| `zepto fmt PATH` | rewrite in the standard style, which has no options |
| `zepto backup DATA DEST` | copy the data of a service, also while it runs |
| `zepto repair DATA` | copy a damaged data file without the lines that cannot be read |

These look for mistakes, or tell a model what it has to know:

| command | |
|---|---|
| `zepto explore PATH` | send a service some hundred thousand requests, made from its own types and rules, and print what goes wrong as tests that can be pasted |
| `zepto test --hostile PATH` | run the tests again with a restart before every request, every request twice, other servers that are down or answer nonsense, at other dates |
| `zepto spec PATH` | what a service offers: routes, input, answers, tables, who may do what; without `PATH` the language, [SPEC.md](SPEC.md) |
| `zepto context PATH` | the program in few tokens (`--budget N`), the most important parts first |
| `zepto replay RECORDING PATH` | play back what a service recorded (started with `ZEPTO_RECORD=FOLDER`), show the request that failed and the rows it read; `--test FILE` writes a test that fails in the same way |
| `zepto diff OLD NEW RECORDING` | run two versions on the recorded requests and list the answers and rows that differ |
| `zepto mcp FOLDER` | `check`, `test`, `run`, `fmt`, `spec`, `context` and `explore` as tools for an agent (Model Context Protocol, on stdin and stdout). They take only paths in `FOLDER`; a program that they run may do all that you may |

They do not replace a review. Of 30 mistakes that somebody else had planted in 15 real programs `explore` found 12: most crashes, some missing rights and checks, and hardly ever a wrong calculation, because the program does not contradict itself there.

## What the measurements say

Eight services that neither the language nor its designer had seen, written by Claude Haiku 5.5, three samples each, 24 programs per tool. Every tool came with an equally detailed reference sheet:

| | Zepto | Django | FastAPI + SQLModel | Go |
|---|---|---|---|---|
| work on the first try / after feedback | 19 / 24 | 21 / 24 | 19 / 24 | 12 / 24 |
| cost per service, cents | 2.07 | 1.99 | 2.81 | 3.68 |
| lines per service | 350 | 333 | 394 | 612 |
| attacks that found something, of 288 | 0 | 11 | 20 | 6 |

What to read into it:

- **Django is as cheap and as short.** The difference in cost is within noise (1.04x, 0.88-1.22). Zepto's advantages over it are speed and a single binary, not tokens.
- **The speed has a price.** Zepto keeps all rows in memory, so the data must fit into memory. The others store in SQLite. An answer waits until its changes are on the disk; requests that finish together share one `fsync`. Requests per second were measured with version 0.1, which compiled through Go, and not yet again.
- **Outside web services the unfamiliar language costs more.** On plain algorithm tasks Haiku needs 1.48x the output tokens of Go and gets 44 of 48 right on the first try (Go 48).
- It is one model, small programs and one run per comparison, made with version 0.1 and its description of 2,700 words. The language was designed by Claude, the family that was then measured.

All tasks, prompts, replies and scripts: [zepto-bench](https://github.com/zeptolang/zepto-bench).

## Storage

A route runs alone. If it fails, nothing it changed is stored. Changes are appended to `tables.jsonl` in the data folder, and the answer is sent after they are on the disk. The file records the tables it was written with: when the program's tables change, a start either carries every stored value into the new shape or refuses, changes nothing and prints the line to write ([SPEC.md](SPEC.md), "Changing tables"). `zepto backup DATA DEST` copies the data of a running service, `zepto repair DATA` deals with a damaged line ([SPEC-ops.md](SPEC-ops.md)). `tests/web/test_store.py` compares the storage with a model over random operations, restarts and kills; `test_schema.py` does the same for chains of table changes, and `test_crash.py` for a full disk and a failing `fsync`.

## Speed of plain code

Best of seven runs, seconds, the same algorithms in three languages (Go 1.27, GCC 14 with -O2, Linux ARM64 container on a laptop):

| | `zepto build` | `--release` | Go | C |
|---|---|---|---|---|
| prime sieve | 0.40 | 0.35 | 0.42 | 0.43 |
| matrix product | 0.10 | 0.04 | 0.07 | 0.03 |
| counting in a map | 0.05 | 0.04 | 0.34 | 0.04 (hand-written table) |
| longest common subsequence | 0.27 | 0.16 | 0.32 | 0.09 |

`tests/perf` has the programs. Integer overflow and list indexes are checked in both kinds of build, and both give the same results and the same errors. Four small kernels say little about other programs: on programs that nobody tuned Zepto for, Go is ahead so far.

## Examples

| | written by | lines |
|---|---|---|
| [polls](examples/polls) a service of three files with accounts, polls and pages, and [its tests](examples/polls/tests.zepto) | Claude, with the language; the example in SPEC.md | 96 |
| [shop.zepto](examples/shop.zepto) a shop with stock, coupons, orders and pages | Haiku 5.5 | 253 |
| [site.zepto](examples/site.zepto) a static site generator | Haiku 5.5 | 276 |

## Design

- **If a name exists in Python, it behaves as in Python.** One sentence replaces most of the library reference. `tests/diff_python.py` checks it on about 1,900 expressions.
- **One way to write each thing.** `and`, not `&&`; `len(x)`, not `x.len()`; `true`, not `True`. Other spellings are errors that name the right one. The exceptions are the two second spellings Haiku really used in 253 programs, `else if` and `a if c else b`: they compile, and `zepto fmt` rewrites them.
- **One look.** `zepto fmt` has no options and gives the same result whatever the input looked like. `tests/fmt_check.py` checks on collected model programs that it never changes their meaning or comments.
- **Errors name the fix**: `[int] has no method push_back` / `help: use append(x)`.
- **Known traps are designed out** instead of documented: integer overflow stops the program, maps keep insertion order, `pop(0)` is fast, `[[0] * 3] * 2` does not compile, optionals must be checked, `match` on an enum must be complete, and operands are evaluated left to right.

## Code

| folder | |
|---|---|
| `self/` | reading, checking and formatting a program |
| `selfgen/` | the checked program becomes an intermediate representation; `backup` and `repair` |
| `selfnative/`, `selfx86/` | from there to a program for ARM64 and for x86-64, with its own linker |
| `selfll/` | from there to LLVM, for `--release` |
| `selftools/` | `explore`, `test --hostile`, `spec`, `context`, `mcp` |
| `selfreplay/` | `replay`, `diff`; the runtime's part is `native/rt/record.c` |
| `native/rt/` | the runtime, C without a libc: memory, text, tables, HTTP; `native/tls/`: https for `fetch`, rustls |
| `release/` | the command `zepto`, and how a release is made |
| [SPEC-ops.md](SPEC-ops.md), [SPEC-python.md](SPEC-python.md) | running a service; known differences from Python |

Zepto was first written in Go. That source is in the history of this repository, last in version 0.2.7; comments that name files such as `runtime/web.go` mean it, and so do the headers of the tables `native/rt/unitab.h`, `unicase.h` and `errno.h`, which programs of that time made. Some tests compare with it: they take the last compiler of that kind, 0.2.6, from the variable `ZEPTO_REF`, and are not part of `tests/run.sh`.

The compiler is built by an earlier Zepto. `release/bootstrap.sh` downloads the published one that `release/SEED` names, checks its SHA-256 sum, and builds this source with it, then with the result, until two in a row are the same bytes. It needs Python 3, curl and patch:

```
release/bootstrap.sh
tests/run.sh build/zepto/bin/zepto
```

The second line runs the tests, with Python 3.12, and says which it leaves out: those that make the disk fail need Linux, on ARM64 with GCC, on x86-64 with clang, lld and llvm.

Four files in `native/rt/` are compiled ones, and the bootstrap takes them as they are: `rt_arm64.elf` and `rt_amd64.elf`, which `native/rt/build.sh` and `native/x86/build.sh` make again from the C beside them (with GCC 14.2 and LLVM 22.1.8 the same bytes), and `tls_arm64.elf` and `tls_amd64.elf`, which `native/tls/build.sh` makes with Rust.

## Name

Search for "zeptolang". It has nothing to do with Zepto.js, the zepto Lisp or the delivery service.

MIT license; parts by others are listed in [THIRD-PARTY.md](THIRD-PARTY.md).
