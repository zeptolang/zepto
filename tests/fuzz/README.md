# Fuzzing the compiler

Random and broken programs for `zepto`, and random expressions and short programs compared with Python 3.12.
Everything depends only on the seed, so every result can be repeated with one command.

## What is checked

1. **The compiler never crashes or hangs**: `zepto emit` (and `check`, `build`) ends within 10 s (60 s on a second try)
   with exit status 0 or 1, never with a Go panic; an error has a message of the form `file:line:col: error: ...`.
2. **The generated Go always builds**: no "internal compiler error" (exit status 3). All emitted Go is type-checked
   at once by `gocheck/` (go/types in one process, a few ms per program); what fails is confirmed with `zepto build`.
3. **`zepto fmt`** does not crash, is idempotent, keeps the comments and does not change the meaning
   (the generated Go before and after is the same, or the same errors are reported).
4. **Generated programs run** without a Go panic or a hang (a Zepto runtime error is fine).
5. **Python**: an expression prints what Python prints, and fails at run time where Python raises; a short program
   with statements prints the same lines as the same program in Python.

## Sources

- `progen.py`: a grammar generator of programs that are correct by SPEC.md: structs with defaults and methods, enums
  with payloads and `match`, functions with default parameters, closures and nested `fn`, `if`/`while`/`for` over
  lists, strings, maps, `enumerate`, `zip`, `try`/`catch`/`fail`, optionals with narrowing, tuple unpacking,
  list/map/set methods. About 97% of them pass `zepto check`; the rest are listed in `gen-refused.txt`.
- `mutate.py`: mutations of real programs: `tests/**/*.zepto`, `examples/`, `tests/fmt/messy.txt` and all programs
  written by models in `../zepto-bench/results` (about 520 different files together): delete,
  duplicate, swap and insert tokens; delete, duplicate, swap and move lines; cut the file at any byte; insert bad bytes
  (invalid UTF-8, NUL, BOM, U+2028); replace types, names, numbers, strings and operators; rename a name everywhere;
  splice in lines of another program. 1 to 3 mutations each.
- `exprgen.py`: typed random expressions over int, big, float, bool, str, lists, maps, sets, tuples and optionals:
  arithmetic with negative numbers (`//`, `%`, `divmod`, `trunc_div`), `**`, shifts and bit operators, comparison
  chains, `and`/`or`/`not`, `in`, slices with steps, f-strings with random format specs (checked with Python's
  `format` first), string methods, `sorted`/`min`/`max` with `key=` and `reverse=`, comprehensions, `range`, `zip`,
  `enumerate`, `int()`/`float()`/`parse_int()`/`parse_float()` of odd texts, `??` and `!`, `if` expressions. Each node
  is written twice, in Zepto and in Python; the Python text is evaluated to get the expected output.
- `stmtgen.py`: short programs over `xs: [int]`, `ys: [str]`, `m: {str: int}`, `s: {int}`, `n`, `f`, `t` with
  `append insert pop remove sort(key=, reverse=) reverse extend +=`, item assignment, `pop/setdefault/update` on maps,
  `add/discard/remove` on sets, augmented assignment, `if` and `for` loops; the same program in Python is run with `exec`.

- `gocalls.py` (SPEC-go.md): every exported function of about 50 Go standard packages (`go doc -short`), called
  with arguments made from its Go signature (which the compiler's own error message gives). Only compiled, never
  run. In the long run only (about 80 s); `--only gocalls` alone.

Expressions are compiled in batches (150 per function, a few thousand per program; each in `try { print(e) } catch`)
so that one `go build` serves thousands of them. What `zepto check` refuses is dropped by the line number of the error
and listed in `refused.txt`; what makes Go that does not build is found by the `//line` positions (or by halving)
and reported on its own.

## How to run

The compiler is built from the working copy (`go build -o build/zepto .`); everything runs in the
container.

    python3 tests/fuzz/zfuzz.py build/zepto --quick            # seed 1, ~30 s (~45 s the first time); tests/run.sh
    python3 tests/fuzz/zfuzz.py build/zepto --long --seconds 1800   # seeds 1000, 1001, ... for 30 min
    python3 tests/fuzz/zfuzz.py build/zepto --seed 1007 --rounds 1 --only pydiff --exprs 6000   # repeat one part
    tests/fuzz/found/run.sh build/zepto                        # the findings: "N of M reproduce"

Parts (`--only`, comma-separated): `mutate`, `gen`, `fmt`, `pydiff` (expressions), `pyprog` (short programs),
`gocalls` (Go packages; added by itself to `--long`).
Sizes: `--mutants --programs --runs --fmt --exprs --shorts`. `--all-known` also generates what the known differences
below are about (to check whether they are fixed). Findings go to `--out` (default `build/fuzz-out/`): one folder per
kind (`crash`, `hang`, `ice`, `fmt`, `message`, `runtime`, `pydiff`, `pyprog`) with the program and a `.txt` with the
details, and `pydiff.txt`, `pyprog.txt`, `refused.txt`, `gen-refused.txt`. The exit status is 1 when a finding does not
match a line of `known.txt`.

To repeat everything on the branch `next`: build `build/zepto` there, then run `tests/fuzz/found/run.sh build/zepto`
(what is fixed shows as `fixed`) and the long run; delete lines of `known.txt` and the `KNOWN` entries in `exprgen.py`
whose findings are fixed, so that a regression shows up again.

The quick run mutates only the fixed copy in `corpus/` (tests and examples of 0.1), so new tests
and a missing `zepto-bench` do not change it; the long run takes all `tests/**/*.zepto`, `examples/` and
`../zepto-bench/results`. No run builds with the shared Go cache (it would grow by several MB for each different
program): the quick run keeps `build/fuzz-gocache` in the working copy (emptied when over 300 MB, so the standard
library is built once), a long run a cache in its temporary folder, emptied after each round. When the quick
run fails in `tests/run.sh`, its findings are copied to `tests/fuzz/last-failure/` (not in git).

## What has been run

| part | quick (seed 1, ~25 s) | long run, seeds 1000-1014 (43 min) |
|---|---|---|
| mutated real programs (emit + gocheck) | 500 | 60 000 |
| generated programs (emit + gocheck) | 120 | 9 000 (8 990 accepted by `zepto check`) |
| generated programs built and run | 4 | 300 |
| `zepto fmt` checks | ~310 | 33 750 |
| Go programs type-checked by gocheck | ~170 | 14 928 different |
| expressions compared with Python | ~2 000 | 89 861 |
| short programs compared with Python | ~130 | 7 960 |
| Go standard library calls compiled (`gocalls`) | - | 559 (51 packages) |

A control run with the final tools (seeds 2000-2002, 10 min, own Go cache) added 13 800 compiled programs,
18 000 expressions, 1 567 short programs and 559 Go calls, and found nothing that `known.txt` and `exprgen.KNOWN`
do not cover (two leftovers were covered afterwards). A long run uses its own `GOCACHE` in its temporary folder and
empties it after every round (about 600 MB at most); built programs are deleted right after they run.

Plus the runs while the tools were written (about 30 000 more expressions and 4 000 short programs). The long run
was made before some false alarms of the harness were fixed (newline translation of `\r`, comment matching); the
findings it gave were checked by hand.

## Differences from Python that are not compared

Intentional by SPEC.md:
- `int` overflow is a runtime error (`C()` in the Python text); `big` is unlimited. `-9223372036854775808` is an `int`.
- A computed index or slice bound that is negative is a runtime error (`I()`); a literal `-1` works as in Python.
- `len`, `s[i]`, `s[a:b]`, `find`, `rfind`, `count` count bytes: compared only for ASCII text (`A()`).
- `true`, `false`, `none` when printed (`S()`); sets keep insertion order, so a set is printed through `sorted()`.
- `str.is...()` look only at ASCII: compared only for ASCII text.
- `[[0] * w] * h` is refused ("this would repeat the same [int]"); not generated.
- `x ** -2` (a literal negative exponent) is a float; a computed negative exponent of an int is a runtime error,
  Python gives a float. Not compared.
- After `=>`, in an `if` branch and in a lambda body, `{` starts a block, so a map or set literal there is
  generated in parentheses.
- `sum([])` of a `[float]` is `0.0` (Python `0`).

Outside the comparison because Python's behaviour is accidental: a sort key that reads the list being sorted (CPython
empties it meanwhile); `min`/`max`/`sorted` over NaN; `list(range(...))` of more than 60 elements, repeats and widths
over 60 (only to keep things small).

Known findings, left out by the generator until they are fixed (`exprgen.KNOWN`, turned back on by `--all-known`):
compiler-02 (`-0.0` in constants), 03 (math overflow and domain errors), 04 (float formats for big), 05 (`pow` with
negative modulus), 06 (repr of non-printable characters), 07 (`1_000` and Unicode digits), 08 (float `sum`),
09 (format details), 10 (last digit of float `**`), 11 (sign of float `//` and `%`), 12 (Unicode special casing),
13 (`\x1c`-`\x1f` and line ends), 23 (`round` with negative digits), 24 (eager comparison chains). compiler-01, 14,
21 (crash), 22 (Go that does not build), 25 and 26 (`zepto fmt`) are matched in `known.txt` instead.

## Findings

Each one has a test in `found/` (it fails while the bug is there; `found/run.sh` says "N of M reproduce").

| NN | importance | what |
|---|---|---|
| 01 | Go does not build | float constant expression out of range: `1e308 * 10.0` |
| 02 | wrong result | `-0.0`, `0.0 * -1.0` in constants print `0.0` |
| 03 | wrong result | `10.0 ** 400.0`, `exp(1000.0)`, `log(0.0)`, `log(-1.0)` give inf/nan, Python raises |
| 04 | valid program refused | `f"{b:e}"`, `.2f`, `%`, `g` refused for big |
| 05 | wrong result | `pow(a, b, m)` with m < 0 fails |
| 06 | wrong result | repr does not escape non-printable characters (`\x85`, `\u2028`, `\u3000`, `\xad`) |
| 07 | wrong result | `int("1_000")`, `float("1_0.5")`, `int("\u0663")` fail |
| 08 | wrong result | float `sum()` is not Python 3.12's compensated sum |
| 09 | wrong result | format: `#` with g/G, `inf` with E/G/%, explicit fill with the 0 flag |
| 10 | wrong result | float `**` differs in the last digit (Go math.Pow) |
| 11 | wrong result | float `//` and `%` give -0.0 where Python gives 0.0; `0.5 // -inf` is nan |
| 12 | wrong result | `upper`/`lower`/`capitalize` without Unicode special casing (ß, ﬁ, ŉ, İ, ǆ) |
| 13 | wrong result | `split()`/`strip()` miss `\x1c`-`\x1f`; `splitlines()` splits only at `\n` |
| 14 | Go does not build | index folded to a negative constant: `xs[max(-9, -3)]`, `xs[~1]`, `xs[2 \| -20]` |
| 15 | bad message | a computed negative index is reported as `[1] with length 3` |
| 16 | bad message | the type of `none` is shown as `??` |
| 17 | valid program refused | `=> { a, b = b, a ... }` in a match arm is read as a set literal |
| 18 | wrong result | `x + y * z` on floats is fused (FMA) on arm64 and differs from Python |
| 19 | bad message | `set.remove` of a missing element says "is not in the map" |
| 20 | wrong result | a global set by a function that reads a later global sees 0 / nil — fixed (task 1), test removed |
| 21 | crash | `fn f(self) { ... }` outside a struct or enum: nil pointer in check.go |
| 22 | Go does not build | field rule limits out of range: `int(99999999999999999999999..100)`, `str(..1e309)` |
| 23 | wrong result | `round(2.304e+29, -1)` is `2.3039999999999995e+29` |
| 24 | wrong result | `a < b < c < d` evaluates b and c even when `a < b` is false (side effects, errors) |
| 25 | `zepto fmt` fails | "formatting is not stable" (exit 3) for a block inside a block: `fn main() {{{}}}` |
| 26 | `zepto fmt` changes meaning | `2. 0` (field of an int, an error) becomes `2.0` (a float) |
| 27 | wrong result | a comparison chain evaluates its operands out of order (found by review-f) |
| 28 | wrong result | `round(1250, -2)` is `1200.0`, Python `1200` (review-f) (fixed: `tests/like_python.zepto`) |
| 29 | bad message | `f"{1:99999999999999999999d}"`: Go's "makeslice: len out of range" (review-f) |
| 30 | valid program refused | `if c { {1, 2} } else { {3} }`: `{3}` is read as a block (review-f) |
| 31 | `zepto fmt` fails | "formatting is not stable" for `- -x` and `+ +x` (fixed) |
| 32 | wrong result | a change to a copy of a row part is lost without an error: `p.bump()`, `for p in b.parts`, `o` narrowed (fixed: `lost.go`) |
| 33 | `zepto fmt` fails | "not stable" on `int? ?`, which the checker accepts (it refuses `int??`) |
| 34 | wrong result | `#` with precision 0 drops the point: `f"{x:#.0f}"` is `100`, Python `100.` (fixed: `tests/like_python.zepto`) |
| 35 | wrong result | `=` alignment with the 0 flag pads with spaces; zeros are not grouped with `0=` (fixed: `tests/like_python.zepto`) |
| 36 | wrong result | `%` format of 1e308 prints Go's `+Inf%` (fixed: `tests/like_python.zepto`) |
| 37 | Go does not build | `d.e = fail("x")`, `xs[0] = fail("x")` (fixed: `tests/never.zepto`) |
| 38 | Go does not build | `1e308 * float(7)` still folded; `-float(0)` prints `0.0` (fixed: `tests/consts.zepto`) |
| 39 | bad message | `import go "\x00"`: "cannot ask the go command" (exit 2) |

Fixed in `next` by `core` (b4b8b8b): 01, 02, 14, 21, 22, 25 (their tests are now regular tests: `tests/consts.zepto`,
`tests/errors/self.zepto`, `tests/errors/limits.zepto`, `tests/fmt/messy.txt`); 20 by task 1. Their tests were removed
from `found/`, their lines from `known.txt` and `exprgen.KNOWN`.
Fixed in `next` 2adb783 (`fix-compiler`): 03, 04, 05, 06, 07, 08, 09, 11, 15, 16, 17, 18, 19, 24, 26, 27, 31, and the
`\r` part of 13; their tests left `found/` and the generators compare those things again. Open: 10, 12, 13 (rest),
23, 28, 29, 30. The long run on `next` 2adb783 (seeds 5000-5010, 16 min: 66 000 expressions, 6 144 short programs,
50 600 compiled programs, 24 750 fmt checks, 220 runs, 559 Go calls) found 32-39. Integer and float leaves are also written as `parse_int("5")!` / `parse_float("1.5")!` a quarter of
the time, so that Go cannot fold them and the run-time code is compared.

14 and 17 were found in generated programs, 18 in the short programs, 21, 22, 25 and 26 in mutated programs of the
benchmark, 19 and 20 by hand-written probes of odd declarations (cyclic types, `main` with parameters, recursive
defaults, initialisation order); the rest by the expressions. `tests/fuzz/reduce.py` makes a failing program small
(lines, then tokens). No hang of the compiler was found; the only compiler crash is 21.

Seen, not filed: compile time grows fast with nesting (a list literal nested 300 deep takes 4 s, 2 000 deep over
2 minutes); a fatal Go error (out of memory) loses the buffered output printed before it.
