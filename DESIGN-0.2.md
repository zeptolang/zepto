# Zepto 0.2: design decisions

Status: frozen after wave 0 (written by the lead, reviewed by `review-o`). Only the lead changes syntax.
Every section says what the user sees, gives an example, and says what `SPEC.md` gains. `SPEC.md` is 2,742
words now and may not pass 3,500 (budget at the end).

Goal of 0.2: a project can be *maintained* in Zepto, not only written in one reply: several files, tests next
to the code, tables that change without losing data.

Principles: one way for each thing; a Python name behaves as in Python; nothing that already compiles changes
meaning; no stored value ever disappears unless the author wrote a line that says so.

**New words are contextual, never keywords.** `test`, `assert`, `call`, `was`, `drop`, `migrate`, `every`,
`fetch` are recognised only in the positions described below, the way `table` and `route` are today
(`parser.go`); none is added to the lexer's keywords. Collected model programs use `fn drop`, `let was` and
the like: acceptance for every change to the parser is that all programs in `zepto-bench/results` give the
same `zepto check` result (and the same `emit`, where they compiled) before and after.

## 1. Programs of several files

**A program is a file or a folder.** All `.zepto` files in the folder and in its subfolders form one program.
Names are shared between files, the order of files and declarations does not matter, and there are no imports
and no namespaces. Subfolders only organise.

```
shop/
    main.zepto        fn main() { serve(port=int(args()[0]), data=args()[1]) }
    users.zepto       table User { ... }   fn auth(req: Request) -> User { ... }
    orders/routes.zepto
    orders/tests.zepto

zepto run shop 8000 data      zepto build shop -o shop.bin      zepto check shop
zepto fmt shop                zepto test shop                   zepto emit shop
```

- Every command that took `FILE.zepto` also takes a folder. A single file works exactly as before.
- Files and folders whose name starts with `.` or `_` are skipped. Files are read in sorted path order, so
  results are deterministic. Symlinks are not followed.
- `build DIR` without `-o` writes the program into the folder, named after it: `shop/shop`.
- **Global `let`s are initialised in dependency order**, as in Go: a global that uses another one (directly or
  through functions it calls) comes after it, wherever they are declared; otherwise by path, then line. A
  cycle is a compile error that names both places. (Today the order is the order of declaration, and a use
  before the declaration is an error or, through a function, a silent zero value; so this changes no program
  that worked.) Only what runs while the first value is computed counts: globals named in the value, and
  globals in the bodies of functions it calls, including a function handed to a built-in such as
  `sorted(xs, key=f)`. A function that is only named (`{"help": help}`), the body of a function value, and
  a function handed to a function of the program are not dependencies; there the old order and the old
  silent zero remain (known gap, found by the review). A built-in name used in the first value of a global
  that stands above a global of the same name in the same file still means the built-in
  (`let max = max(3, 4)` compiled in 0.1).
- `import go "..."` holds for the whole program; the same import in several files is not an error.
- Exactly one `fn main()`. `zepto fmt DIR` formats each file by itself.

Errors (the texts of existing messages stay as they are in 0.1, for example `` `x` is not declared ``;
only the file and the `help` are new):

```
orders/routes.zepto:14:9: error: unknown name `chekout`          (the path is relative to the folder given)

users.zepto:12:4: error: `auth` is declared twice
    also declared at main.zepto:40:4

main.zepto:7:13: error: unknown name `User`                       (when one file was given)
    help: `User` is declared in users.zepto; build the folder: zepto build .
```

Runtime stops (the trace of a runtime error, a failed `!`, the 500 log of a route) name the file by the same
relative path, not by its base name: `orders/routes.zepto` and `users/routes.zepto` must differ. The third
error is found by looking for a top-level declaration of the name in the other `.zepto` files of the same
folder, only after an unknown-name error occurred.

`SPEC.md`: the first bullet of "Program" is rewritten, about 45 words: "A program is one file, or a folder:
all `.zepto` files in it and its subfolders are one program. Names are shared, order does not matter, there
are no imports. `zepto run .`, `build`, `check`, `fmt` and `test` take the folder."

## 2. Tests in the language

```
test "a second vote is refused" {
    let ann = token_of("ann")                     # an ordinary fn of the program that registers and logs in
    let p: PollOut = parse_json(call("POST", "/polls", token=ann, body=NewPoll("Tea?", ["yes", "no"])).body)
    assert call("POST", f"/polls/{p.id}/votes", token=ann, body={"option": 1}).status == 204
    let again = call("POST", f"/polls/{p.id}/votes", token=ann, body={"option": 0})
    assert again.status == 409, "voting twice must be refused"
    assert len(Vote.all(poll_id=p.id)) == 1
}
```

Three new things, no new type:

1. **`test "name" { ... }`**, a top-level declaration, in any file. The name is a plain string literal; two
   tests with the same name are a compile error.
2. **`assert condition`** and **`assert condition, "message"`**, as in Python. It is a statement and works in
   any code: a failed `assert` is a runtime error like `fail`. When the condition is a comparison
   (`== != < <= > >= in not in`), the failure shows both sides. `assert(x, "m")` is an error whose help says
   to write it without parentheses (in Python it would always pass). If both sides print the same and are
   structs, the help says that `==` on structs means "the same object" and to compare `to_json(a)`.
3. **`call(method, path, body=none, token="", headers={}) -> Response`** runs one of the program's own routes
   without a network. `path` may contain a query string. `body` is any value `to_json` accepts and is sent as
   JSON. `token` becomes `Authorization: Bearer`. The result is the existing `Response` struct: `status`,
   `body` (the text), `type`, `headers`. Typed results are read with the existing `parse_json`. `call`
   directly in the body of a `route` is a compile error; a `call` reached while a route runs (through a
   function) is a runtime error. No call-graph analysis.

A program that declares its own `assert` or `call` keeps its meaning: the declaration wins, as for other
built-in names. After `assert`, a `(` or `[` is read both ways, with or without a space before it; the
reading that goes further wins, and if both end at the same place the program's own declaration decides.

As built (decisions of `core`, accepted by the review): `zepto test X` with one argument takes `X` as the
path if it exists and as the filter for `.` otherwise; a filter that matches nothing is exit code 1 (a typo
must not look green), a program without tests prints `0 tests` and exits 0; `exit()` and `serve()` in a test
fail that test; a test that still runs after 30 seconds is reported and the rest is run by a new process;
both sides are not shown for chains (`a < b < c`) and for `x != none`; `zepto test` still needs `fn main()`.

Semantics:

- `zepto test [PATH] [FILTER]` (`PATH` defaults to `.`) builds the program with its tests and runs every test
  whose name contains `FILTER`. `main()` is not run, so `serve` options are the defaults. **Every test starts
  with empty tables and freshly initialised globals**; tables live in memory only, nothing touches the disk.
- Inside `call` a route behaves exactly as when served: parameter rules, 400/404/413 answers,
  `fail(status, ...)`, undoing its changes when it fails. A runtime error in a route is a 500 answer; its
  trace is kept and printed if the test fails.
- Test code outside `call` reads and changes tables directly (for setup and for checking). What the test
  changed is committed before each `call`, so a failing route undoes only its own changes.
- A test fails on a failed `assert`, an uncaught `fail`, a runtime error, or after 30 seconds. Tests run in
  source order (path, then line); a failing test does not stop the others. Exit code 1 if any test failed.
- `build`, `run`, `check` and `emit` type-check `test` blocks, so they cannot rot, but generate no code for
  them: tests are not in the built program. (Functions used only by tests are ordinary functions.)

Output, made to be read by a model that does not know the runtime:

```
ok    polls/tests.zepto:3   register and log in
FAIL  polls/tests.zepto:14  a second vote is refused
    polls/tests.zepto:19: assert again.status == 409, "voting twice must be refused"
        left:  204
        right: 409
    last call: POST /polls/1/votes -> 204 (no body)
ok    polls/tests.zepto:24  only the owner deletes a poll
3 tests, 1 failed
```

The example moves to a folder: `examples/polls/polls.zepto` (the program, unchanged) and
`examples/polls/tests.zepto` with tests for logging in, access rights and voting. `tests/run.sh` runs them.

`SPEC.md`: a new section "Tests", about 115 words with a five-line example.

## 3. Compiler errors

- **Several syntax errors per run.** After a syntax error the parser skips to the next line that starts in
  column 0 with a top-level declaration (`fn struct enum table route type let test import migrate drop
  every`). One error per broken declaration; no recovery inside a body.
- **No false consequences.** If there is any syntax error, types are not checked at all in that run. At most
  20 errors are shown, then `and N more`.
- **Every message names the fix.** Run every collected model reply in `zepto-bench/results`; list each
  refusal with its message in the merge description; a message without a usable `help:` gets one.
- **`zepto check --json PATH`** prints one JSON list and nothing else, for agents and editors:
  `[{"file": "users.zepto", "line": 12, "col": 4, "severity": "error", "message": "...", "help": "..."}]`
  (`help` may be `""`; exit code 1 if the list is not empty). Lines and columns start at 1; columns count bytes.

As built (decisions of `core`, accepted by the review): the parser also resynchronises at `def class func
function impl interface trait pub static const var` in column 1, so that a foreign declaration after a broken
one is reported instead of swallowed; a rule in a type alias (`type Role = str("admin" | "member")`) is
applied wherever the alias is the type (before, it was accepted and silently ignored); in `call`, a `str`
body is sent as text and everything else as JSON; `Response(body)` takes `Html`; five or more equal test
failures in a row are printed once.

**Rows (findings 01-04 of the runtime hunt).** A list, map, set or struct in a row is changed through the
row, at any depth, also through a method of the part that changes `self`. Everything else that is read out
of a row is a copy. A change to such a copy that nobody reads afterwards is a compile error ("this change is
lost"), and so is handing a part of a row to a function that changes its argument and returns nothing.
Known gaps (after the merge): a change to a part of a temporary value (`sorted(row.parts)[0].qty += 1`,
`row.meta.setdefault(k, {})[x] = 1`) silently changes the copy; a change through a second name of the copy
is not seen by the "lost" check.

`SPEC.md`: one sentence each for named rules and `Response(Html)`; the last bullet of Tables is rewritten.

## 4. Tables and data

### 4.1 Changing tables

The data file records the schema it was written with: tables, columns and their types, compared
**recursively** (a struct in a column that loses or renames a field has changed its type). At start the
program compares it with its own tables. **Rule: every stored value is either carried into the new schema,
or the author wrote a line that says it may go. If neither, the program does not start, changes nothing, and
prints the line to write.**

| change | what the author writes | what happens to stored rows |
|---|---|---|
| new column with a default, or of type `T?` | `priority: int = 0` | the default |
| new column without a default | a `migrate` that assigns it | refuses to start without one |
| column renamed | `title: str was name` | values move |
| table renamed | `table Task was Todo { ... }` | rows and ids move |
| column removed | `drop Task.notes` (top level) | values are deleted |
| table removed | `drop Todo` (top level) | rows are deleted |
| type widened: `int`→`float`, `int`→`big`, `T`→`T?`, enum with more variants, struct with new defaulted fields | nothing | converted |
| any other change of type; a value computed from old ones; rows that must be fixed, split or removed | `migrate` | changed by the author's code |
| `unique` added | nothing, or a `migrate` that deletes or changes the duplicates | refuses to start if stored rows collide, naming both ids |

A table without stored rows may change freely.

The general tool:

```
struct OldTask { minutes: float, note: str }             # the stored columns that the new table no longer has

migrate (row: Task, old: OldTask) {
    row.seconds = round(old.minutes * 60)
    if old.note != "" { Comment.add(task_id=row.id, text=old.note) }
}
```

- `migrate (row: T) { ... }` or `migrate (row: T, old: S) { ... }`, top level; at most one per table. `T` is a
  table, `S` an ordinary struct. The body is ordinary code without a result.
- Before the body runs, `row` already holds everything the table above carries by itself: columns with the
  same name and type, `was`, widened types, defaults. Columns that could not be filled hold the empty value
  of their type until the body assigns them. `old` is the stored row read as `S`, the way `parse_json` reads
  a struct: by column name, unknown columns ignored, missing ones take `S`'s defaults.
- The body may assign columns of `row`, call `row.delete()`, and read and add rows of other tables (all
  tables are first carried by the table above, then the `migrate`s run in source order: path, then line).
- **A `migrate` runs once per data folder: at the first start of a program that contains it, for every
  stored row of `T`**, whether or not columns changed (so it also repairs values). It is recognised by a hash
  of its text as `zepto fmt` prints it, together with the declaration of `S` (never of the compiler's
  internal tree: a new compiler must give old programs the same hashes, and a test pins a value). So
  reformatting and comments do not run it again, but a changed `migrate` is a new one. `row` itself cannot be
  assigned, only its columns. The data file
  records the hashes that have run; a `migrate` that has run does nothing and may stay or be deleted. On a
  data folder without rows of `T` it is recorded as run.
- Checked before any row is touched: every stored column of `T` is carried, or is a field of `S` with the
  stored type, or has a `drop`; every column of `T` that cannot be filled is assigned somewhere in the body
  (`row.c = ...`, found syntactically); every field of `S` without a default is a stored column of that
  type. If the `migrate` in the source has already run and the schema still needs an answer, the message
  says that it has run and must be replaced by a new one.
- Every schema change, also one that `was`, `drop` or a default resolves, is all or nothing: rows are
  converted (as a stream, row by row; nothing requires all rows in memory at once), `unique` and types are
  checked, then the file is written anew (new file, `fsync`, rename) and the old file is kept as
  `tables.jsonl.before-<unix time>`. A failure in a `migrate` body refuses the start and names the row id.
- `was` and `drop` may stay in the source: when the stored schema no longer has what they name, they do
  nothing. A `was` or `drop` that names a column which is also declared in that table does not compile.

Messages name file, line and the fix; when exactly one new column has the type of a vanished one, the
message offers the finished line:

```
data/tables.jsonl: 214 stored rows of `Task` have a column `notes` that the program no longer has.
    if it was renamed, write:        details: str was notes       (tasks.zepto:4, in table Task)
    if the values may be deleted:    drop Task.notes
The program did not start and the data was not changed.
```

**File format.** The first line of a 0.2 file is `["zepto-data", 2, {schema and migrate hashes}]`. A 0.1
program that is started on such a file stops on that line before it changes anything (it must: 0.1 ignores
tables it does not know and drops them when it compacts; a test runs the compiler of `main` against a 0.2
file). A 0.1 file has no schema: its schema is the declared one where the stored values read as the declared
types, plus every column and table found in the rows that the program does not have (those need `was` or
`drop` like any other). A file written with a newer schema than the program is a schema change like any
other, so an old build on new data refuses to start instead of dropping columns.

`SPEC.md` (Tables, about 150 words): the first six rows of the table in a sentence each, `migrate` with a
three-line example and "runs once, at the first start after it was added", and "Otherwise the program
refuses to start and names the line to add."

**As built (this replaces what is said above about how a `migrate` is recognised).** The night showed that
recognising a `migrate` by a hash of its text loses data: an edited old one ran a second time, and two merged
into one wiped a column. Now: `migrate "name" (row: T, old: S) { ... }` has a required name and runs once for
that name on a data folder; a table may have any number, they run in source order, and one that has run does
nothing. Every field of `S` must be a column that is stored now. A stored column that is not carried by itself
is answered only by a field of `old` in a migrate of this start or by a `drop`; assigning the new column is
not an answer. If a migrate that has run was changed and its table (or a table its code names) changes in
this start, the program refuses to start; without a change of the table it only warns. `int` to `float` is
carried only if no stored value loses digits, at any depth. In a 0.1 file a key of a struct that the program
does not have needs an answer like any other. `unique` inside a migrate is checked after the pass. Any
start that changes stored rows keeps a copy of the file as it was. A second process on the same data folder
does not start. Text that is not UTF-8 cannot be stored in a table. The file is also written anew while the
service runs when it is mostly history (requests wait about 0.35 s at 190 MB).

### 4.2 Writing to disk before the answer

- A route's changes are appended to the journal while it still runs alone, as today. It then releases the
  lock, and **its answer is sent only after an `fsync` that covers the journal as it was when the route
  finished** (one syncing goroutine; all requests that finished while the previous `fsync` ran share the next
  one: group commit). This holds for routes that only read too, so no answer ever shows a change that is not
  on disk; when nothing is waiting to be synced, nobody waits.
- Measure "create a row" with 32 clients before and after, in the container (the host has no Go; Go's
  `File.Sync` already uses `F_FULLFSYNC` on macOS). **If it stays at or above 10,000 requests per second,
  this is the only mode.** If not, `serve(..., sync="answer" | "second")` with the faster one as default and
  the honest promise for `"second"`: "a power failure loses at most the last second". Numbers go to the report.
- **A refused write** (full disk): the route is undone in memory while it still holds the lock, the file is
  truncated back to its length before the write (a partial line must never stay: the next line would be
  glued to it), and the client gets 500. **A failed `fsync`**: the file is truncated to the synced length,
  the waiting answers become 500, memory is reloaded from the file, and routes that change something answer
  503 until a write succeeds again; reads keep working. No acknowledged change is ever lost; no refused
  change is ever visible after a restart.

### 4.3 Failures (each is a test)

Kill at any moment (extend the existing test to the new format and to schema changes, which must be
restartable at every step); full disk (4.2); a damaged line in the middle of the file: refuse to start, name
the line, offer `zepto repair DATA`, which writes a repaired copy next to the file and reports the table and
row ids it left out, never guessing silently; old file with new program and new file with old program (4.1).

### 4.4 A copy while the service runs

`zepto backup DATA DEST`. The journal is append-only and every line is one whole transaction, so any prefix
that ends at a line end is a consistent state (a plain `cp` is already nearly right). The command copies the
file up to its last complete line, checks that every copied line parses, `fsync`s and renames into place. It
needs no cooperation from the running service. Rewrites of the file rename a complete new file into place,
so a copy sees one file or the other.

`SPEC.md`: nothing; `backup`, `repair` and `sync=` go to the separate sheet `SPEC-ops.md`.

### 4.5 The line between tables and storage (agents `data` and `big-storage`)

- **Tables** = what a Zepto program can observe: ids, `unique`, `find`/`all` results and their order, a route
  running alone and being undone, the schema rules of 4.1, the meaning of `tables.jsonl`, the journal and its
  group commit. Owner: `data`, in `runtime/table.go` and the new, always compiled `runtime/schema.go`
  (reading a journal as a stream, comparing schemas, converting stored rows one by one; it must not depend on
  how rows are kept afterwards). Its signatures are written down in `notes/schema-api.md` early.
- **Storage** = how rows are kept and found when they do not fit in memory. Owner: `big-storage`, in new
  files `runtime/disk_*.go` behind the build tag `zeptodisk` (set when `ZEPTO_STORE=disk` at build time).
  Recommended shape: **`tables.jsonl` stays the source of truth in both modes** (so the journal, group commit,
  `backup`, `repair` and schema changes are shared, not written twice), and the disk engine is a persistent
  index and row cache that can always be rebuilt from the journal and resumes from a recorded journal
  position; the seam inside `table.go` is then a small row store (`put take get scan lookup size`). One row
  is one object within a route (otherwise `==` breaks). `big-storage` may prove a different shape better; it
  says so with numbers.
- `data` is not asked to restructure `table.go` for the seam tonight: the base must not wait for the bet.
  `big-storage` introduces the seam in its own branch and reconciles with `data`'s merged work; the bet is
  merged only if every table test passes unchanged in both modes.
- Generated code for tables (`tableDecl` in `web.go`) and the parsing of `was`, `drop`, `migrate` belong to
  `data` in wave 1, as one small early commit that is merged before the rest (see "Order").

## 5. Services (wave 2; decided now because it touches "a route runs alone")

- **`fetch(url, method="GET", body="", headers={}, timeout=10.0) -> Response`**, the existing struct. A
  network error or a timeout is a `fail` that `try` can catch; an answer with any status is a result, not a
  failure.
- **While a route waits in `fetch`, other routes run.** To keep "all or nothing", a route may call `fetch`
  only **before its first change to a table**; afterwards it runs alone again. A `fetch` after a change is a
  runtime error whose message says to fetch first. Rows read before a `fetch` may be stale after it: read
  them again (a row that was deleted meanwhile cannot be changed: the existing error).
- **`every SECONDS { ... }`**, top level (work on a schedule is item 2 of task 5): runs like a route (alone,
  undone on failure, `fetch` first), never two runs of the same block at once, first run one period after
  start. Not run by `zepto test`.
- As built (decisions of `services`, in full in `notes/design-services.md`; accepted by `review-f` after four
  rounds): in `zepto test`, `fetch` reaches no network and `fake_fetch(prefix, Response(...))` answers every
  URL that starts with `prefix`; `fetch` does not follow redirects (a 3xx answer is the result). A body
  (`body: Struct`, `name: T = body`) is also read from an HTML form, urlencoded or multipart, with the rules
  of its fields. `req.cookie(name) -> str?`; `r.set_cookie(name, value, max_age=none)` always sets `HttpOnly`,
  `SameSite=Lax` and `Secure`. A parameter of type `Upload` or `Upload?` is a file of a multipart form
  (`filename`, `type`, `data`; in memory, within `max_body`). Streaming answers are designed on paper only.
- **Hashing a password does not hold the lock** (finding 09 of the runtime hunt: one client with 32
  connections slowed every write down to 64-315 ms). While `hash_password` or `check_password` computes,
  other routes run; if one of them changed a table meanwhile, the route is undone and runs again from its
  beginning, alone. This holds only for routes whose reachable code touches nothing but tables: no changed
  global, `print`, file, Go call or `fetch`, also not in the default value of a field or parameter. All other
  routes and every `every` block hash under the lock, as in 0.1. So the promise of the language is unchanged
  and `SPEC.md` says nothing about it. Measured by the review: about 8,000 writes per second while eight
  clients log in, against 4-5 with the hash under the lock. One constant (`hashWithoutLock`) turns it off.
- Known gaps after the merge: `html"..."` still inserts a value where a `>` inside a quoted attribute came
  before it, and does not filter the second of two values in an address; a login tells by its time whether
  the name exists; `every` runs once more after SIGTERM; bytes of an upload stored in a table column are
  damaged silently; `fetch` to an address taken from a request is SSRF by construction (named in `SPEC-ops.md`).

## Word budget for SPEC.md

| | words |
|---|---|
| now | 2,742 |
| several files (rewritten bullet) | 45 |
| tests | 115 |
| changing tables | 150 |
| fetch, every, the changed "runs alone" paragraph | 80 |
| cookies, uploads, streaming | 150 |
| reserve | 218 |
| limit | 3,500 |

The final text is counted with `wc -w` before the freeze.

## Order in the core files

`parser.go`, `check.go`, `gen.go` have one writer at a time: `core`. Two exceptions, both small and early:

1. `data` adds the parsing and checking of `was`, `drop` and `migrate` and the schema in generated code as
   its **first commit** (new functions, a few call sites). It is reviewed and merged before `core` finishes
   task 1; `core` then rebases.
2. `big-storage` adds the build tag switch in `main.go` in its own branch.

## What the review changed (wave 0)

`review-o` made 25 remarks (`notes/review-design-0.2.md`). Accepted: `migrate` no longer skipped silently
(runs once, by hash) and no longer needs every column spelled out (`row` is pre-filled); splitting a table
and deleting rows in a `migrate`; recursive schema comparison; the first line that stops a 0.1 program; the
full-disk rules; dependency order for globals; contextual words only; `call` checked in route bodies only;
no type check after syntax errors; reads wait for the `fsync` too; `build DIR` output; relative paths in
traces; smaller `check --json`. Changed in part: the tables/storage line (the narrow seam is recommended, but
`data` is not asked to restructure for it tonight). Declined: removing `every` (work on a schedule is in the
plan).
