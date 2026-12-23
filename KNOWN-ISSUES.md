# Known issues of Zepto 0.2.8

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

- **Rules of fields are not checked inside a set, in the parts of an enum, and when `parse_json` returns directly a type that has a rule itself.** With `type Role = str("admin" | "member")` a body `{"roles": ["boss"]}` is accepted for a field `roles: {Role}`; for a field `[Role]` it gets 400. The same holds for `enum Who { user(role: Role) }`, and for `return parse_json(s)` in a function that gives `Role`, `Role?` or `[Role]`. 0.2.7 does the same. Until this is repaired, take a list in place of the set, put a struct with the field into the part of the enum, and read JSON into a struct: there the rules are checked. Or check the values yourself.
- A flood of logins holds up the logins of everybody else, though not other requests: a service checks at most about 40 passwords a second on a fast ARM64 processor, and only a few on an x86-64 processor without SHA instructions. If the machine is busy with other programs too, the other requests wait as well.
- **Somebody who opens many large requests and never finishes them keeps other large ones out**, without a login: together they may take an eighth of the limit for memory, and the next one gets 503. Everything else goes on. Limit the number of connections in a proxy.
- **Answers that nobody reads can fill the memory.** Then a part of the other requests gets 500 or 503, `/health` too, until those clients have gone. In our tests with 200 such clients 78 to 100 % of the requests to `/health` were answered, and of others at worst a third. A few small requests that arrive in two pieces can be closed without an answer. The service itself goes on. What the system has taken over from an answer does not count for the limit: 400 clients that read answers of 1 MB slowly held 332 MB there. In a small container that can end the service. Limit the number of connections in a proxy.
- `read_file("files/" + name)` with a name from a query or a body can read outside the folder: only names that are a part of the path are checked. Allow only the characters that you need.
- `fetch` with an address from a request reaches whatever the server can reach, unless you write `public=true` (see [SPEC-ops.md](SPEC-ops.md)).

## Services

- Route parameters and the body are checked before the code of the route runs. So a wrong body is answered with 400 even if the route would have said 404 or 403. Where the order matters, take `req: Request` and read the body in the route.
- `fetch` reads an answer completely, so a service cannot pass on the events of another one as they come.
- One request runs at a time: a report that goes over a million rows holds up all others until it is done.
- A body without a `Content-Type` is read as JSON.
- **`add_days`, `weekday`, `days_between` and `unix_time` with a text from a request that is no real date, such as `2026-02-30`, answer 500 "internal error" in place of 400 and a message.** So does `add_days` if the result lies before the year 1 or after 9999. The log says what was wrong, and nothing that the route changed is stored. Let the type check the text: `d: str(date)` or `str(datetime)` answers 400 before the route runs. 0.2.7 does the same.
- On macOS a program that calls `serve()` a second time misses a stop signal (`SIGTERM`, `SIGINT`) that came between the two calls. Send it again. Linux is not affected.
- After a `serve()` that has failed or ended, rows that `main` itself changes are not stored if the program then ends, without a message.
- `every` does nothing, without a message, in a program that never calls `serve`.
- A cookie with characters outside ASCII reads as `none`. In a form a `bool` is only `on`, `true` or `false`.

## Data

- Every row is in memory. If the tables have reached the limit for memory and rows at random places are deleted, a part of the room comes back only with a restart.
- When the tables have reached the limit for memory, deletes can be refused too, and some changes and searches (500, `out of memory: the tables hold ...`). Nothing is lost. Start the program with more memory (`ZEPTO_MEMORY`) and delete then.
- A start that changes the tables needs more memory than any other start.
- **Do not name a type of your own `int`, `float`, `big`, `bool` or `str` if tables store it.** The file notes it like the built-in type of that name. So if you change its fields later, the program starts without asking for a `migrate`, and the next change of a row drops what the new version does not have.
- **`unique` does nothing for a column of type `big`, a list, a set, a map or a struct**: equal values are stored twice, without a message. For `int`, `float`, `bool`, `str`, enums and tuples of these it works, and the line `unique(a, b)` refuses such a column. Add a column `key: str unique` and store the value there as text, a set or a map in sorted order.
- `none` counts as a value for `unique`.
- A rule, also a named one, is checked when a request or JSON is read and for the rows of tables, not for variables or structs that the program makes itself.
- **A `migrate` without parameters does not run on a new, empty data folder, and counts as run there.** So one that makes the first rows makes none, now or later. On a folder with data it runs. Make the first rows in a route that looks whether the table is empty.
- **A `migrate` that assigns a new column only in some branches passes as if it always did.** The other rows get `0` or `""`, without a message. Assign the column first, before any `if`.
- A `migrate` that has run can stop the program from compiling after a later change of the table. It can then be deleted, but the message does not say so.
- An edit of a `migrate` that has run is refused if it assigns a column that is renamed or converted in the same start and no new `migrate` assigns it: the edit may only follow the new name, but it may also be a conversion that would never run.
- `zepto test` can't start from old data, so migrations can't be tested in the language.
- Bytes in a stored text that are not UTF-8, which only a damaged disk or another program can write, are noticed neither at the start nor by `zepto repair`. A `tables.jsonl` of 0 bytes is taken as a new one.
- `zepto repair` does not notice a line that is valid JSON but no row of the table, and offers an empty copy if no line can be read.
- Copies `tables.jsonl.before-*` are kept forever.
- If a disk fails, a change that was answered can still be lost, or a refused one come back, when the service is killed between the failed `fsync` and the repair of the file, or when the next start fails to sync too: Linux reports such an error only once.
- `zepto backup` does not notice a service that runs on `DEST` if its `tables.jsonl` was moved away while it ran.
- While the file is rewritten to get rid of old lines, requests wait: about 0.35 s for a file of 190 MB.

## Memory

- **A program that catches "out of memory" with `try` and goes on can end with a wrong result and exit status 0**, in either kind of build. An example is one that reads line after line, each in a `try`, and counts those that fail: a line for which there was no memory counts as a bad one. `try` catches this error like every other. If you rely on the result, do not go on after it: let the program stop, or look at the message in `catch e`.
- **Right at the limit for memory an ordinary build and one with `--release` can differ.** They do not hold exactly the same number of bytes, so memory can run out one step earlier in one of them. Then the message can name a neighbouring line, one build can end with "out of memory" where the other still finishes, and a program that catches the error can count differently. With enough memory both give the same.
- With full memory a connection can be closed without an answer although the change was stored, and the log says nothing. We saw it with two requests sent in one go of which the second asked for 3 MB.
- Near the limit, after a route that made more than 1 MB, one large block can stay in use until the program ends. Then large requests are refused, though nothing needs that memory. We saw it in 12 of 63 runs of a test at the limit.

## Language

Here a program does something else than SPEC.md says, or than Python where SPEC.md says nothing, and there is no message. All of it is in 0.2.7 too.

- **A loop straight over a list of a row, `for x in row.xs`, does not walk a copy, as SPEC.md says.** If the loop itself changes `row.xs`, it sees a part of that, in our runs the first change: after one `append` it goes round once more, after one `pop` once less. The row itself is right. With a map or a set such a loop stops with "the map or set changed size during the loop". Take the copy first: `let l = row.xs`, then `for x in l`.
- **`xs *= 2` on a list and `-=`, `&=`, `^=` on a set make a new value.** Another name for the same list or set keeps the old one, in Python it changes too. `+=` on a list and `|=` on a set are right. Use `xs.extend(xs.copy())`, `s.discard(x)`.
- **`for k, v in m.items()` walks the map itself, not a list.** The loop sees a value that it changes further on in the map, and stops with a message if it adds a key. Take the list first: `let l = m.items()`, then `for k, v in l`.
- `xs += f()`, `xs[i] += f()` and `s.items += f()` on lists read the list after `f` has run, Python before it. That only shows if `f` puts another list in the same place, or fails. Compute the right side first, into a variable.
- **A line that begins with `-` is a statement of its own, and its value is lost**: `let total = price`, below it `+ tax`, below it `- discount` gives `price + tax`. A line that begins with `+` is joined to the one above, although SPEC.md says that the statement has ended, and one that begins with `//` is a comment, also between brackets. Put the operator at the end of the line above; `+` and `-` can also stand in front between brackets.
- **A change of a table row is lost if a method makes it inside the default value of a struct field or of a part of an enum**: with `struct A { x: int = Row.all()[0].box.up() }`, where `up` changes `box`, `A()` gets the new number and the row keeps the old one. Call the method in a function, and the function in the default value. In the default value of a parameter it is right.
- The rules of a type are not checked if the only `parse_json` of a program stand in default values of parameters, as in `fn f(s: S = parse_json(...))`, and the program has no table and no route. Call `parse_json` in a function, and the function in the default value.
- `days_between` never gives more than 106,751 days (292 years) in either direction.
- `float(b)` gives `inf` for a `big` that is too large, in place of an error.
- `center`, `ljust` and `rjust` take a fill of several letters or of none, and the text gets another width. Python refuses it.
- The rule `str(0..60, "")`, with an empty pattern, accepts every text.
- `nan` and `-0.0`: `max(1.0, nan)` is `nan`, `max([nan, 1.0])` is `1.0`, `min(0.0, -0.0)` is `-0.0`, and `(1.0, nan) < (1.0, 2.0)` is `true`. Python gives `1.0`, `nan`, `0.0` and `False`.
- `enumerate(xs, start=n)` goes on with the smallest number after the largest `int`, in place of an error.

## Compiler

- **A global that `parse_json` fills in the first value can get a wrong number, without a message**, if a field that is missing in the text takes a default from a global further down in the file: with `struct Config { size: int = limit }`, then `let config: Config = parse_json("{}")`, then `let limit = int(env("LIMIT") ?? "5")`, `config.size` is 0. A plain number such as `let limit = 5` is right. With a text or a list, also a constant one, the program crashes. Write the global that the default uses above the one that is read from JSON. Calls and structs made in the program itself find the right order.
- A struct or variant that has the name of a built-in function, such as `gcd`, and holds a function is refused in the first value of a global variable if that function reads the variable: "global `menu` needs its own value for its first value". Give the type another name.
- Global variables whose first values need each other, as in `let a = [b[0]]` and `let b = [a[0]]`, pass `zepto check` and end the build with "native: ... is not supported yet", without a line. Fill one of them in a function.
- A global variable with the name of a variant (of the program, or of the built-in `Json` where a `Json` is expected) is not meant in a default value and above its declaration: with `enum Light { red, green }` and `let red = Light.green`, `red` is the variant there, without a message, and the variable everywhere else. The same goes for the name of a type in `let a, b = ...`. Give the variable another name.
- A change of a copy of a part of a row is refused if nobody can see it. If the copy was also put somewhere else, for example into a list, the compiler says nothing.
- A default value with a block in which a function value uses a variable of that block is refused: "native: this use of `n` in a function value is not supported yet". Put the block into a function of its own and call that in the default.
- x86-64 is younger than ARM64: with 0.2.7 the tests of the language and of services passed on a real processor. This version has run on emulated ones only.
