# Known issues of Zepto 0.2.9

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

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
- After a `serve()` that has failed or ended, rows that `main` itself changes are not stored if the program then ends, without a message.
- `every` does nothing, without a message, in a program that never calls `serve`.
- A cookie with characters outside ASCII reads as `none`. In a form a `bool` is only `on`, `true` or `false`.

## Data

- Every row is in memory. If the tables have reached the limit for memory and rows at random places are deleted, a part of the room comes back only with a restart.
- When the tables have reached the limit for memory, a search, or a change in a `unique` column, that finds no room for its index goes through all rows: about 2.5 ms for 400,000 rows. 500 such changes in one request took 1.3 s, and nobody else is answered meanwhile. The program says so once on stderr. Start it with more memory (`ZEPTO_MEMORY`).
- A start that changes the tables needs more memory than any other start.
- Near the least limit for memory with which such a start succeeds, one with a little more memory can be refused. With 400,000 rows and a new column, on x86-64, it started with 69,504 KB, but not with 70,528 KB. A refused start does not change the data. With 3 MB more than the least limit it started each time in our tests.
- **Do not name a type of your own `int`, `float`, `big`, `bool` or `str` if tables store it.** The file notes it like the built-in type of that name. So if you change its fields later, the program starts without asking for a `migrate`, and the next change of a row drops what the new version does not have.
- `none` counts as a value for `unique`.
- A rule, also a named one, is checked when a request or JSON is read and for the rows of tables, not for variables or structs that the program makes itself.
- **A `migrate` without parameters does not run on a new, empty data folder, and counts as run there.** So one that makes the first rows makes none, now or later. On a folder with data it runs. Make the first rows in a route that looks whether the table is empty.
- **In a `migrate` without parameters, a loop over `sorted(T)`, `enumerate(T)`, `zip(...)` or a list of rows counts as if every row got a value.** Rows that its body leaves out get `0` or `""`, without a message. Write `for t in T`, where this is checked.
- Older versions did not check a rule inside a set, a tuple or a part of an enum. If the data holds a row that breaks one, from then or because a `migrate` wrote it, the service starts, and until there is no such row at a start, changes of rows are not checked for these rules. New rows and everything that comes from outside are checked, also a new row with the values of such an old one.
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
- Near the limit, after a route that made more than 1 MB, one large block can stay in use until the program ends. Then large requests are refused, though nothing needs that memory. We saw it in 12 of 63 runs of a test at the limit.

## Speed

- One of the 56 programs that we compare needs 6 % more instructions than with 0.2.8, though 14 % less memory. It keeps the words of lines in tuples and maps; we have not looked for the cause yet. The others need at most about 2 % more, and the mean is 3 % lower.
- A function that calls itself and has a map or a set of its own gets less deep than with 0.2.8 before the stack is full: on a Mac about 6 million calls, in place of 22 with a map and about 30 with a set. With a list of structs it is 5 in place of 7.

## Language

Here a program does something else than SPEC.md says, or than Python where SPEC.md says nothing, and there is no message. All of it is in 0.2.7 and 0.2.8 too.

- **A line that begins with `-` is a statement of its own, and its value is lost**: `let total = price`, below it `+ tax`, below it `- discount` gives `price + tax`. A line that begins with `+` is joined to the one above, although SPEC.md says that the statement has ended, and one that begins with `//` is a comment, also between brackets. Put the operator at the end of the line above; `+` and `-` can also stand in front between brackets.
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
- **A function that a method gives back and that changes `self` later changes a copy, without a message, if the method was called on a part of a row.** With `fn adder(self) -> fn() { return () => { self.n += 1 } }`, `let f = row.p.adder()` and then `f()`, `row.p.n` stays as it is. Change the row where you have it: `row.p.n += 1`.
- **In the default value of a field, a function that changes a part of a row which it is given changes a copy, without a message**: `struct Use { a: int = reset(Row.get(1)!.p) }`. Everywhere else the compiler refuses that. Give the function the row, or call it before.
- In a method of a struct, `sorted(self.xs)`, `self.xs.copy()`, `self.m.keys()` and `self.m.items()` count as changing `self` if the method is called on a part of a row. `sleep` or `fetch` after them in the same method is refused ("cannot run in the middle of a change to a row"). Wait first, or take the list in the route: `let xs = row.p.xs`.
- Only in tests: `call()` in the middle of a method that changes its part of a row ends the change there, without a message. What the method changes after it is lost: with `fn put(self) { self.t.append(2); call("GET", "/x"); self.t.append(3) }`, `row.p.put()` adds only the 2. Let the test call the route before or after the method.
- A default value with a block in which a function value uses a variable of that block is refused: "native: this use of `n` in a function value is not supported yet". Put the block into a function of its own and call that in the default.
- In a folder with more than 5,000 entries `zepto` does not see every file, and does not say so: `check` can answer that there are no `.zepto` files, or that a function is missing. Keep the program in a folder of its own.
- x86-64 is younger than ARM64. The tests of the language and of services run on a real processor only once a version is published; those of 0.2.9 passed there. The long tests ran on emulated processors only.
