# Known issues of Zepto 0.2.7

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

- The example login answers faster for a name that does not exist, so names can be guessed by measuring time.
- A login hash holds up all other requests for about 25 ms on ARM64 and for some tenths of a second on x86-64, so a flood of logins makes a service slow for everybody.
- **One client can stall a service, without a login.** One request with 50,000 different parameters, form fields or headers keeps it busy for some seconds, one with 200,000, which fits into a form of 1 MB, for a minute; so do bodies sent in very many small chunks. The number of header lines and the length of chunk extensions have no limit, and neither have answers that a client asks for and does not read. 0.2.6 refused most of this. Until it is fixed, put a proxy in front that limits headers, addresses, forms and connections, and reads bodies completely before it passes them on.
- `fetch` with an address from a request reaches whatever the server can reach (see [SPEC-ops.md](SPEC-ops.md)).

## Services

- Route parameters and the body are checked before the code of the route runs. So a wrong body is answered with 400 even if the route would have said 404 or 403. Where the order matters, take `req: Request` and read the body in the route.
- `fetch` reads an answer completely, so a service cannot pass on the events of another one as they come.
- One request runs at a time: a report that goes over a million rows holds up all others until it is done.
- A body without a `Content-Type` is read as JSON.
- `every` does nothing, without a message, in a program that never calls `serve`.
- A cookie with characters outside ASCII reads as `none`. In a form a `bool` is only `on`, `true` or `false`.

## Data

- Every row is in memory.
- `none` counts as a value for `unique`.
- A rule, also a named one, is checked when a request or JSON is read and for the rows of tables, not for variables or structs that the program makes itself.
- A `migrate` that has run can stop the program from compiling after a later change of the table. It can then be deleted, but the message does not say so.
- An edit of a `migrate` that has run is refused if it assigns a column that is renamed or converted in the same start and no new `migrate` assigns it: the edit may only follow the new name, but it may also be a conversion that would never run.
- `zepto test` can't start from old data, so migrations can't be tested in the language.
- Bytes in a stored text that are not UTF-8, which only a damaged disk or another program can write, are noticed neither at the start nor by `zepto repair`. A `tables.jsonl` of 0 bytes is taken as a new one.
- `zepto repair` does not notice a line that is valid JSON but no row of the table, and offers an empty copy if no line can be read.
- Copies `tables.jsonl.before-*` are kept forever.
- `zepto backup` does not notice a service that runs on `DEST` if its `tables.jsonl` was moved away while it ran.
- While the file is rewritten to get rid of old lines, requests wait: about 0.35 s for a file of 190 MB.

## Compiler

- **An `int` on the left of `*` with a `str` or a list (`3 * "ab"`) compiles, but gives a wrong result or ends the program**, a service with all its requests. Write `"ab" * 3`. `+` on two `Html` values is refused: write `html"{a}{b}"`.
- A change of a copy of a part of a row is refused if nobody can see it. If the copy was also put somewhere else, for example into a list, the compiler says nothing.
- There is no generator for x86-64 yet: every build there needs clang and lld and takes seconds.
- `import go` of 0.2.6 is gone, and the message only says "not supported yet".
