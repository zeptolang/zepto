# Known issues of Zepto 0.2.2

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

- The example login answers faster for a name that does not exist, so names can be guessed by measuring time.
- Endless recursion ends the whole service, not only the request: Go cannot recover from a full stack. A check in every recursive function was measured and left out: the cheapest one makes a small function such as `fib` 8 to 20% slower.
- `fetch` with an address from a request reaches whatever the server can reach (see [SPEC-ops.md](SPEC-ops.md)).

## Services

- Route parameters and the body are checked before the code of the route runs. So a wrong body is answered with 400 even if the route would have said 404 or 403. Where the order matters, take `req: Request` and read the body in the route.
- `fetch` reads an answer completely, so a service cannot pass on the events of another one as they come.
- A route that changes something waits for the reports that run, for example one that goes over a million rows. Short reads go on meanwhile. Routes that change something run one after the other.
- A body without a `Content-Type` is read as a form, and the message "... is missing" does not say so.
- `every` may run once more after SIGTERM, and does nothing, without a message, in a program that never calls `serve`.
- A cookie with characters outside ASCII reads as `none`. In a form a `bool` is only `on`, `true` or `false`.

## Data

- Every row is in memory.
- `none` counts as a value for `unique`.
- A rule, also a named one, is checked when a request or JSON is read and for the rows of tables, not for variables or structs that the program makes itself.
- A `migrate` that has run can stop the program from compiling after a later change of the table. It can then be deleted, but the message does not say so.
- An edit of a `migrate` that has run is refused if it assigns a column that is renamed or converted in the same start and no new `migrate` assigns it: the edit may only follow the new name, but it may also be a conversion that would never run.
- `zepto test` can't start from old data, so migrations can't be tested in the language.
- `zepto repair` does not notice a line that is valid JSON but no row of the table, and offers an empty copy if no line can be read.
- Copies `tables.jsonl.before-*` are kept forever.
- While the file is rewritten to get rid of old lines, requests wait: about 0.35 s for a file of 190 MB.

## Compiler

- A change of a copy of a part of a row is refused if nobody can see it. If the copy was also put somewhere else, for example into a list, the compiler says nothing.
- When both sides of an operation fail, the error is sometimes that of the right side: in `xs[9] + str(int("x"))` the conversion fails first. Values and effects always come in order, from left to right.
