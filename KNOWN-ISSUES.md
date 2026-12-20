# Known issues of Zepto 0.2

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

- `html"..."` escapes every value, but two cases of addresses are not covered: the second of two values at the start of an address (`href="{a}{b}"`) is not checked for `javascript:`, and neither is any address in a tag that has a quoted `>` before it (`<a title="a>b" href="{x}">`). Put the whole address into one value, and write `&gt;` for `>`.
- The example login answers faster for a name that does not exist, so names can be guessed by measuring time.
- Endless recursion ends the whole service, not only the request.
- `fetch` with an address from a request reaches whatever the server can reach (see [SPEC-ops.md](SPEC-ops.md)).

## Services

- Route parameters and the body are checked before the code of the route runs. So a wrong body is answered with 400 even if the route would have said 404 or 403. Where the order matters, take `req: Request` and read the body in the route.
- There are no streaming answers.
- A body without a `Content-Type` is read as a form, and the message "... is missing" does not say so.
- `every` may run once more after SIGTERM, and does nothing, without a message, in a program that never calls `serve`.
- A cookie with characters outside ASCII reads as `none`. In a form a `bool` is only `on`, `true` or `false`.

## Data

- Every row is in memory.
- `unique` covers one column, and `none` counts as a value.
- A rule on a column of a table (`size: int(0..9)`) is accepted and not checked; rules work in structs that are read from requests. A named rule is checked only when a request or JSON is read.
- A `migrate` that has run can stop the program from compiling after a later change of the table. It can then be deleted, but the message does not say so.
- A `migrate` sees one row at a time, and `zepto test` can't start from old data, so migrations can't be tested in the language.
- `zepto repair` does not notice a line that is valid JSON but no row of the table, and offers an empty copy if no line can be read.
- Copies `tables.jsonl.before-*` are kept forever.
- While the file is rewritten to get rid of old lines, requests wait: about 0.35 s for a file of 190 MB.

## Compiler

- `x.field = fail("...")` and `xs[0] = fail("...")` end with "internal compiler error", and so does a constant like `1e308 * float(7)`.
- `&` and `|` on `bool` do not evaluate the right side if the left one decides.
- `range` with a step does not end near the largest `int`.
- A global of type `T?` that was checked against `none` counts as present inside functions too.
- Some globals that are computed by functions of the program are read as 0 if they are used before their turn.
- `print(..., end=f(), sep=g())` calls `g` first.
- Rare formats differ from Python: `round(1250, -2)` gives a float, `#` with precision 0, `=` with the flag `0`, `%` for numbers near 1e308.
- A change of a copy of a part of a row is refused if nobody can see it. If the copy was also put somewhere else, for example into a list, the compiler says nothing.
