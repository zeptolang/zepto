# Known issues of Zepto 0.2.7

Tests for most of them are in `tests/fuzz/found` and `tests/web/found`. Differences from Python that are meant to stay are in [SPEC-python.md](SPEC-python.md).

## Security

- A flood of logins holds up the logins of everybody else, though not other requests: a service checks at most about 40 passwords a second on a fast ARM64 processor, and only a few on an x86-64 processor without SHA instructions. If the machine is busy with other programs too, the other requests wait as well.
- **Memory has no limit.** Requests that have begun are kept whole until they are complete, without a login: 400 of 1 MB each hold about 500 MB. A number from a request in `"x" * n` can fill the machine. Limit the number of connections in a proxy, and the memory of the service in the system.
- `read_file("files/" + name)` with a name from a query or a body can read outside the folder: only names that are a part of the path are checked. Allow only the characters that you need.
- `fetch` with an address from a request reaches whatever the server can reach, unless you write `public=true` (see [SPEC-ops.md](SPEC-ops.md)).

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
- If a disk fails, a change that was answered can still be lost, or a refused one come back, when the service is killed between the failed `fsync` and the repair of the file, or when the next start fails to sync too: Linux reports such an error only once.
- `zepto backup` does not notice a service that runs on `DEST` if its `tables.jsonl` was moved away while it ran.
- While the file is rewritten to get rid of old lines, requests wait: about 0.35 s for a file of 190 MB.

## Compiler

- A change of a copy of a part of a row is refused if nobody can see it. If the copy was also put somewhere else, for example into a list, the compiler says nothing.
- The generator for x86-64 was tested on emulated processors only.
