# Running Zepto services

An addition to [SPEC.md](SPEC.md): details that most programs do not need.

## Building

`zepto build PATH -o PROGRAM` makes one file that needs nothing on the server, no libc either; only `fetch` over https needs root certificates (see below). Copy it there and start it; SIGTERM stops it after the requests that run have been answered (it waits one second for those that wait for something else).

**`--release`** lets LLVM optimize the program. Results and errors are the same; plain code is up to twice as fast, and the file is smaller. It takes seconds and needs clang, and for Linux also `ld.lld`: Apple's clang on a Mac for the Mac itself, LLVM's for the rest. `ZEPTO_CLANG` and `ZEPTO_LLD` name other ones than those in `PATH`. The compiled runtime is kept in `~/.cache/zepto` (or `ZEPTO_CACHE`), which can be deleted at any time; without a home folder it is compiled for every build.

**`--target linux/arm64`, `linux/amd64` or `darwin/arm64`** builds for another system. Together with `--release`, `darwin/arm64` needs a Mac.

## Checking

**Exit codes**, for scripts and CI. 0: nothing is wrong. 1: the program has an error, or the command found what it looks for: a test fails (`test`, also `--hostile`), a request goes wrong (`explore`: a finding marked ERROR; one marked CHECK, which may be meant so, leaves 0), a file is not in the standard style (`fmt --check`). 1 also means that there was nothing to do: no test, or no route for `explore`. 2: the command line, a file or the system.

**`zepto mcp FOLDER`** refuses paths that lead out of the folder, also through links. But `run` and `test` start the program, and a program can read and write all that you can: an agent that you do not trust needs a container.

## Data

**The data folder** (`serve(data="DIR")`) holds `tables.jsonl`: a header line with the tables, then one line per request that changed something. One program at a time works on a folder; a second one does not start.

**Durability.** An answer is sent only after its changes are on the disk (`fsync`; on macOS `F_FULLFSYNC`). Requests that finish at the same time share one `fsync`. If the disk refuses a write, the request is undone and answers 500. If an `fsync` fails, the lines that it was for are cut off from the file, the service goes back to what the disk holds, and the requests that waited answer 500: their changes do not come back, not even after a power loss. If the disk does not take the cut either, nobody can say whether they will. Then these requests get no answer at all, their connection is closed, and a client has to look before it tries again. Until the disk works again, requests that change something answer 503; requests that only read keep working. A service whose file cannot be made durable at the start does not start: `cannot store the data: sync PATH: input/output error`.

**The file is written anew** when it is mostly history, also while the service runs: a complete new file takes the place of the old one in one step.

**Changed tables.** When a start changes stored rows, the file as it was is kept as `tables.jsonl.before-<unix time>`; delete these files when you no longer need them. An older build of the program does not start on data of a newer one unless it says what to do with the new columns. A program of Zepto 0.1 stops at a file of 0.2; a file of 0.1 is converted at the first start of 0.2. Programs built with 0.2.6 and 0.2.7 open each other's files.

**`zepto backup DIR DEST`** copies the data of a service to a new or empty folder, also while the service runs. The copy is a state the service was in: whole requests only. It refuses, with exit code 2 and without touching anything, when `DEST` already holds a `tables.jsonl`: to put a copy back, stop the service and move the file by hand.

**`zepto repair DIR`** is for a file with a line that cannot be read (the service refuses to start and names the line). It writes `tables.jsonl.repaired` without such lines, says which rows each one was about, and prints the two `mv` commands that put the copy in place. It never changes the file itself. Exit code 0 when the copy is written or nothing needs repair, 1 when it cannot be done.

**Text only.** A column of type `str` keeps text: a change that would store bytes that are not UTF-8 is refused with 500 and a message that says so. Keep the bytes of an upload in a file.

## Services

**Who can reach it.** `serve` listens on `127.0.0.1`: only programs on the same machine reach the service, such as a proxy that speaks `https` to the world. In a container, or to be reached from other machines, give it all addresses: `serve(port=8000, data="data", host="0.0.0.0")`. `host` takes `localhost`, an IPv4 address, `::` or `::1`, and no other names. A service speaks plain `http`; `max_body` is the largest body in bytes (default 1 MB).

**`fetch`.** For `https` it takes the root certificates of the system, which small container images often lack: install `ca-certificates`, or name a file of certificates in `SSL_CERT_FILE` or a folder in `SSL_CERT_DIR`. A `body` without a `Content-Type` in `headers` is sent as `application/json`. Redirects are not followed: a 3xx is an answer like any other (following it could send the body to another host); read `headers["Location"]` if you mean to go on. `timeout` covers the whole request, the body included. An answer over 10 MB, an address that is not `http://` or `https://`, a network error and a timeout fail with a message that starts with `fetch URL:`. The `headers` of the answer have canonical names (`Content-Type`, `Set-Cookie`, `Location`), as those of `call`, several values joined with `, `. The addresses at which clouds give out the keys of a machine (`169.254.169.254` and its like) are always refused. `public=true` refuses loopback, private, link-local and unique-local addresses too; what counts is the address that is really connected to, not the name in the URL. A method of a part of a row (`row.box.check()`) may wait in `fetch` or `sleep` only if it surely changes nothing and hands no function that mentions `self` to other code; otherwise it counts as a change to the row, and waiting there is a 500.

**`every`.** The seconds are computed once, when `serve` starts, so they may name a global. The first run comes one period after the start, the next one a period after the previous run started; a run that takes longer is followed right away by the next, never by two at once, and missed runs are not made up. A failing run is undone, written to the log with its place, and the next run comes as planned. A run that is going on when the service is stopped finishes first; one that waits for `fetch` has one second for it.

**One thread.** A service handles one request at a time, on one processor; only waiting for `fetch`, for the disk and for slow clients, and hashing passwords, happens beside other requests. So a route that computes for a second holds up every other request for a second, and a second program cannot share the data folder.

**Memory.** A program may use 75% of the memory of its container, or of the machine; `ZEPTO_MEMORY=512M` sets another limit, `ZEPTO_MEMORY=off` none. One request may hold a quarter of it. A request that finds no room gets 500 and its changes are undone; the service goes on. Tables stop growing at seven eighths. Unfinished requests together may take an eighth of the limit; the one that goes past it is answered with 503. So are, while the memory is nearly full, unfinished ones over 16 KB, and smaller ones past a 64th of the limit. If the data does not fit at the start, the service ends with a message that names a sufficient setting.

**Passwords.** `hash_password` uses PBKDF2-SHA256 with 600,000 rounds (OWASP's advice of 2023): one hash or check costs about 25 ms on a fast ARM64 processor. So a service does at most about 40 a second; limit the attempts per address in front of it. Other requests go on meanwhile: the route is undone and runs again from its start when the hash is ready, and nobody sees the first run. A route that has already printed, called `send` or `fetch`, written a file, read the input or changed a global hashes in place, and then the others wait: hash first. When the processor is busy all the time, hashing gets up to a fifth of it. When 256 requests wait for a hash, the next one gets 503. `check_password(p, none)` takes as long as with a hash, so a login written as in SPEC.md does not tell whether a name is taken. Hashes made by older versions still check.

**Cookies.** `set_cookie` always writes `Path=/; HttpOnly; SameSite=Lax; Secure`. Chrome and Firefox keep such cookies on `http://localhost` too; Safari may not, so develop with them, or behind `https`. `SameSite=Lax` means that a form posted from another site arrives without the cookie, so a POST, PUT, PATCH or DELETE route that logs in by cookie cannot be triggered from elsewhere; a GET route still can, so a GET route must never change data. A name must be letters, digits and `-` `_` and the like; a value may not hold spaces, quotes, commas, semicolons, backslashes or other characters than ASCII (`random_token` is always safe, other text goes through `quote_url`). Several cookies of one `Response` are kept in `headers["Set-Cookie"]`, one per line, and sent as one header each. In a test, `call(..., headers={"Cookie": "session=" + token})` sends them back.

**Parameters that functions compute.** In `poll: Poll = own_poll` the parameters of `own_poll` are filled like arguments: an `int` fits a `float`, a `T` a `T?`, and one with a default may stay unfilled. A part of the path must be `int` or `str` there too, is checked by the rule in its type, and need not be a parameter of the route. Parameters are read from left to right and only when it is their turn. So what is wrong with the body, its size (413) included, is answered after the functions to its left have agreed; a function that uses `req.text()` needs the whole body, so a larger one is answered with 413 before it runs. A query string that cannot be decoded is a 400 at the first query parameter, or after all parameters if there is none. What such a function changes belongs to the route: it is undone if a later parameter is refused.

**Values in requests.** A part of the path that is `..` between slashes, starts with `/`, or holds a backslash or a character with the code 0, all after decoding, is answered with 404: `read_file("notes/" + name)` with `{name}` stays in its folder. A name from a query or a body has no such protection: check it yourself. A `big` may have 10,000 digits in a request, more is a 400.

**Forms.** `body: SomeStruct` reads `application/x-www-form-urlencoded` and `multipart/form-data` as well as JSON. Each field is text that becomes the type of the struct's field; a field sent several times fills a list; an empty field of a `T?` is `none`. An unticked checkbox is not sent, so give a `bool` field the default `false`. In a test, a form is sent with `call(..., body="title=Tea&hours=2", headers={"Content-Type": "application/x-www-form-urlencoded"})`.

**Uploads.** An `Upload` is kept in memory; the whole form counts against `serve(max_body=...)` (1 MB unless set). `filename` is the name without folders, `""` if none was sent; `type` is `application/octet-stream` when the browser did not say. Keep `data` in a file (see "Text only").
