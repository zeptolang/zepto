# Running Zepto services

An addition to [SPEC.md](SPEC.md): details that most programs do not need.

## Services

**`fetch`.** A `body` without a `Content-Type` in `headers` is sent as `application/json`. Redirects are followed, at most 10. `timeout` covers the whole request, the body included. An answer over 10 MB, an address that is not `http://` or `https://`, a network error and a timeout fail with a message that starts with `fetch URL:`. The `headers` of the answer have lower-case names, several values joined with `, `.

**`every`.** The seconds are computed once, when `serve` starts, so they may name a global. The first run comes one period after the start, the next one a period after the previous run started; a run that takes longer is followed right away by the next, never by two at once, and missed runs are not made up. A failing run is undone, written to the log with its place, and the next run comes as planned. A run that is going on when the service is stopped finishes first.

**Passwords.** `hash_password` uses PBKDF2-SHA256 with 600,000 rounds (OWASP's advice of 2023): one hash or check costs about 35 to 60 ms of one processor. Other requests go on meanwhile, and at most all processors but one hash at once, so a service on 4 processors checks about 50 to 85 logins a second and stays responsive while doing so. Other requests run during the hash only in a route that touches nothing but tables (no globals that change, no output, files, Go or `fetch`); such a route runs once more from its start if another one changed tables meanwhile, which no one can see. Every other route, and every `every` block, hashes while it holds the lock, as before. Hashes made by Zepto 0.1 (120,000 rounds) still check. Known: a login whose name does not exist answers faster than one with a wrong password, so the time tells whether a name is taken.

**Cookies.** `set_cookie` always writes `Path=/; HttpOnly; SameSite=Lax; Secure`; an answer to plain `http://` on `localhost`, `127.0.0.1` or `[::1]` leaves out `Secure`, so that logging in works while the program is developed. A name must be letters, digits and `-` `_` and the like; a value may not hold spaces, quotes, commas, semicolons, backslashes or other characters than ASCII (`random_token` is always safe, other text goes through `quote_url`). Several cookies of one `Response` are kept in `headers["Set-Cookie"]`, one per line, and sent as one header each. In a test, `call(..., headers={"Cookie": "session=" + token})` sends them back.

**Forms.** `body: SomeStruct` reads `application/x-www-form-urlencoded` and `multipart/form-data` as well as JSON. Each field is text that becomes the type of the struct's field; a field sent several times fills a list; an empty field of a `T?` is `none`. An unticked checkbox is not sent, so give a `bool` field the default `false`. In a test, a form is sent with `call(..., body="title=Tea&hours=2", headers={"Content-Type": "application/x-www-form-urlencoded"})`.

**Uploads.** An `Upload` is kept in memory; the whole form counts against `serve(max_body=...)` (1 MB unless set). `filename` is the name without folders, `""` if none was sent; `type` is `application/octet-stream` when the browser did not say. Keep `data` in a file: a table column keeps text, and bytes that are not UTF-8 would be changed.
