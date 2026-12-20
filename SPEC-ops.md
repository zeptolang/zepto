# Running Zepto services

An addition to [SPEC.md](SPEC.md): details that most programs do not need.

## Services

**`fetch`.** A `body` without a `Content-Type` in `headers` is sent as `application/json`. Redirects are followed, at most 10. `timeout` covers the whole request, the body included. An answer over 10 MB, an address that is not `http://` or `https://`, a network error and a timeout fail with a message that starts with `fetch URL:`. The `headers` of the answer have lower-case names, several values joined with `, `.

**`every`.** The seconds are computed once, when `serve` starts, so they may name a global. The first run comes one period after the start, the next one a period after the previous run started; a run that takes longer is followed right away by the next, never by two at once, and missed runs are not made up. A failing run is undone, written to the log with its place, and the next run comes as planned. A run that is going on when the service is stopped finishes first.

**Passwords.** `hash_password` uses PBKDF2-SHA256 with 600,000 rounds (OWASP's advice of 2023): one hash or check costs about 35 to 60 ms of one processor. Other requests go on meanwhile, and at most all processors but one hash at once, so a service on 4 processors checks about 50 to 85 logins a second and stays responsive while doing so. A route that hashed while another changed tables runs once more from its start, alone; what it did before the hash besides changing tables (`print`, files, globals) then happens twice. Hashes made by Zepto 0.1 (120,000 rounds) still check.
