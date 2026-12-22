# Zepto 0.2

Zepto is a small statically typed, natively compiled language with braces like Rust and the everyday library of Python. **Where a name below also exists in Python, it behaves as in Python**, unless this sheet says otherwise.

```
# Comments start with a hash. This program reads a playlist, one "title;seconds;rating" per line.
enum Rating {
    Stars(n: int)
    Unrated

    fn text(self) -> str {
        return match self {
            Stars(5) => "best"
            Stars(n) => "*" * n
            Unrated => "-"
        }
    }
}

struct Song { title: str, secs: int, rating: Rating = Unrated, tags: [str] = [] }

fn parse(line: str) -> Song {
    let parts = line.split(";")
    if len(parts) != 3 { fail(f"bad line: {line}") }
    let song = Song(parts[0].strip(), int(parts[1]))
    let n = parse_int(parts[2])  # int?: none if it is not a number
    if n != none { song.rating = Stars(n) }
    return song
}

fn main() {
    let songs: [Song] = []
    let skipped = 0
    for i, line in enumerate(read_lines()) {
        try {
            songs.append(parse(line))
        } catch e {
            print(f"line {i + 1}: {e}")
            skipped += 1
        }
    }
    songs.sort(key=s => (-s.secs, s.title))
    for s in songs {
        print(f"{s.title:<12}{s.secs // 60:>3}:{s.secs % 60:02d} {s.rating.text()}")
    }
    let total = sum([s.secs for s in songs])
    let longest = if len(songs) > 0 { songs[0].title } else { "nothing" }
    print(total, longest, skipped)
}
```

## Program
- A program is one file, or all `.zepto` files in a folder and its subfolders. Names are shared, order does not matter, there are no imports. `zepto run .`, `build`, `check`, `fmt` and `test` take the folder. Files hold `fn`, `struct`, `enum`, `type Name = T` and global `let` declarations. Execution starts at `fn main()`.
- A newline ends a statement, except inside `()` and `[]`, after a binary operator or comma, and before a line that starts with `.`, `and`, `or`.
- Blocks always have braces. Conditions need no parentheses and must be `bool`: write `len(xs) > 0`, `x != none`.
- Reserved words: `fn struct enum let if elif else while for in match return break continue try catch and or not true false none`. All other names are free.
- `zepto fmt` writes the one standard style.

## Types
`int` (64-bit, overflow is a runtime error, never wraps), `big` (integer of any size), `float`, `bool`, `str`, list `[T]`, map `{K: V}`, set `{T}`, tuple `(A, B)`, optional `T?`, function `fn(A, B) -> R`, structs and enums.
- `int` converts to `float` or `big` by itself where one is needed. Every other conversion is explicit: `int(x)`, `float(x)`, `big(x)`, `str(x)`. `int(big)` fails if the value does not fit, and `wrap64(x)` turns a `big` into an `int` modulo 2^64.
- Every integer operator, format and function (`trunc_div`, `gcd`, `pow`, ...) also works on `big`. A literal too large for `int` is a `big`.
- Lists, maps, sets and structs are references, as in Python: assigning or passing one does not copy it. Use `.copy()`. `str`, tuples and enum values are immutable.
- Map keys and set elements: `int`, `float`, `bool`, `str`, enums without payloads, and tuples of these.
- Maps and sets keep insertion order.
- `==` compares contents, except for structs, where it means "the same object". `<` works on numbers, strings (by byte), bools, lists and tuples.

## Variables and functions
- `let x = 1` declares a variable, `x = 2` changes it. `let xs: [int] = []` gives the type when unclear. `let a, b = pair`, `let x, y = line.split()` and `a, b = b, a` work.
- `fn add(a: int, b: int = 0) -> int { return a + b }`. Parameter types are required. Leave out `-> T` when nothing is returned.
- Function values: `x => x + 1`, `(a, b) => a + b`, `(a: int) => { ...; return a }`. They can read and change the variables around them. So can an `fn` declared inside another `fn`.
- There are no generics, classes or modules.

## Structs and enums
- Create structs like function calls: `Item("pen", qty=3)`. Fields without a default are required, but a `T?` field defaults to `none`. A default such as `[]` or `{}` is made anew for each struct.
- Methods are written inside the `struct` or `enum` body: `fn total(self, price: int) -> int { return self.qty * price }`, called as `it.total(5)`.
- Create enum values by variant name: `Circle(2.0)`, `Empty` (or `Shape.Empty`).

## Control flow
- `if a { } elif b { } else { }`, `while c { }`, `for x in xs { }`, `for a, b in pairs { }`, `break`, `continue`. `for` goes over lists, strings (characters), maps (keys), sets and `range(...)`.
- `if` and `match` are also expressions: `let m = if a > b { a } else { b }`. The value of a block is its last expression.
- `match x { pattern => result, ... }`, with arms separated by newlines or commas. The result is an expression, a statement or a `{ block }`. Patterns: literals, `Variant(p, q)`, tuples `(p, q)`, `none`, a name (matches anything else and binds it), `_`, alternatives `"a" | "b"`, and a guard: `n if n > 9 => ...`. A `match` on an enum must cover every variant or have `_`.

## Optionals
`T?` is either a `T` or `none`. `x!` takes the value (runtime error if `none`), and `x ?? d` uses `d` instead of `none`. After a check such as `if x != none { ... }` or `if x == none { return }`, `x` can be used as a plain `T`. This also works for fields such as `node.next`.

## Errors
`fail("message")` stops the program with that message, unless a surrounding `try { ... } catch e { ... }` handles it. `e` is the message, a `str`. Runtime errors (bad index, missing key, overflow, division by zero, `int("x")`) can be caught too.

## Operators
`+ - * / // % **`, `== != < <= > >=`, `and or not`, `in`, `not in`, `& | ^ ~ << >>`, `??`, and `+=` and the like, with Python's precedence.
- `/` always gives a `float`. `//` and `%` on integers round down, as in Python: `-7 // 2 == -4`. Toward zero: `trunc_div(a, b)` and `trunc_mod(a, b)`.
- `+` joins strings and lists. `"ab" * 3` and `[0] * n` repeat.

## Strings
- `"..."` or `'...'` with escapes `\n \t \\ \" \' \0 \xHH \u{1F600}`. Multi-line: `"""..."""`.
- `f"{x} {y:>8} {z:.2f} {n:05d} {m:+d} {h:x}"` uses Python's format rules. Write `{{` for a literal brace. Plain strings do not interpolate.
- A `str` is UTF-8 bytes. `len(s)`, `s[i]` and `s[a:b]` count **bytes**, and `s[i]` is a one-byte `str`. `for c in s` and `list(s)` go over whole characters. `ord(c)` gives the code point, `chr(n)` the character, `s.bytes()` a `[int]`, and `bytes(xs)` turns it back into a `str` (each 0..255).
- Methods: `split strip lstrip rstrip splitlines join replace find rfind count startswith endswith removeprefix removesuffix upper lower isdigit isalpha isalnum isspace isupper islower ljust rjust center zfill`. The `is...` methods look only at ASCII.

## Lists, maps, sets
- Index and slice as in Python: `xs[0]`, `xs[-1]`, `xs[a:b]`, `xs[::-1]`. A slice is a copy. A negative index must be written literally: a computed negative index is a runtime error.
- Lists: `append extend insert pop remove index count sort reverse copy clear`. `pop(0)` is fast, so a list is also a queue.
- Maps: `m[k]` fails if `k` is missing, `m.get(k)` gives `V?`, `m.get(k, d)` gives `V`. Also `keys values items pop setdefault update copy clear` and `k in m`. `keys()`, `values()` and `items()` return lists.
- Sets: `{1, 2}`, `set()`, `set(xs)`, `add remove discard`, `| & - ^`, `x in s`.
- Comprehensions: `[x * 2 for x in xs if x > 0]`, `{k: v for k, v in pairs}`, `{x for x in xs}`.

## Built-in functions
- Input: `read_all() -> str`, `read_lines() -> [str]` (without line ends), `read_line() -> str?` (`none` at the end of input).
- Output: `print(a, b, sep=" ", end="\n")`. Values print as in Python, except `true`, `false` and `none`. Output is buffered. `eprint` writes to stderr. `exit(code)`.
- `len range enumerate zip sorted reversed min max sum any all abs round divmod pow ord chr list set str int float big bool`. `sorted`, `sort`, `min` and `max` take `key=`, and the sorts take `reverse=true`.
- `parse_int(s) -> int?` and `parse_float(s) -> float?` give `none` for bad input, where `int(s)` fails. `int(s, 16)` reads another base.
- `sqrt floor ceil sin cos tan atan2 exp log isqrt gcd`, `fma(a, b, c)` (`a * b + c`, one rounding), and constants `pi` and `inf`. `floor` and `ceil` return `int`.
- Files: `read_file(path) -> str`, `write_file(path, text)`, `append_file(path, text)`, `file_exists(path)`, `is_dir(path)`, `list_dir(path) -> [str]`, `make_dir(path)`, `remove_file(path)`, `make_executable(path)`. `args() -> [str]` are the command-line arguments, `env(name) -> str?` an environment variable (`none` if missing or empty).
- Priority queue on a list, smallest first: `heappush(h, x)`, `heappop(h)`. Use tuples to set the order.

## JSON
- `let cfg: Config = parse_json(text)` reads JSON into the expected type: structs by field name (a missing field takes its default, unknown keys are ignored), lists, maps with `str` or `int` keys, tuples, optionals, enums. Wrong data fails, and the message names the place.
- `to_json(value)` writes any such value, `to_json(value, indent=2)` on several lines.
- For data of unknown shape there is `enum Json { JNull, JBool(value: bool), JInt(value: int), JFloat(value: float), JStr(value: str), JList(items: [Json]), JMap(items: {str: Json}) }`.

## Web services
A service is tables and routes, split by topic into short files, here for polls.

`main.zepto`:
```
table User { username: str unique, password: str }
table Session { hash: str unique, user_id: User.id cascade }

table Poll {
    owner_id: User.id cascade
    question: str
    options: [str]
    open: bool = true
    created_at: int
}

table Vote {
    poll_id: Poll.id cascade
    user_id: User.id cascade
    option: int
    unique(poll_id, user_id)
}

route GET "/health" () -> str {
    return "ok"
}

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
```

`accounts.zepto`:
```
struct Login { username: str(3..20, "[a-z0-9]+"), password: str(8..100) }

fn auth(req: Request) -> User {
    let s = Session.find(hash=sha256(req.bearer()))
    if s == none { fail(401, "log in first") }
    return User.get(s.user_id)!
}

route POST "/register" (body: Login) -> 201 {str: int} {
    if User.find(username=body.username) != none { fail(409, "this name is taken") }
    return {"id": User.add(username=body.username, password=hash_password(body.password)).id}
}

route POST "/login" (body: Login) -> {str: str} {
    let u = User.find(username=body.username)
    let hash = if u != none { u.password } else { none }
    if not check_password(body.password, hash) or u == none { fail(401, "wrong name or password") }
    let token = random_token()
    Session.add(hash=sha256(token), user_id=u.id)
    return {"token": token}
}
```

`polls.zepto`:
```
struct NewPoll { question: str(1..200), options: [str(1..80)](2..10) }
struct PollOut { id: int, question: str, options: [str], open: bool, votes: [int] }

fn find_poll(id: int) -> Poll {
    return Poll.get(id) ?? fail(404, "no such poll")
}

fn own_poll(me: User, id: int) -> Poll {
    let p = find_poll(id)
    if p.owner_id != me.id { fail(403, "this is not your poll") }
    return p
}

fn show(p: Poll) -> PollOut {
    let votes = [0] * len(p.options)
    for v in Vote.all(poll_id=p.id) {
        votes[v.option] += 1
    }
    return PollOut(p.id, p.question, p.options, p.open, votes)
}

route POST "/polls" (me: User = auth, body: NewPoll) -> 201 PollOut {
    return show(Poll.add(owner_id=me.id, question=body.question, options=body.options, created_at=now_ms()))
}

route GET "/polls" (q: str = "", sort: str("new" | "question") = "new", limit: int(1..100) = 20) -> [PollOut] {
    let found = [p for p in Poll if q.lower() in p.question.lower()]
    found.sort(key=p => if sort == "new" { ("", -p.id) } else { (p.question, p.id) })
    return [show(p) for p in found[:limit]]
}

route PATCH "/polls/{id}" (me: User = auth, poll: Poll = own_poll, open: bool = body) {
    poll.open = open
}

route DELETE "/polls/{id}" (me: User = auth, poll: Poll = own_poll) {
    poll.delete()
}

route POST "/polls/{id}/votes" (me: User = auth, poll: Poll = find_poll, option: int = body) {
    if not 0 <= option < len(poll.options) { fail(400, "no such option") }
    if not poll.open { fail(409, "this poll is closed") }
    Vote.add(poll_id=poll.id, user_id=me.id, option=option)
}

route GET "/polls/{id}/page" (poll: Poll = find_poll) -> Html {
    let rows = [html"<li>{o}: {n}</li>" for o, n in zip(poll.options, show(poll).votes)]
    return html"<!doctype html><title>{poll.question}</title><h1>{poll.question}</h1><ul>{rows}</ul>"
}
```

**Field rules.** In a struct that is read from a request, `str(1..200)` limits the length in characters, `str(3..20, "[a-z0-9]+")` also demands that the whole text matches a regular expression, `str("a" | "b")` lists the allowed values, `str(date)` and `str(datetime)` accept only real dates (`2026-05-01`) and times (`2026-05-01T12:30`, optionally `:SS` and `Z`), `int(0..100)` and `float(0.0..1.0)` limit the value, and `[T](1..50)` the number of elements. One side may be missing: `str(..500)`, `int(1..)`. Rules can also be given for route parameters. An optional filter with fixed values is `status: str("open" | "closed")?`. A rule may have a name: `type Role = str("admin" | "member")` is checked wherever a `Role` is read from a request or from JSON.

**Routes.** `route METHOD "/path/{name}" (parameters) -> STATUS Type { ... }`. The status is 200 if left out; a route without a result answers 204. The result becomes JSON (`Html` a page, `str` plain text). Parameters are filled from left to right, and each is read and checked only when those to its left are done:
- a name that occurs in the path: that part of the path (404 if it should be an `int` but is not);
- `body: SomeStruct`: the JSON body or an HTML form (give a checkbox the default `false`); `name: T = body` takes a single field of the body. Unknown fields are ignored;
- `name: T = some_function`: the result of calling it. A parameter of the function is the `Request`, or the route parameter to the left or part of the path with its name (`own_poll` gets `me` and `id`);
- `req: Request`: the request itself: `req.header("X-Key") -> str?`, `req.bearer() -> str` (the token from `Authorization: Bearer`, or `""`), `req.text() -> str` (the raw body), `req.url`, `req.cookie(name) -> str?`;
- `photo: Upload`: a file sent in a `multipart/form-data` form, with `photo.filename`, `photo.type` and `photo.data` (the bytes, in a `str`; save them with `write_file`, a table keeps only text);
- everything else: a query parameter, optional if it has a default.

Whole numbers in requests are limited to 2^53. A missing, mistyped or forbidden value is answered with 400, a body over 1 MB with 413 (`serve(..., max_body=...)`), an unknown path with 404. `fail(status, message)` answers with that status. All errors have the body `{"error": message}`. `serve` listens on 127.0.0.1, with `host="0.0.0.0"` on all addresses.

**A route runs alone and completely.** Requests behave as if they ran one after the other, and when a route fails, all its changes to tables are undone. No locks or transactions are needed. The exception is `fetch(url, method="GET", body="", headers={}, timeout=10.0, public=false) -> Response`: while it waits, other requests run. Call it before the first change to a table (after one it is an error), and read rows again after it. A network error or timeout is a `fail`, an answer with any status is not. For a URL that comes from a user say `public=true`: it refuses this computer and private networks. `every 3600 { ... }` runs a block every hour while `serve` runs, like a route.

A `T?` field that is missing or `null` is `none`.

**Events.** A route with the result `Events` sends server-sent events: `send(value, event="name")` sends a `str` or JSON at once, and `sleep(1.0)` waits. Both store what the route has changed and let other requests run, so read rows again after them. The route ends when the client has gone.

**Partial updates.** `body: partial Changes` makes every field optional: `body.has("title")` tells whether a field was sent (then `body.title` is a plain value), and `body.apply(note)` copies the sent fields to a row or struct.

**Tables.** A `table` is a struct whose rows are stored in the data directory. An answer is sent only after its changes are on the disk. Each row has an `id: int` that is never used again. Column types are the same as for JSON.
- `T.add(field=value, ...) -> T` stores a new row, `row.delete()` removes it, and changing a field (`row.title = "x"`) is saved.
- `T.get(id) -> T?`, `T.find(a=x, b=y) -> T?` (the first row with these values) and `T.all(a=x) -> [T]` are fast.
- A table can be used like a list in order of `id`: `for r in T`, `[r for r in T if ...]`, `len(T)`.
- A `unique` column holds no value twice, and the line `unique(poll_id, user_id)` in a table forbids equal pairs. Rules hold for columns too: `stock: int(0..)`. A change that breaks one of these fails with 409.
- `poll_id: Poll.id` is an `int` that must be the `id` of a row of `Poll` (`Poll.id?` may be `none`). A row cannot be deleted while others refer to it (409). Those with `cascade` after the type are deleted with it: above, the votes with their poll.
- A list, map, set or struct in a row is changed through the row: `row.tags.append(x)`, `row.parts[0].qty += 1`. Everything else that is read out of a row is a copy: `let t = row.tags`, `for p in row.parts`, an argument of a function.

**Changing tables.** The data file records the tables it was written with, and at start the program compares them with its own. A new column needs a default, `T?`, or a `migrate` that assigns it. A renamed column says `title: str was name` (`unique` and `cascade` stand before `was`, a default after it); a renamed table, `table Task was Todo { ... }`. Data that may be deleted needs `drop Task.notes` or `drop Todo` at top level. `int` may become `float` or `big`, `T` may become `T?`, enums may get variants. Any other change is a `migrate`, which runs once for its name on a data folder, in source order:

```
struct OldTask { minutes: float }
migrate "minutes to seconds" (row: Task, old: OldTask) { row.seconds = round(old.minutes * 60) }

migrate "number the tasks" {
    for i, t in enumerate(Task) { t.number = i + 1 }
}
```

With `row` it runs for every stored row: `row` already holds what carries over, and `old`, which may be left out, reads columns that are stored now (they need no `drop`). Without parameters it runs once with all tables, for changes that depend on other rows or move rows between tables. One that has run does nothing: delete it when it no longer compiles. If something is missing, the program does not start and prints the line to write. In a program that calls `serve`, using a table before that is a runtime error.

**Answers.** `html"..."` is an f-string that escapes every inserted value; inserted `Html` and lists of `Html` stay as they are. Links that could run code become `#`. Values belong in text and in quoted attributes. `redirect(url, status=302)` and `Response(body, status=200, type="text/csv", headers={...})` can be returned from a route with the result type `Response`. `Response(body)` also takes `Html`. `r.set_cookie(name, value, max_age=none)` adds a cookie to a `Response` (`HttpOnly`, `SameSite=Lax`, `Secure`, for the whole site; `max_age=0` deletes it).

**Helpers.** `hash_password(p)`, `check_password(p, hash)` (`none` for an unknown user: `false`, after the same time), `random_token(length=32)` (letters and digits), `sha256(s) -> str` (hexadecimal; store tokens this way), `now_ms()`, `now()` (Unix seconds), `iso_time(seconds) -> str` (`2026-05-01T12:00:00Z`), `csv_rows(text) -> [[str]]`, `csv_text(rows) -> str` (formulas in cells are made harmless), `quote_url(s)`, `base64_encode(s, url=false)`, `base64_decode(s, url=false) -> str` (bad text fails; `url=true`: `-_`, unpadded, as in JWT).

**Dates and times** are plain text in the forms above, in UTC, so `<` and `sort` work. `today() -> str`, `add_days("2026-02-27", 2) == "2026-03-01"` (a time of day stays), `days_between(a, b) -> int`, `weekday(d) -> int` (0 is Monday), `unix_time(d) -> int` (seconds); the parts are `int(d[:4])`, `int(d[5:7])`, `int(d[8:10])`.

## Tests
`test "name" { ... }` stands at the top level of any file. `zepto test .` runs all tests, `zepto test . vote` those with `vote` in the name. Each starts with empty tables and fresh globals.
- `assert x` or `assert x, "message"`, in any code; a failed comparison shows both sides.
- `call(method, path, body=none, token="", headers={})` runs a route and returns a `Response` (`status`, `body`, `type`, `headers`); `body` is sent as JSON, but a `str` as it is, as `text/plain` unless `headers` names another `Content-Type`.
- In tests, `fetch` reaches no network: `fake_fetch(prefix, Response(...))` answers every URL starting with `prefix`.

```
test "a second vote is refused" {
    call("POST", "/register", body=Login("ann", "secret123"))
    let login: {str: str} = parse_json(call("POST", "/login", body=Login("ann", "secret123")).body)
    let ann = login["token"]
    let p: PollOut = parse_json(call("POST", "/polls", token=ann, body=NewPoll("Tea?", ["yes", "no"])).body)
    assert call("POST", f"/polls/{p.id}/votes", token=ann, body={"option": 1}).status == 204
    assert call("POST", f"/polls/{p.id}/votes", token=ann, body={"option": 0}).status == 409, "voted twice"
}
```
