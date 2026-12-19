# Go packages in Zepto

An addition to [SPEC.md](SPEC.md) for what Zepto itself doesn't offer. Programs that use it depend on Go.

Every package of the Go standard library can be used: `import go "net/http"` at the top of the file, then `http.Get(url)`. Another name: `import go "text/template" as tpl`.
- Values convert by themselves: Go integers are `int`, `[]byte` and `string` are `str`, slices are lists, maps are maps. Functions of the program can be passed to Go.
- A Go `error` result is not returned: the call fails with its message, which `try` can catch. Other results of one call form a tuple.
- A pointer that Go may return as nil is an optional, as is a pointer field: `r.URL!.Path`. Results of calls that also return an `error`, and of `New...` and `Must...`, are not optional.
- Types are written `http.Request`, without a star. Structs are created with named fields: `http.Client(Timeout=5 * time.Second)`.
- Functions that Go calls from several threads, such as request handlers, never run at the same time, so shared variables are safe.
- Generic Go functions and packages outside the standard library are not supported.

```
import go "net/http"

let visits = 0

fn hello(w: http.ResponseWriter, r: http.Request) {
    visits += 1
    w.Header().Set("Content-Type", "application/json")
    w.Write(to_json({"path": r.URL!.Path, "visits": str(visits)}))
}

fn main() {
    http.HandleFunc("/", hello)
    http.ListenAndServe(":8080", none)
}
```
