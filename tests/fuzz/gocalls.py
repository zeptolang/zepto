"""Calls of Go standard library functions (SPEC-go.md) with arguments made from their Go signatures.
They are only compiled, never run: the compiler must refuse a call it cannot translate with a message,
and never write Go that does not build."""
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor

PKGS = ["strings", "strconv", "math", "math/bits", "unicode", "unicode/utf8", "unicode/utf16", "bytes", "path",
        "path/filepath", "net/url", "html", "encoding/hex", "encoding/base64", "encoding/json", "crypto/sha256",
        "crypto/md5", "hash/crc32", "sort", "time", "os", "regexp", "fmt", "errors", "mime", "net/mail",
        "text/template", "math/cmplx", "slices", "maps", "cmp", "sync/atomic", "io", "bufio", "net", "net/http",
        "compress/gzip", "math/rand", "crypto/rand", "encoding/csv", "html/template", "log", "runtime", "os/exec",
        "container/heap", "container/list", "encoding/binary", "strings", "context", "iter", "unique", "math/big"]

VALUES = {
    "int": "3", "int8": "3", "int16": "3", "int32": "3", "int64": "3", "uint": "3", "uint8": "3", "uint16": "3",
    "uint32": "3", "uint64": "3", "uintptr": "3", "byte": "97", "rune": "97", "float64": "1.5", "float32": "1.5",
    "string": '"ab"', "[]byte": '"ab"', "bool": "true", "[]string": '["a", "b"]', "[]int": "[1, 2]",
    "[]float64": "[1.5, 2.5]", "[]rune": "[97, 98]", "time.Duration": "3", "complex128": "1.5", "any": '"x"',
    "error": "none", "[][]byte": '["a"]', "[]uint16": "[97]", "[]any": '["x"]', "fs.FileMode": "3",
}


def funcs(pkg):
    r = subprocess.run(["go", "doc", "-short", pkg], capture_output=True, text=True)
    return sorted({m.group(1) for m in re.finditer(r"(?m)^func ([A-Z]\w*)\(", r.stdout)})


def params(sig):
    """Go parameter types of `func Name(a, b int, c ...string) R`, or None."""
    m = re.match(r"func \w+(\[.*?\])?\((.*?)\)", sig)
    if not m:
        return None
    s = m.group(2).strip()
    if not s:
        return []
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    parts.append(cur.strip())
    types, pending = [], 0
    named = all(" " in p for p in parts if not p.startswith("func")) and any(" " in p for p in parts)
    for p in parts:
        if named and " " not in p:
            pending += 1
            continue
        t = p.split(" ", 1)[1] if named else p
        types += [t] * (pending + 1)
        pending = 0
    return types


def value(t):
    if t.startswith("..."):
        return value(t[3:])
    if t.startswith("*"):
        return "none"
    return VALUES.get(t)


def programs(z_check):
    """[(package, zepto source, [call text])]. z_check(src) -> stderr of `zepto check`."""
    out = []
    for pkg in dict.fromkeys(PKGS):
        alias = pkg.split("/")[-1]
        names = funcs(pkg)
        if not names:
            continue
        sigs = {}
        with ThreadPoolExecutor(3) as ex:  # one function at a time: the checker stops after a few errors
            errs = ex.map(lambda n: z_check(f'import go "{pkg}"\nfn main() {{\n    let r = {alias}.{n}()\n}}\n'), names)
            for i, err in enumerate(errs):
                m = re.search(r"help: in Go: `(func [^`]*)`", err)
                if m:
                    sigs[i] = m.group(1)
        calls = []
        for i, n in enumerate(names):
            if i in sigs:
                ps = params(sigs[i])
                if ps is None:
                    continue
                args = [value(t) for t in ps]
                if None in args:
                    continue
                call = f"{alias}.{n}({', '.join(args)})"
                calls.append(call if re.search(r"\)\s*\S", sigs[i].split("(", 1)[1]) else "#" + call)
            else:
                calls.append(f"{alias}.{n}()")
        body = "".join(f"    try {{\n        let r{i} = {c}\n    }} catch e {{\n        print(e)\n    }}\n" for i, c in enumerate(calls))
        out.append((pkg, f'import go "{pkg}"\nfn main() {{\n{body}}}\n', calls))
    return out
