"""Functions of more than 1 MB of machine code: `python3 tests/security/big_function.py zepto`.

A conditional branch of ARM64 reaches 1 MB. Where the generator jumps to the shared error exits at the end of a function
(stack overflow, an int that overflows), the distance must be checked like that of every other branch: the compiler may
refuse such a function, but it must not write a jump to somewhere else.
"""
import os, subprocess, sys, tempfile


def values(n, body):
    return "".join(f"    let a{i} = d * {i + 3}\n" for i in range(n)) + body + "".join(f"    r = r ^ a{i}\n" for i in range(n)) + "    return r\n}\n"


N = 16000
CASES = {
    # text of the program, what the program must say if the compiler takes it
    "stack overflow": ("fn wide(d: int) -> int {\n" + values(N, "    let r = 0\n    if d < 1000000 { r = wide(d + 1) }\n") + "fn main() { print(wide(0)) }\n", "stack overflow"),
    "int overflow": ("fn wide(d: int) -> int {\n" + values(N, "    let r = 0\n") + "fn main() { print(wide(9223372036854775807)) }\n", "overflow"),
}


def main():
    zepto, bad = os.path.abspath(sys.argv[1]), 0
    for name, (text, want) in CASES.items():
        with tempfile.TemporaryDirectory() as d:
            open(f"{d}/big.zepto", "w").write(text)
            b = subprocess.run([zepto, "build", *os.environ.get("ZEPTO_FLAGS", "").split(), f"{d}/big.zepto", "-o", f"{d}/big"], capture_output=True, text=True)
            if b.returncode:
                ok, said = "too large" in b.stdout + b.stderr, "the compiler: " + (b.stdout + b.stderr).strip()[:100]
            else:
                try:
                    r = subprocess.run([f"{d}/big"], capture_output=True, text=True, timeout=20, env={**os.environ, "ZEPTO_STACK_MB": "16"})
                    ok, said = r.returncode > 0 and want in r.stderr, f"exit {r.returncode}: {r.stderr.strip()[:100]!r}"
                except subprocess.TimeoutExpired:
                    ok, said = False, "it never ends"
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name:16} {said}")
    print(f"big_function: {bad} failed" if bad else "BIG FUNCTION OK")
    sys.exit(bad > 0)


main()
