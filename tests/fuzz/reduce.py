#!/usr/bin/env python3
"""Make a failing program small: delete lines, then tokens, as long as the failure stays the same.

    python3 tests/fuzz/reduce.py build/zepto PROGRAM.zepto "TEXT" [--cmd check|emit|build|run] > small.zepto

The failure is "the output of `zepto CMD PROGRAM` (stdout and stderr) contains TEXT", for example
"check.go:1010" for a crash or "does not build" for Go that does not build.
"""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mutate import tokens  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("zepto")
    ap.add_argument("program")
    ap.add_argument("text")
    ap.add_argument("--cmd", default="check")
    a = ap.parse_args()
    tmp = Path(tempfile.mkdtemp(prefix="zreduce-"))
    f = tmp / "m.zepto"
    runs = [0]

    def fails(src):
        f.write_text(src)
        runs[0] += 1
        try:
            r = subprocess.run([a.zepto, a.cmd, str(f)], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            return a.text == "TIMEOUT"
        return a.text in r.stdout + r.stderr

    src = Path(a.program).read_text()
    if not fails(src):
        sys.exit("the program does not fail that way")

    def ddmin(parts, join):
        n = 2
        while len(parts) >= 2:
            chunk = max(1, len(parts) // n)
            done = False
            for i in range(0, len(parts), chunk):
                rest = parts[:i] + parts[i + chunk:]
                if rest and fails(join(rest)):
                    parts, n, done = rest, max(n - 1, 2), True
                    break
            if not done:
                if chunk == 1:
                    break
                n = min(n * 2, len(parts))
        return parts

    lines = ddmin(src.split("\n"), "\n".join)
    src = "\n".join(lines)
    toks = [t for _, t in tokens(src)]
    toks = ddmin(toks, "".join)
    src = "".join(toks)
    print(src)
    print(f"{runs[0]} runs", file=sys.stderr)
    f.unlink()
    tmp.rmdir()


if __name__ == "__main__":
    main()
