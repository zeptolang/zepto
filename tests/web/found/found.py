"""Shared part of the tests in tests/web/found: each one shows a broken promise of SPEC.md.

    python3 tests/web/found/NN_name.py path/to/zepto

Exit status 0: the promise holds (fixed). 1: the problem is still there. 2: the test could not run.
A program that the compiler now refuses with an ordinary error message counts as fixed: the
promise is not broken silently any more.
"""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import BuildError, Checks, build, log_text, races, raw, start, status_of  # noqa: F401


def zepto():
    if len(sys.argv) < 2 or not os.path.exists(sys.argv[1]):
        print(f"usage: {sys.argv[0]} path/to/zepto"); sys.exit(2)
    return sys.argv[1]


def compile_or_fixed(source, race=False):
    """Builds the program; if the compiler refuses it with a normal error, the finding is fixed."""
    try:
        return build(zepto(), source, race=race)
    except BuildError as e:
        if "internal compiler error" in str(e):
            print("REPRODUCES: internal compiler error:", str(e)[:300]); sys.exit(1)
        print("FIXED: the compiler refuses the program:", str(e).strip().splitlines()[0][:300]); sys.exit(0)


def verdict(checks: Checks):
    if checks.failed:
        print(f"REPRODUCES: {len(checks.failed)} of {checks.n} checks fail"); sys.exit(1)
    print(f"FIXED: {checks.n} checks pass"); sys.exit(0)


def service(body):
    """A program from routes and tables, with /health and main() added."""
    return body + '\nroute GET "/health" () -> str { return "ok" }\n\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'
