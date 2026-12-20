"""The example service in SPEC.md is examples/polls, file by file, and the test shown in SPEC.md passes with it.

    python3 tests/spec_example.py path/to/zepto
"""
import re, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent.parent
spec = (root / "SPEC.md").read_text()
files = dict(re.findall(r"^`(\w+\.zepto)`:\n```\n(.*?)^```$", spec, re.S | re.M))
there = {f.name: f.read_text() for f in (root / "examples/polls").glob("*.zepto") if f.name != "tests.zepto"}
bad = [f"{n} differs between SPEC.md and examples/polls" for n in sorted({*files, *there}) if files.get(n) != there.get(n)]
shown = re.findall(r'^```\n(test ".*?)^```$', spec, re.S | re.M)
if len(files) < 2 or len(shown) != 1:
    bad.append(f"SPEC.md should show the files of the service and one test, but has {len(files)} and {len(shown)}")
with tempfile.TemporaryDirectory() as d:
    for n, text in {**files, "tests.zepto": "\n".join(shown)}.items():
        (Path(d) / n).write_text(text)
    for cmd in (["test", d], ["fmt", "--check", d]):
        r = subprocess.run([str(Path(sys.argv[1]).resolve()), *cmd], capture_output=True, text=True)
        if r.returncode:
            bad.append(f"zepto {cmd[0]}: " + r.stdout + r.stderr)
print("\n".join(bad) or f"{len(files)} files and one test agree")
sys.exit(1 if bad else 0)
