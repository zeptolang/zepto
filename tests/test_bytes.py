"""bytes() writes any byte to a file, and make_executable lets a written file run.

    python3 tests/test_bytes.py build/zepto
"""
import os, shutil, stat, subprocess, sys, tempfile
from pathlib import Path
zepto, d = sys.argv[1], Path(tempfile.mkdtemp())
try:
    prog = d / "w.zepto"
    prog.write_text('''fn main() {
    let dir = args()[0]
    write_file(dir + "/all", bytes(list(range(256))))
    print(read_file(dir + "/all").bytes() == list(range(256)))
    write_file(dir + "/run.sh", "#!/bin/sh\\necho ran \\"$1\\"\\n")
    print(file_exists(dir + "/run.sh"))
    make_executable(dir + "/run.sh")
}
''')
    r = subprocess.run([zepto, "run", prog, d], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout == "true\ntrue\n", (r.returncode, r.stdout, r.stderr)
    assert (d / "all").read_bytes() == bytes(range(256)), (d / "all").read_bytes()
    mode = stat.S_IMODE(os.stat(d / "run.sh").st_mode)
    assert mode == 0o755, oct(mode)
    r = subprocess.run([d / "run.sh", "ok"], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout == "ran ok\n", (r.returncode, r.stdout, r.stderr)
    print("256 bytes written and read back; the written script runs")
finally:
    shutil.rmtree(d)
