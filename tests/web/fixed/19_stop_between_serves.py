"""A program that calls serve() several times: a stop signal that comes between two calls stops the next one (on macOS it was lost),
and the signal that has ended one service does not end the next."""
import os, signal, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import free_port
import urllib.request

zepto = os.path.abspath(sys.argv[1])
PROGRAM = '''
route GET "/health" () -> str { return "ok" }
fn main() {
    let port, dir = int(args()[0]), args()[1]
    for i in range(3) {
        serve(port=port, data=f"{dir}/data{i}")
        write_file(f"{dir}/ended{i}", "")
        while not file_exists(f"{dir}/go{i}") { sleep(0.01) }
    }
}
'''


def main():
    c = Checks("19_stop_between_serves")
    with tempfile.TemporaryDirectory(prefix="t19-") as work:
        Path(work, "p.zepto").write_text(PROGRAM)
        p = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=work, capture_output=True, text=True)
        assert p.returncode == 0, p.stderr
        for name, sig in (("SIGTERM", signal.SIGTERM), ("SIGINT", signal.SIGINT)):
            d = Path(tempfile.mkdtemp(dir=work)); port = free_port()
            s = subprocess.Popen([work + "/p", str(port), str(d)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))  # a shell starts a job in the background with SIGINT ignored

            def until(what, limit=10):
                end = time.time() + limit
                while time.time() < end:
                    try:
                        if what(): return True
                    except OSError: pass
                    time.sleep(.02)
                return False
            up = lambda: urllib.request.urlopen(f"http://127.0.0.1:{port}/health", timeout=5).status == 200
            ended = lambda i: lambda: (d / f"ended{i}").exists()
            try:
                c(until(up), f"{name}: the first service answers")
                s.send_signal(sig)
                c(until(ended(0)), f"{name}: a signal ends the first service")
                (d / "go0").touch()
                c(until(up), f"{name}: the second one starts")
                time.sleep(.5)
                c(until(up, 2) and not ended(1)(), f"{name}: the signal of the first one does not end it")
                s.send_signal(sig)
                c(until(ended(1)), f"{name}: a signal of its own does")
                s.send_signal(sig); time.sleep(.1); (d / "go1").touch()
                c(until(ended(2)), f"{name}: a signal between two services ends the next one at once")
                (d / "go2").touch()
                try: c(s.wait(10) == 0, f"{name}: the program ends", s.returncode)
                except subprocess.TimeoutExpired: c(False, f"{name}: the program ends")
            finally:
                if s.poll() is None: s.kill()
                s.wait(); s.stdout.close()
    c.done()


main()
