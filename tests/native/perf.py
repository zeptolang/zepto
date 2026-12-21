"""Speed of the programs of the compiler against those of the frozen reference, which builds through Go, and C (-O2), on
the kernels of tests/perf/p.zepto. usage (dev container, from the working copy):
    ZEPTO_REF=path/to/zepto-026 python3 tests/native/perf.py path/to/zepto
Prints CPU seconds (best of 5) and the build time and size of the native program."""
import os, resource, subprocess, sys, time
import reference
zepto = os.path.abspath(sys.argv[1]); here = os.path.dirname(os.path.abspath(__file__))
t = reference.temp(); src = os.path.join(here, "..", "perf", "p.zepto")
best = 9e9
for _ in range(5):
    s = time.time(); subprocess.run([zepto, "build", src, "-o", t + "/n"], check=True); best = min(best, time.time() - s)
print("native build of tests/perf/p.zepto: %.1f ms, %d bytes" % (best * 1000, os.path.getsize(t + "/n")))
reference.build(src, t + "/g").check_returncode()
subprocess.run(["cc", "-O2", "-o", t + "/c", os.path.join(here, "..", "perf", "p.c")], check=True)
def cpu(cmd):
    b = 9e9; out = ""
    for _ in range(5):
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN); out = subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
        r1 = resource.getrusage(resource.RUSAGE_CHILDREN); b = min(b, r1.ru_utime + r1.ru_stime - r0.ru_utime - r0.ru_stime)
    return b, out
print("%-8s %8s %8s %8s   native/C  native/Go   answers" % ("", "native", "Go", "C -O2"))
for k in ("sieve", "lcs", "matmul", "map"):
    n, on = cpu([t + "/n", k]); g, og = cpu([t + "/g", k]); c, oc = cpu([t + "/c", k])
    print("%-8s %8.3f %8.3f %8.3f   %6.2fx   %6.2fx     %s" % (k, n, g, c, n / c, n / g, "same" if on == og else "DIFFERENT: %s %s" % (on, og)))
subprocess.run(["rm", "-rf", t])
