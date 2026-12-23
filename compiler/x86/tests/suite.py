#!/usr/bin/env python3
"""A suite of tests/native with the program for ARM64 as the reference of the one for x86-64, both by the own generator, on a Mac or
in the container: the place of Zepto 0.2.6 (tests/native/reference.py) takes the compiler under test itself.
usage: suite.py path/to/zepto webdiff SERVICE.zepto... [--random N] [--seed S] | webcoro | webfetch | weboverflow | webtables | nativetest
With REL=.../native/release_test/ll.sh RT=DIR (on a Mac) webdiff and webfetch take the release build for x86-64. It cannot be made
in the container, so first, on the Mac, `REL=... RT=... suite.py ZEPTO webfetch-linux DIR`, then there `REL=DIR suite.py ZEPTO webfetch`."""
import os, runpy, shutil, socket, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); native = os.path.dirname(os.path.dirname(os.path.dirname(here))) + '/tests/native'
sys.path.insert(0, native)
import reference
if len(sys.argv) < 3: sys.exit(__doc__)
mac = sys.platform == 'darwin'; rel = os.environ.get('REL'); name = sys.argv[2]
package = os.path.dirname(os.path.dirname(os.path.realpath(sys.argv[1]))); lib = package + '/lib/zepto'
def release(src, out, system):
    subprocess.run(['sh', rel, sys.argv[1], src, out], check=True, env={**os.environ, 'TARGET': system + '/amd64'})
if name == 'webfetch-linux':
    import webfetch
    os.makedirs(sys.argv[3], exist_ok=True)
    for n, text in (('cli', webfetch.CLI_PROG), ('svc', webfetch.SVC_PROG), ('nof', webfetch.NONFETCH_PROG)):
        open(f'{sys.argv[3]}/{n}.zepto', 'w').write(text); release(f'{sys.argv[3]}/{n}.zepto', f'{sys.argv[3]}/{n}-nat', 'linux')
    sys.exit()

box = reference.temp()
def package_for(arch):
    """The same package as if it were made for this processor: all its commands build and run programs for it."""
    d = f'{box}/{arch}'; os.makedirs(d + '/lib/zepto'); os.makedirs(d + '/bin')
    for f in os.listdir(lib): os.symlink(f'{lib}/{f}', f'{d}/lib/zepto/{f}')
    os.remove(d + '/lib/zepto/TARGET'); open(d + '/lib/zepto/TARGET', 'w').write(('darwin/' if mac else 'linux/') + arch + '\n')
    shutil.copy(package + '/bin/zepto', d + '/bin/zepto')
    return d + '/bin/zepto'
new, old = package_for('amd64'), package_for('arm64')
if rel:  # what is built for x86-64 is the release build: made here on a Mac, elsewhere taken from the folder REL
    make = f'TARGET=darwin/amd64 exec sh "{rel}" "{package}/bin/zepto" "$2" "$4"' if mac else f'cp "{rel}/$(basename "$4")" "$4"'
    os.rename(new, new + '-own'); open(new, 'w').write(f'#!/bin/sh\n[ "$1" = build ] || exec "{new}-own" "$@"\n{make}\n'); os.chmod(new, 0o755)

def run(args, cwd=None, env={}, timeout=300):
    return subprocess.run([old] + args, cwd=cwd, env={**os.environ, **env}, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)
reference.run, reference.build = run, lambda src, out, env={}, timeout=300: run(['build', src, '-o', out], None, env, timeout)
connect = socket.create_connection
def patient(*a, **k):  # the first start of a program for another processor takes seconds: it is translated
    for _ in range(300):
        try: return connect(*a, **k)
        except ConnectionRefusedError: time.sleep(0.1)
    return connect(*a, **k)
sys.argv = [f'{native}/{name}.py', new] + sys.argv[3:]
try:
    if name == 'webdiff':
        import webdiff  # both sides are the same compiler, so a service that both refuse is a failure here
        webdiff.build_both = lambda zepto, svc, t: reference.both(zepto, svc, t + '/nat', t + '/ref')
        sys.exit(webdiff.main())
    if name == 'webfetch':
        import webfetch
        if rel: webfetch.check_binary_layout = lambda *a: 0  # it is about the files that the own linker writes
        sys.exit(webfetch.main())
    if name == 'weboverflow': socket.create_connection = patient
    runpy.run_path(sys.argv[0], run_name='__main__')
finally: shutil.rmtree(box, ignore_errors=True)
