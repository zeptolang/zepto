#!/usr/bin/env python3
"""A suite of tests/native with the program for ARM64 as the reference of the one for x86-64, both by the own generator, on a Mac
or in the container: x86-as-zepto.sh in place of the compiler, and no builds through Go, which these suites make in the container.
usage: suite.py webdiff SERVICE.zepto... [--random N] [--seed S] | webcoro | webfetch | weboverflow | webtables --native-only | nativetest
With REL=.../native/release_test/ll.sh RT=DIR (on a Mac) webdiff and webfetch take the release build for x86-64. It cannot be
made in the container, so first, on the Mac, `REL=... RT=... suite.py webfetch-linux DIR`, then there REL=DIR suite.py webfetch."""
import os, runpy, shutil, socket, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); native = os.path.dirname(os.path.dirname(here)) + '/tests/native'
sys.path.insert(0, native)
root = os.path.dirname(os.path.dirname(here)); mac = sys.platform == 'darwin'; rel = os.environ.get('REL')
def release(src, out, system):
    subprocess.run(['sh', rel, root + '/build/zc', src, out], check=True, env={**os.environ, 'TARGET': system + '/amd64'})
def both(zepto, src, nat, ref):
    if rel and mac: release(src, nat, 'darwin')
    elif rel: shutil.copy(rel + '/' + os.path.basename(nat), nat)
    else: subprocess.run([zepto, 'build', '--native', src, '-o', nat], check=True)
    subprocess.run([zepto, 'build', src, '-o', ref], check=True)
import webdiff
webdiff.build_both = lambda zepto, ref, svc, t: both(zepto, svc, t + '/nat', t + '/ref')
name = sys.argv[1]
if name == 'webfetch-linux':
    import webfetch
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, text in (('cli', webfetch.CLI_PROG), ('svc', webfetch.SVC_PROG), ('nof', webfetch.NONFETCH_PROG)):
        open(f'{sys.argv[2]}/{n}.zepto', 'w').write(text); release(f'{sys.argv[2]}/{n}.zepto', f'{sys.argv[2]}/{n}-nat', 'linux')
    sys.exit()
link = root + '/build/x86-as-zepto.sh'  # the suites make their folders beside the compiler
if not os.path.islink(link): os.symlink('../selfx86/tests/x86-as-zepto.sh', link)
sys.argv = [f'{native}/{name}.py', link] + sys.argv[2:]
if name == 'webdiff': sys.exit(webdiff.main())
if name == 'webfetch':
    import webfetch
    webfetch.build_pair = lambda zepto, src, nat, ref, workdir: both(zepto, src, nat, ref)
    if rel: webfetch.check_binary_layout = lambda *a: 0  # it is about the files that the own linker writes
    sys.exit(webfetch.main())
connect = socket.create_connection
def patient(*a, **k):  # the first start of a program for another processor takes seconds: it is translated
    for _ in range(300):
        try: return connect(*a, **k)
        except ConnectionRefusedError: time.sleep(0.1)
    return connect(*a, **k)
if name == 'weboverflow': socket.create_connection = patient
runpy.run_path(sys.argv[0], run_name='__main__')
