#!/usr/bin/env python3
"""A suite of tests/native with the program for ARM64 as the reference of the one for x86-64, both by the own generator, on a Mac
or in the container: x86-as-zepto.sh in place of the compiler, and no builds through Go, which these suites make in the container.
usage: suite.py webdiff SERVICE.zepto... [--random N] [--seed S] | webcoro | webfetch | weboverflow | webtables --native-only | nativetest"""
import os, runpy, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); native = os.path.dirname(os.path.dirname(here)) + '/tests/native'
sys.path.insert(0, native)
def both(zepto, src, nat, ref):
    for flag, out in ((['--native'], nat), ([], ref)): subprocess.run([zepto, 'build', *flag, src, '-o', out], check=True)
import webdiff
webdiff.build_both = lambda zepto, ref, svc, t: both(zepto, svc, t + '/nat', t + '/ref')
name = sys.argv[1]
sys.argv = [f'{native}/{name}.py', here + '/x86-as-zepto.sh'] + sys.argv[2:]
if name == 'webdiff': sys.exit(webdiff.main())
if name == 'webfetch':
    import webfetch
    webfetch.build_pair = lambda zepto, src, nat, ref, workdir: both(zepto, src, nat, ref)
    sys.exit(webfetch.main())
wait = time.sleep
time.sleep = lambda s: wait(4 if s == 0.5 else s)  # the first start of a program for another processor takes longer: it is translated
runpy.run_path(sys.argv[0], run_name='__main__')
