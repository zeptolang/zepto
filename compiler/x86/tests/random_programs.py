#!/usr/bin/env python3
"""Writes N random programs of tests/native/rand.py, seed SEED, into DIR, 25 to a file.   usage: random_programs.py DIR N SEED"""
import importlib.util, os, sys
here = os.path.dirname(os.path.abspath(__file__))
d, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
sys.argv = ['rand.py']
spec = importlib.util.spec_from_file_location('rand86', here + '/../../../tests/native/rand.py')
rand = importlib.util.module_from_spec(spec); spec.loader.exec_module(rand)
os.makedirs(d, exist_ok=True)
for k in range(0, n, 25):
    open(f'{d}/r{k // 25:04}.zepto', 'w').write(rand.bundle(seed, list(range(k, min(n, k + 25)))))
