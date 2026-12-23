#!/usr/bin/env python3
"""The 26 services of wt/bench: the same requests to the service for ARM64 and for x86-64, both by the own generator; the answers must
be the same (check_correctness of its run.py). usage: services.py ZC WORKDIR [NAME...]    on a Mac"""
import json, os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); top = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(here))))
sys.path.insert(0, top + '/bench/bench')
import run
zc, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
load = work + '/load'; os.makedirs(work, exist_ok=True); run.compile_load_binary(load)
def one(s):
    name, scenario = s; w = f'{work}/{name}'
    shutil.rmtree(w, ignore_errors=True); os.makedirs(w)  # the services keep their data here
    try:
        for arch in ('arm64', 'amd64'): subprocess.run([zc, 'build', os.path.dirname(scenario) + '/src', '-o', f'{w}/{arch}', '--target', 'darwin/' + arch], check=True, capture_output=True, text=True)
        r = run.check_correctness(f'{w}/arm64', f'{w}/amd64', json.load(open(scenario)), w, 1, 300, load_bin=load)
        return name, r.get('ok'), r.get('checks'), '' if r.get('ok') else json.dumps(r)[:600]
    except Exception as e: return name, False, 0, repr(e)[:600] + str(getattr(e, 'stderr', ''))[:300]
with ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as ex: res = list(ex.map(one, run.discover_services(top + '/bench/bench/services', ','.join(sys.argv[3:]) or None)))
for name, ok, n, d in res:
    if not ok: print('DIFFERS', name, d[-400:])
print(f'{len(res)} services, {sum(r[2] or 0 for r in res)} answers compared:', 'SERVICES OK' if all(r[1] for r in res) else 'SERVICES FAILED'); sys.exit(not all(r[1] for r in res))
