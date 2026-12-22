#!/usr/bin/env python3
"""A disk that refuses changes while routes wait in fetch or send events: tests/native/fetch_stored.py with a recording, which is
played back then. Every answer has to be the same, also those that say 500 because the data was read again from the disk.
    HOOKS=FILE sh native/rt/build.sh; stored.py --zc ZC --hooks FILE [--rounds N]        (--zc: of the same commit)
The last line is STORED REPLAY OK or FAILED"""
import argparse, json, os, shutil, subprocess, sys, tempfile
P = argparse.ArgumentParser(); P.add_argument("--zc", required=True); P.add_argument("--hooks", required=True); P.add_argument("--rounds", type=int, default=2); A = P.parse_args()
rt = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); tests = os.path.join(rt, "..", "..", "tests", "native"); w = tempfile.mkdtemp(prefix="replay-stored-"); bad = []
zc, hooks = os.path.abspath(A.zc), os.path.abspath(A.hooks); tls = ["--tls", rt + "/tls_arm64.elf"]
with open(w + "/zepto", "w") as f: f.write(f'#!/bin/sh\nunset ZEPTO_RECORD\nexec "{zc}" build "$2" -o "$4" --rt "{hooks}" --tls "{rt}/tls_arm64.elf"\n')
os.chmod(w + "/zepto", 0o755); subprocess.run([zc, "build", tests + "/fetch_stored.zepto", "-o", w + "/app", "--rt", rt + "/rt_arm64.elf", *tls], check=True)
cuts = "ZEPTO_TEST_CUT" in open(rt + "/journal.c").read()  # then one more round, in which what was refused cannot even be cut off
for n in range(A.rounds + cuts):
    cut = {"ZEPTO_TEST_CUT": "1"} if n == A.rounds else {}
    rec = f"{w}/rec{n}"; p = subprocess.run([sys.executable, tests + "/fetch_stored.py", w + "/zepto"], env={**os.environ, "ZEPTO_RECORD": rec, **cut}, capture_output=True, text=True, timeout=300)
    if p.returncode and not cut: bad.append(p.stdout[-600:] + p.stderr[-600:]); continue
    p = subprocess.run([w + "/app"], env={"ZEPTO_REPLAY": rec + "/000001.zrec", "ZEPTO_REPLAY_DATA": f"{w}/data{n}", "ZEPTO_REPLAY_OUT": f"{w}/out{n}"}, capture_output=True, text=True, timeout=300)
    ls = [json.loads(l) for l in open(f"{w}/out{n}")]; answers = [l for l in ls if "answer" in l]; gone = sum("read again from the disk" in l.get("why", "") for l in ls); refused = sum(l["status"] >= 500 for l in answers)
    print(f"round {n}: {len(answers)} answers, {refused} x 500 or 503, {gone} routes that had read what was gone, exit {p.returncode}")
    if p.returncode or "end" not in ls[-1] or ls[-1]["unanswered"] or not all(l["same"] for l in answers): bad.append(f"round {n}: {p.stderr[-300:]} {ls[-1]}")
    if refused < 50 or gone < 8 and not cut: bad.append(f"round {n}: the disk refused too little: this run says nothing")
print(*bad, sep="\n", end="\n" if bad else ""); print("STORED REPLAY", "FAILED: " + w if bad else "OK")
if not bad: shutil.rmtree(w)
sys.exit(bool(bad))
