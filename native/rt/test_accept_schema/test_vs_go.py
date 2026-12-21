#!/usr/bin/env python3
"""
Independent differential acceptance suite for Zepto schema.c / schema_types.c.

Compares C (runner.c built against native/rt/*.c) byte-for-byte against Go 0.2.5 (zepto-025):
  1. refusals  -- 55+ refusal, error, warning, note, and edge cases
  2. fmt01     -- 20+ Zepto 0.1 headerless file edge cases
  3. interop   -- C <-> Go 0.2.5 bidirectional format 0.1 and format 2 exchange
  4. chains    -- 20 seeded random 4-step schema evolution chains (80 steps)
  5. kills     -- deterministic kill points + random async SIGKILL crash recovery

Usage:
  python3 test_vs_go.py --zepto /path/to/zepto-025 --runner /path/to/runner [--scale /path/to/test_scale] [--suite all|refusals|fmt01|interop|chains|kills] [--arena]
"""
import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
import random
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request

# ---------------------------------------------------------------------------
# Parse Go `zepto emit` output to get exact declared.tables/types/drops/migrates
# ---------------------------------------------------------------------------

def parse_go_string(s, pos):
    assert s[pos] == '"', f"expected quote at {pos}: {s[pos:pos+20]!r}"
    out = []
    i = pos + 1
    while i < len(s):
        c = s[i]
        if c == '"':
            return "".join(out), i + 1
        if c == "\\":
            i += 1
            esc = s[i]
            if esc in ('"', "\\", "/"):
                out.append(esc); i += 1
            elif esc == "n": out.append("\n"); i += 1
            elif esc == "r": out.append("\r"); i += 1
            elif esc == "t": out.append("\t"); i += 1
            elif esc == "b": out.append("\b"); i += 1
            elif esc == "f": out.append("\f"); i += 1
            elif esc == "a": out.append("\a"); i += 1
            elif esc == "v": out.append("\v"); i += 1
            elif esc == "x":
                out.append(chr(int(s[i+1:i+3], 16))); i += 3
            elif esc == "u":
                out.append(chr(int(s[i+1:i+5], 16))); i += 5
            elif esc == "U":
                out.append(chr(int(s[i+1:i+9], 16))); i += 9
            else:
                out.append(esc); i += 1
        else:
            out.append(c); i += 1
    raise ValueError("unterminated Go string")


def parse_go_str_slice(s, pos):
    # expects `[]string{...}`
    assert s.startswith("[]string{", pos), s[pos:pos+30]
    i = pos + len("[]string{")
    res = []
    while i < len(s):
        while i < len(s) and s[i] in " ,\t":
            i += 1
        if s[i] == "}":
            return res, i + 1
        val, i = parse_go_string(s, i)
        res.append(val)
    raise ValueError("unterminated []string")


def parse_go_cols(s, pos):
    # expects `[]schemaCol{{...}, {...}}`
    assert s.startswith("[]schemaCol{", pos), s[pos:pos+30]
    i = pos + len("[]schemaCol{")
    cols = []
    while i < len(s):
        while i < len(s) and s[i] in " ,\t":
            i += 1
        if s[i] == "}":
            return cols, i + 1
        assert s[i] == "{", s[i:i+20]
        i += 1
        col = {"name": "", "type": "", "was": "", "at": "", "def": False, "unique": False}
        while i < len(s):
            while i < len(s) and s[i] in " ,\t":
                i += 1
            if s[i] == "}":
                i += 1
                break
            m = re.match(r"(\w+):\s*", s[i:])
            assert m, s[i:i+30]
            k = m.group(1)
            i += m.end()
            if s[i] == '"':
                v, i = parse_go_string(s, i)
                col["type" if k == "typ" else k] = v
            elif s.startswith("true", i):
                col[k] = True; i += 4
            elif s.startswith("false", i):
                col[k] = False; i += 5
            else:
                raise ValueError(f"unexpected col val: {s[i:i+20]}")
        cols.append(col)
    raise ValueError("unterminated []schemaCol")


def parse_emitted_schema(go_src):
    types = {}
    tables = []
    drops = []
    migrates = []
    for line in go_src.splitlines():
        line = line.strip()
        if line.startswith("func init() { declared.types["):
            p = line.index("[") + 1
            k, p = parse_go_string(line, p)
            p = line.index('"', p)
            v, _ = parse_go_string(line, p)
            types[k] = v
        elif line.startswith("func init() { declared.tables = append(declared.tables, &schemaTable{"):
            i = line.index("&schemaTable{") + len("&schemaTable{")
            t = {"name": "", "was": "", "at": "", "cols": []}
            while i < len(line):
                while i < len(line) and line[i] in " ,\t": i += 1
                if line[i] == "}": break
                m = re.match(r"(\w+):\s*", line[i:])
                k = m.group(1); i += m.end()
                if k == "cols":
                    t["cols"], i = parse_go_cols(line, i)
                else:
                    t[k], i = parse_go_string(line, i)
            tables.append(t)
        elif line.startswith("func init() { declared.drops = append(declared.drops, schemaDrop{"):
            i = line.index("schemaDrop{") + len("schemaDrop{")
            d = {"table": "", "col": "", "at": ""}
            while i < len(line):
                while i < len(line) and line[i] in " ,\t": i += 1
                if line[i] == "}": break
                m = re.match(r"(\w+):\s*", line[i:])
                k = m.group(1); i += m.end()
                d[k], i = parse_go_string(line, i)
            drops.append(d)
        elif line.startswith("func init() { declared.migrates = append(declared.migrates, &schemaMigrate{"):
            i = line.index("&schemaMigrate{") + len("&schemaMigrate{")
            mig = {"name": "", "table": "", "old": "", "hash": "", "at": "",
                   "sets": [], "names": [], "changes": [], "old_cols": [], "ops": []}
            while i < len(line):
                while i < len(line) and line[i] in " ,\t": i += 1
                if line[i] == "}": break
                m = re.match(r"(\w+):\s*", line[i:])
                k = m.group(1); i += m.end()
                if k == "run":
                    break
                elif k in ("sets", "names", "changes"):
                    mig[k], i = parse_go_str_slice(line, i)
                elif k == "oldCols":
                    mig["old_cols"], i = parse_go_cols(line, i)
                else:
                    mig[k], i = parse_go_string(line, i)
            migrates.append(mig)
    return {"types": types, "tables": tables, "drops": drops, "migrates": migrates}


# ---------------------------------------------------------------------------
# Program compilation cache + Go/C execution helpers
# ---------------------------------------------------------------------------

def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


def norm_stderr(s, data_dir, strip_trace=False):
    s = s.replace(data_dir, "<DIR>")
    s = re.sub(r"tables\.jsonl\.before-\d+(-\d+)?", "tables.jsonl.before-<TS>", s)
    if strip_trace:
        # Remove trace lines `    at file:line\n` (standalone runner.c has no compiled line table)
        s = "\n".join(ln for ln in s.splitlines() if not re.match(r"^    at [^:]+:\d+$", ln))
        if s and not s.endswith("\n"):
            s += "\n"
    return s


def norm_jsonl(s):
    return re.sub(r'"file": "[0-9a-f]{16}"', '"file": "<EPOCH>"', s)


class ProgCache:
    def __init__(self, zepto_bin, workdir):
        self.zepto = zepto_bin
        self.workdir = workdir
        self.cache = {}

    def build(self, zepto_code, extra_spec=None):
        """Compile a Zepto program with zepto-025 (cached by code hash) and return (go_bin, spec_dict)."""
        key = hashlib.sha256(zepto_code.encode()).hexdigest()[:16]
        if key not in self.cache:
            pdir = os.path.join(self.workdir, "prog_" + key)
            os.makedirs(pdir, exist_ok=True)
            with open(os.path.join(pdir, "main.zepto"), "w") as f:
                f.write(zepto_code)
            em = subprocess.run([self.zepto, "emit", pdir], capture_output=True, text=True)
            if em.returncode != 0:
                raise RuntimeError(f"zepto emit failed:\n{em.stderr}\nCODE:\n{zepto_code}")
            base_spec = parse_emitted_schema(em.stdout)
            binp = os.path.join(pdir, "app")
            bd = subprocess.run([self.zepto, "build", "-o", binp, pdir], capture_output=True, text=True)
            if bd.returncode != 0:
                raise RuntimeError(f"zepto build failed:\n{bd.stderr}\nCODE:\n{zepto_code}")
            self.cache[key] = (binp, base_spec)
        binp, base_spec = self.cache[key]
        spec = json.loads(json.dumps(base_spec))
        if extra_spec:
            merge_extra_spec(spec, extra_spec)
        return binp, spec


def merge_extra_spec(spec, extra):
    # extra may provide: col_meta {Table: {col: {def_json, rule, ref, cascade}}},
    # uniques {Table: [[col, ...]]}, type_meta {Type: {field: {def_json, rule}}},
    # mig_ops {mig_name: [ops...]}, old_meta {mig_name: {field: {def_json, rule}}}, after [...]
    col_meta = extra.get("col_meta", {})
    uniques = extra.get("uniques", {})
    for t in spec["tables"]:
        tm = col_meta.get(t["name"], {})
        for c in t["cols"]:
            cm = tm.get(c["name"], {})
            c.update(cm)
        if t["name"] in uniques:
            t["uniques"] = uniques[t["name"]]
    if "type_meta" in extra:
        spec["type_meta"] = extra["type_meta"]
    mig_ops = extra.get("mig_ops", {})
    old_meta = extra.get("old_meta", {})
    for m in spec["migrates"]:
        if m["name"] in mig_ops:
            m["ops"] = mig_ops[m["name"]]
        om = old_meta.get(m["name"], {})
        for oc in m["old_cols"]:
            if oc["name"] in om:
                oc.update(om[oc["name"]])
    if "after" in extra:
        spec["after"] = extra["after"]


def run_go(go_bin, data_dir, env_extra=None, post_urls=None):
    port = free_port()
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    p = subprocess.Popen([go_bin, str(port), data_dir], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    started = False
    http_res = []
    deadline = time.time() + 10.0
    while time.time() < deadline:
        if p.poll() is not None:
            break
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/ok", timeout=0.2) as r:
                if r.status == 200:
                    started = True
                    break
        except Exception:
            time.sleep(0.01)
    if started and post_urls:
        for method, path, body in post_urls:
            req = urllib.request.Request(
                f"http://127.0.0.1:{port}{path}",
                data=body.encode() if body is not None else None,
                method=method,
                headers={"Content-Type": "application/json"} if body is not None else {},
            )
            with urllib.request.urlopen(req, timeout=5.0) as r:
                http_res.append((r.status, r.read().decode()))
    if started:
        p.terminate()
    out, err = p.communicate(timeout=10)
    rc = 0 if started else p.returncode
    return rc, out, err, http_res


def run_c(runner_bin, spec, data_dir, workdir, env_extra=None, arena=False):
    sf = os.path.join(workdir, f"spec_{os.getpid()}_{random.randint(0, 99999999)}.json")
    with open(sf, "w") as f:
        json.dump(spec, f)
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    cmd = [runner_bin, sf, data_dir] + (["arena"] if arena else [])
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=15)
    os.unlink(sf)
    return r.returncode, r.stdout, r.stderr


def read_dir_state(d):
    files = sorted(os.listdir(d))
    jsonl = None
    p = os.path.join(d, "tables.jsonl")
    if os.path.exists(p):
        jsonl = open(p, "r").read()
    backups = {}
    leftovers = []
    for nm in files:
        if nm.startswith("tables.jsonl.before-"):
            backups[nm] = open(os.path.join(d, nm), "r").read()
        elif nm.endswith(".new") or nm.endswith(".keep"):
            leftovers.append(nm)
    return jsonl, backups, leftovers


def wrap_zepto(body):
    return body.strip() + '\nroute GET "/ok" -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'


def hdr2(tables, types=None, migrated=None):
    tpart = ", ".join(
        json.dumps(t) + ": [" + ", ".join(
            "[" + ", ".join(json.dumps(x) for x in c) + "]" for c in cols
        ) + "]"
        for t, cols in tables.items()
    )
    types = types or {}
    typart = ", ".join(f"{json.dumps(k)}: {json.dumps(types[k])}" for k in sorted(types))
    migrated = migrated or []
    mpart = ", ".join(
        json.dumps(m) if isinstance(m, str) else f"[{json.dumps(m[0])}, {json.dumps(m[1])}]"
        for m in migrated
    )
    return f'["zepto-data", 2, {{"file": "0123456789abcdef", "tables": {{{tpart}}}, "types": {{{typart}}}, "migrated": [{mpart}]}}]\n'


def rowline(table, obj):
    return f'[[{json.dumps(table)}, {json.dumps(obj)}]]\n'


def delline(table, rid):
    return f'[[{json.dumps(table)}, {rid}]]\n'


# ---------------------------------------------------------------------------
# Case comparator
# ---------------------------------------------------------------------------

class Runner:
    def __init__(self, zepto_bin, runner_bin, scale_bin, arena=False):
        self.tmp = tempfile.mkdtemp(prefix="accept-vs-go-")
        self.cache = ProgCache(zepto_bin, self.tmp)
        self.runner_bin = runner_bin
        self.scale_bin = scale_bin
        self.arena = arena
        self.passed = 0
        self.failed = 0
        self.failures = []

    def cleanup(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def fail(self, name, msg):
        self.failed += 1
        self.failures.append((name, msg))
        print(f"FAIL [{name}]: {msg}", file=sys.stderr)

    def ok(self):
        self.passed += 1

    def compare_case(self, name, init_jsonl, zepto_body, extra_spec=None,
                     strip_trace=False, unordered_stderr=False, expect_diverge=None):
        code = wrap_zepto(zepto_body)
        go_bin, spec = self.cache.build(code, extra_spec)
        d_go = tempfile.mkdtemp(prefix="go-", dir=self.tmp)
        d_c = tempfile.mkdtemp(prefix="c-", dir=self.tmp)
        if init_jsonl is not None:
            open(os.path.join(d_go, "tables.jsonl"), "w").write(init_jsonl)
            open(os.path.join(d_c, "tables.jsonl"), "w").write(init_jsonl)

        rc_go, _, err_go, _ = run_go(go_bin, d_go)
        rc_c, _, err_c = run_c(self.runner_bin, spec, d_c, self.tmp, arena=self.arena)

        if expect_diverge:
            # Verify documented intentional divergence
            if expect_diverge(rc_go, err_go, rc_c, err_c, d_go, d_c):
                self.ok()
            else:
                self.fail(name, f"divergence check failed: go_rc={rc_go} c_rc={rc_c}\nGO: {err_go!r}\nC:  {err_c!r}")
            return

        if rc_go != rc_c:
            self.fail(name, f"exit code mismatch: go={rc_go} c={rc_c}\nGO stderr:\n{err_go}\nC stderr:\n{err_c}")
            return

        eg = norm_stderr(err_go, d_go, strip_trace=strip_trace)
        ec = norm_stderr(err_c, d_c, strip_trace=strip_trace)
        if unordered_stderr:
            if sorted(eg.splitlines()) != sorted(ec.splitlines()):
                self.fail(name, f"stderr mismatch (set):\nGO:\n{eg!r}\nC:\n{ec!r}")
                return
        elif eg != ec:
            self.fail(name, f"stderr mismatch:\nGO:\n{eg!r}\nC:\n{ec!r}")
            return

        jg, bg, lg = read_dir_state(d_go)
        jc, bc, lc = read_dir_state(d_c)
        if lc:
            self.fail(name, f"C left temporary files: {lc}")
            return
        if (jg is None) != (jc is None) or (jg is not None and norm_jsonl(jg) != norm_jsonl(jc)):
            self.fail(name, f"tables.jsonl mismatch:\nGO:\n{jg!r}\nC:\n{jc!r}")
            return
        if len(bg) != len(bc):
            self.fail(name, f"backup count mismatch: go={list(bg.keys())} c={list(bc.keys())}")
            return
        if bc and init_jsonl is not None:
            for bname, bcontent in bc.items():
                if bcontent != init_jsonl:
                    self.fail(name, f"C backup {bname} does not match original tables.jsonl!")
                    return
        if rc_c != 0 and init_jsonl is not None:
            if jc != init_jsonl:
                self.fail(name, f"C modified tables.jsonl on refusal!")
                return
            if bc:
                self.fail(name, f"C created .before-* backup on refusal: {list(bc.keys())}")
                return
        self.ok()

    # -----------------------------------------------------------------------
    # Suite 1: Refusals, warnings, notes, and edge cases (byte-for-byte vs Go)
    # -----------------------------------------------------------------------
    def run_refusals(self):
        print("--- Suite 1: Refusals, warnings, notes & edge cases ---")
        # Pre-compute exact migrate hashes via emit where needed for edited-migrate tests
        base_1 = hdr2({"Task": [["id", "int"], ["title", "str"]]}) + rowline("Task", {"id": 1, "title": "a"})
        base_2 = base_1 + rowline("Task", {"id": 2, "title": "b"})

        cases = [
            # 1-4: Table claim / was conflicts & empty tables
            ("table_was_conflict",
             hdr2({"A": [["id", "int"]], "B": [["id", "int"]]}) + rowline("A", {"id": 1}) + rowline("B", {"id": 1}),
             "table A was B { }", None),
            ("table_was_empty_target",
             hdr2({"A": [["id", "int"]], "B": [["id", "int"], ["x", "int"]]}) + rowline("B", {"id": 1, "x": 7}),
             "table A was B { x: int }", None),
            ("table_was_empty_source",
             hdr2({"A": [["id", "int"], ["x", "int"]], "B": [["id", "int"]]}) + rowline("A", {"id": 1, "x": 7}),
             "table A was B { x: int }", None),
            ("table_was_both_empty_keeps_last",
             hdr2({"B": [["id", "int"]]}) + delline("B", 7),
             "table A was B { }", None),

            # 5-10: Orphan & dropped tables
            ("orphan_1row_1fresh", base_1, "table Todo { title: str }", None),
            ("orphan_2rows_0fresh",
             hdr2({"Task": [["id", "int"]], "Keep": [["id", "int"]]}) + rowline("Task", {"id": 1}) + rowline("Task", {"id": 2}) + rowline("Keep", {"id": 1}),
             "table Keep { }", None),
            ("orphan_2fresh", base_1, "table Todo { title: str }\ntable Note { body: str }", None),
            ("orphan_2tables_1fresh",
             hdr2({"A": [["id", "int"]], "B": [["id", "int"]]}) + rowline("A", {"id": 1}) + rowline("B", {"id": 1}),
             "table C { }", None),
            ("drop_table", base_2, "drop Task\ntable Keep { x: int = 0 }", None),
            ("drop_empty_table_no_backup", hdr2({"Task": [["id", "int"], ["title", "str"]]}) + delline("Task", 3),
             "table Keep { x: int = 0 }", None),

            # 11-15: Lost & dropped columns
            ("lost_col_0match_1row", base_1, "table Task { }", None),
            ("lost_col_0match_2rows", base_2, "table Task { }", None),
            ("lost_col_1match", base_1, "table Task { name: str }", None),
            ("lost_col_1match_unique",
             hdr2({"Task": [["id", "int"], ["slug", "str", "unique"]]}) + rowline("Task", {"id": 1, "slug": "s1"}),
             "table Task { key: str }", None),
            ("lost_col_2match", base_1, "table Task { a: str\n b: str }", None),
            ("drop_col", base_2, "table Task { }\ndrop Task.title", None),

            # 16-19: Column `was` conflicts & name reuse
            ("col_was_conflict",
             hdr2({"T": [["id", "int"], ["a", "str"], ["b", "str"]]}) + rowline("T", {"id": 1, "a": "x", "b": "y"}),
             "table T { a: str was b }", None),
            ("col_was_conflict_and_type_change",
             hdr2({"T": [["id", "int"], ["a", "int"], ["b", "str"]]}) + rowline("T", {"id": 1, "a": 1, "b": "y"}),
             "table T { a: str was b }", None),
            ("col_name_reuse_before",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": 42}),
             'table T { old: int? was n\n n: str = "" }',
             {"col_meta": {"T": {"n": {"def_json": '""'}}}}),
            ("col_name_reuse_after",
             hdr2({"T": [["id", "int"], ["old", "int?"], ["n", "str"]]}) + rowline("T", {"id": 1, "old": 42, "n": "hi"}),
             'table T { old: int? was n\n n: str = "" }',
             {"col_meta": {"T": {"n": {"def_json": '""'}}}}),

            # 20-27: Type mismatches & st_spell
            ("type_mismatch_plain", base_1, "table Task { title: int }", None),
            ("type_mismatch_with_pending_mig", base_1,
             'table Task { title: int }\nmigrate "other" (row: Task) { row.title = 1 }',
             {"mig_ops": {"other": [{"op": "set_json", "col": "title", "val": "1"}]}}),
            ("type_mismatch_with_stale_mig",
             hdr2({"Task": [["id", "int"], ["title", "str"]]}, migrated=[["done", "1111111111111111"]]) + rowline("Task", {"id": 1, "title": "a"}),
             'table Task { title: int }\nmigrate "done" (row: Task) { row.title = 1 }',
             {"mig_ops": {"done": [{"op": "nop"}]}}),
            ("type_mismatch_struct_spell",
             hdr2({"T": [["id", "int"], ["a", "Addr"]]}, types={"Addr": "struct{city: str, zip: int}"}) + rowline("T", {"id": 1, "a": {"city": "NYC", "zip": 10001}}),
             "struct Addr { city: str\n zip: str }\ntable T { a: Addr }", None),
            ("type_mismatch_enum_spell",
             hdr2({"T": [["id", "int"], ["c", "Color"]]}, types={"Color": "enum{Red, Green, Blue}"}) + rowline("T", {"id": 1, "c": "Red"}),
             "enum Color { Red\n Green }\ntable T { c: Color }", None),
            ("type_mismatch_opt_spell",
             hdr2({"T": [["id", "int"], ["a", "Addr?"]]}, types={"Addr": "struct{x: int}"}) + rowline("T", {"id": 1, "a": {"x": 1}}),
             "struct Addr { x: int }\ntable T { a: Addr }", None),
            ("type_mismatch_str_to_json", base_1, "table Task { title: Json }", None),
            ("type_mismatch_json_to_str",
             hdr2({"Task": [["id", "int"], ["title", "Json"]]}) + rowline("Task", {"id": 1, "title": {"k": 1}}),
             "table Task { title: str }", None),
            ("type_mismatch_map_key",
             hdr2({"T": [["id", "int"], ["m", "{int: str}"]]}) + rowline("T", {"id": 1, "m": {"1": "a"}}),
             "table T { m: {str: str} }", None),
            ("type_mismatch_enum_add_field",
             hdr2({"T": [["id", "int"], ["e", "E"]]}, types={"E": "enum{A(x: int)}"}) + rowline("T", {"id": 1, "e": {"A": {"x": 1}}}),
             "enum E { A(x: int, y: int) }\ntable T { e: E }", None),

            # 28-29: Unfilled new columns (every with_default branch!)
            ("unfilled_all_defaults",
             hdr2({"T": [["id", "int"]]}) + rowline("T", {"id": 1}),
             "struct Pt { x: int }\ntable T {\n  a: int\n  b: big\n  c: float\n  d: bool\n  e: str\n  f: [int]\n  g: {int}\n  h: {str: int}\n  p: Pt\n  u: (int, str)\n}", None),
            ("unfilled_with_pending_mig",
             hdr2({"T": [["id", "int"], ["x", "int"]]}) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: str }\nmigrate "touch x" (row: T) { row.x = 2 }',
             {"mig_ops": {"touch x": [{"op": "set_json", "col": "x", "val": "2"}]}}),

            # 30-34: old struct validation
            ("old_col_missing", base_1,
             'table Task { title: str }\nstruct OldTask { ghost: str }\nmigrate "m" (row: Task, old: OldTask) { row.title = old.ghost }',
             {"mig_ops": {"m": [{"op": "nop"}]}}),
            ("old_col_wrong_type", base_1,
             'table Task { title: str }\nstruct OldTask { title: int }\nmigrate "m" (row: Task, old: OldTask) { row.title = str(old.title) }',
             {"mig_ops": {"m": [{"op": "nop"}]}}),
            ("old_col_json_ok",
             hdr2({"T": [["id", "int"], ["x", "int"]]}) + rowline("T", {"id": 1, "x": 7}),
             'table T { x: str }\nstruct OldT { x: Json }\nmigrate "m" (row: T, old: OldT) { row.x = to_json(old.x) }',
             {"mig_ops": {"m": [{"op": "copy_old", "col": "x", "old_idx": 0, "conv": "json_str", "mig_idx": 0}]}}),
            ("old_col_json_opt_refused",
             hdr2({"T": [["id", "int"], ["x", "int"]]}) + rowline("T", {"id": 1, "x": 7}),
             'table T { x: str }\nstruct OldT { x: Json? }\nmigrate "m" (row: T, old: OldT) { row.x = "ok" }',
             {"mig_ops": {"m": [{"op": "nop"}]}}),
            ("old_col_wider_ok",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": 5}),
             'table T { s: int }\nstruct OldT { n: float }\nmigrate "m" (row: T, old: OldT) { row.s = round(old.n * 10.0) }',
             {"mig_ops": {"m": [{"op": "copy_old", "col": "s", "old_idx": 0, "conv": "float_mul_round", "mul": 10}]}}),

            # 35-37: inexact int -> float
            ("inexact_top_level",
             hdr2({"T": [["id", "int"], ["v", "int"]]}) + rowline("T", {"id": 1, "v": 9007199254740993}),
             "table T { v: float }", None),
            ("inexact_renamed_col",
             hdr2({"T": [["id", "int"], ["old_v", "int"]]}) + rowline("T", {"id": 1, "old_v": 9007199254740993}),
             "table T { v: float was old_v }", None),
            ("inexact_exact_ok",
             hdr2({"T": [["id", "int"], ["v", "int"]]}) + rowline("T", {"id": 1, "v": 9007199254740992}) + rowline("T", {"id": 2, "v": 9007199254740994}),
             "table T { v: float }", None),
            ("inexact_int64_min",
             hdr2({"T": [["id", "int"], ["v", "int"]]}) + rowline("T", {"id": 1, "v": -9223372036854775808}),
             "table T { v: float }", None),
            ("inexact_list",
             hdr2({"T": [["id", "int"], ["v", "[int]"]]}) + rowline("T", {"id": 1, "v": [1, 9007199254740993]}),
             "table T { v: [float] }", None),
            ("inexact_set",
             hdr2({"T": [["id", "int"], ["v", "{int}"]]}) + rowline("T", {"id": 1, "v": [9007199254740993]}),
             "table T { v: {float} }", None),
            ("inexact_map",
             hdr2({"T": [["id", "int"], ["v", "{str: int}"]]}) + rowline("T", {"id": 1, "v": {"k": 9007199254740993}}),
             "table T { v: {str: float} }", None),
            ("inexact_tuple",
             hdr2({"T": [["id", "int"], ["v", "(int, int)"]]}) + rowline("T", {"id": 1, "v": [1, 9007199254740993]}),
             "table T { v: (int, float) }", None),
            ("inexact_struct",
             hdr2({"T": [["id", "int"], ["b", "Box"]]}, types={"Box": "struct{n: int}"}) + rowline("T", {"id": 1, "b": {"n": 9007199254740993}}),
             "struct Box { n: float }\ntable T { b: Box }", None),
            ("inexact_enum_named",
             hdr2({"T": [["id", "int"], ["s", "Sh"]]}, types={"Sh": "enum{Dot, Circle(r: int)}"}) + rowline("T", {"id": 1, "s": {"Circle": {"r": 9007199254740993}}}),
             "enum Sh { Dot\n Circle(r: float) }\ntable T { s: Sh }", None),
            ("inexact_enum_unnamed",
             hdr2({"T": [["id", "int"], ["s", "Sh"]]}, types={"Sh": "enum{Dot, Pair(int, int)}"}) + rowline("T", {"id": 1, "s": {"Pair": [1, 9007199254740993]}}),
             "enum Sh { Dot\n Pair(int, float) }\ntable T { s: Sh }", None),

            # 38-42: Unique, composite unique, rules, refs
            ("no_longer_unique_note",
             hdr2({"T": [["id", "int"], ["k", "str", "unique"]]}) + rowline("T", {"id": 1, "k": "a"}),
             "table T { k: str }", None),
            ("add_unique_ok_no_backup",
             hdr2({"T": [["id", "int"], ["k", "str"]]}) + rowline("T", {"id": 1, "k": "a"}) + rowline("T", {"id": 2, "k": "b"}),
             "table T { k: str unique }", None),
            ("add_unique_clash_multi",
             hdr2({"T": [["id", "int"], ["k", "str"]]}) + rowline("T", {"id": 1, "k": "a"}) + rowline("T", {"id": 2, "k": "a"}) + rowline("T", {"id": 3, "k": "a"}),
             "table T { k: str unique }", None),
            ("add_composite_unique_clash",
             hdr2({"T": [["id", "int"], ["a", "int"], ["b", "str"]]}) + rowline("T", {"id": 1, "a": 1, "b": "x"}) + rowline("T", {"id": 2, "a": 1, "b": "x"}),
             "table T { a: int\n b: str\n unique(a, b) }",
             {"uniques": {"T": [["a", "b"]]}}),
            ("add_rule_broken",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": -5}),
             "table T { n: int(0..100) }",
             {"col_meta": {"T": {"n": {"rule": {"kind": "int_range", "haslo": 1, "lo": 0, "hashi": 1, "hi": 100}}}}}),
            ("add_ref_dangling_req",
             hdr2({"P": [["id", "int"]], "C": [["id", "int"], ["p_id", "int"]]}) + rowline("P", {"id": 1}) + rowline("C", {"id": 1, "p_id": 99}),
             "table P { }\ntable C { p_id: P.id }",
             {"col_meta": {"C": {"p_id": {"ref": "P"}}}}),
            ("add_ref_dangling_opt",
             hdr2({"P": [["id", "int"]], "C": [["id", "int"], ["p_id", "int?"]]}) + rowline("P", {"id": 1}) + rowline("C", {"id": 1, "p_id": 99}),
             "table P { }\ntable C { p_id: P.id? }",
             {"col_meta": {"C": {"p_id": {"ref": "P"}}}}),

            # 43-49: Edited migrates (warning vs refusal)
            ("edited_warn_no_change",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int }\nmigrate "m1" (row: T) { row.x = 2 }',
             {"mig_ops": {"m1": [{"op": "set_json", "col": "x", "val": "2"}]}}),
            ("edited_refuse_col_change",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.y = 5 }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            ("edited_refuse_star",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.delete() }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            ("edited_refuse_new_table",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: int = 0 }\ntable N { k: int = 0 }\nmigrate "m1" { for t in T { N.add(k=t.x) } }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}, "N": {"k": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            ("edited_refuse_tuple_stays",
             hdr2({"T": [["id", "int"], ["p", "(int, str)"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "p": [1, "a"], "x": 1}),
             'table T { p: (int, str)\n x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.p = (2, "b") }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            ("edited_ok_plain_stays",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.x = 9 }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            ("edited_ok_shadowed_by_pending",
             hdr2({"T": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "x": 1}),
             'table T { x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.y = 1 }\nmigrate "m2" (row: T) { row.y = 2 }',
             {"col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}], "m2": [{"op": "set_json", "col": "y", "val": "2"}]}}),

            # 50-51: Migrate failures & post-migrate unique clashes
            ("migrate_fail_per_row", base_2,
             'table Task { title: str }\nmigrate "boom" (row: Task) { if row.id == 2 { fail("bad row") } }',
             {"mig_ops": {"boom": [{"op": "fail", "if_id": 2, "msg": "bad row"}]}}, True),
            ("migrate_fail_once", base_2,
             'table Task { title: str }\nmigrate "once boom" { fail("once failed") }',
             {"mig_ops": {"once boom": [{"op": "fail", "if_id": 0, "msg": "once failed"}]}}, True),
            ("migrate_fail_div_zero", base_2,
             'table Task { title: str }\nmigrate "div0" (row: Task) { if row.id == 2 { let _ = 1 / 0 } }',
             {"mig_ops": {"div0": [{"op": "div_zero", "if_id": 2}]}}, True),
            ("migrate_unique_clash_per_row", base_2,
             'table Task { title: str unique }\nmigrate "dup" (row: Task) { row.title = "same" }',
             {"mig_ops": {"dup": [{"op": "set_json", "col": "title", "val": '"same"'}]}}),
            ("migrate_unique_clash_once_composite",
             hdr2({"T": [["id", "int"], ["a", "int"], ["b", "str"]]}) + rowline("T", {"id": 1, "a": 1, "b": "x"}) + rowline("T", {"id": 2, "a": 2, "b": "x"}),
             'table T { a: int\n b: str\n unique(a, b) }\nmigrate "dup2" { for r in T { r.a = 1 } }',
             {"uniques": {"T": [["a", "b"]]}, "mig_ops": {"dup2": [{"op": "once_set_all", "table": "T", "col": "a", "val": "1"}]}}),

            # 52-53: once migrate empty vs all-dropped, and escaped migrate names
            ("migrate_once_empty_db",
             hdr2({"T": [["id", "int"], ["x", "int"]]}) + delline("T", 1),
             'table T { x: int }\nmigrate "seed" { T.add(x=99) }',
             {"mig_ops": {"seed": [{"op": "add_row", "table": "T", "json": '{"x": 99}'}]}}),
            ("migrate_once_dropped_has_rows",
             hdr2({"Old": [["id", "int"]], "T": [["id", "int"], ["x", "int"]]}) + rowline("Old", {"id": 1}),
             'drop Old\ntable T { x: int }\nmigrate "seed" { T.add(x=99) }',
             {"mig_ops": {"seed": [{"op": "add_row", "table": "T", "json": '{"x": 99}'}]}}),
            ("migrate_escaped_name",
             base_1,
             'table Task { title: str }\nmigrate "fix \\"quotes\\" & \\\\ Caf\\u00e9" (row: Task) { row.title = "ok" }',
             {"mig_ops": {'fix "quotes" & \\ Café': [{"op": "set_json", "col": "title", "val": '"ok"'}]}}),

            # 54-56: Preliminary unnamed migrates, version > 2, damaged files, truncated line
            ("prelim_1_refuse",
             hdr2({"T": [["id", "int"]]}, migrated=["abc123"]) + rowline("T", {"id": 1}),
             'table T { }\nmigrate "m1" (row: T) { }',
             {"mig_ops": {"m1": [{"op": "nop"}]}}),
            ("prelim_2_refuse",
             hdr2({"T": [["id", "int"]]}, migrated=["abc", "def"]) + rowline("T", {"id": 1}),
             'table T { }\nmigrate "m1" (row: T) { }',
             {"mig_ops": {"m1": [{"op": "nop"}]}}),
            ("prelim_upgrade_clean",
             hdr2({"T": [["id", "int"]]}, migrated=["abc123"]) + rowline("T", {"id": 1}),
             "table T { }", None),
            ("format_version_3",
             '["zepto-data", 3, {"file": "0123456789abcdef", "tables": {}, "types": {}, "migrated": []}]\n',
             "table T { }", None),
            ("damaged_json_line",
             hdr2({"T": [["id", "int"]]}) + '[["T", {"id": 1}]]\nnot json\n',
             "table T { x: int = 0 }", {"col_meta": {"T": {"x": {"def_json": "0"}}}}),
            ("damaged_second_header",
             hdr2({"T": [["id", "int"]]}) + hdr2({"T": [["id", "int"]]}),
             "table T { x: int = 0 }", {"col_meta": {"T": {"x": {"def_json": "0"}}}}),
            ("damaged_unknown_table_v2",
             hdr2({"T": [["id", "int"]]}) + rowline("Ghost", {"id": 1}),
             "table T { x: int = 0 }", {"col_meta": {"T": {"x": {"def_json": "0"}}}}),
            ("damaged_bad_row_type",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": "oops"}),
             "table T { n: int\n x: int = 0 }", {"col_meta": {"T": {"x": {"def_json": "0"}}}}),
            ("truncated_last_line_ignored",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": 5}) + '[["T", {"id": 2, "n": ',
             "table T { n: float }", None),
            ("new_empty_folder_with_migrate",
             None,
             'table T { x: int = 0 }\nmigrate "init" (row: T) { row.x = 1 }',
             {"col_meta": {"T": {"x": {"def_json": "0"}}}, "mig_ops": {"init": [{"op": "nop"}]}}),

            # --- Round 2 adversarial cases ---
            # Edited migrate touching reused column name (`old: str? was n, n: str = ""`)
            ("edited_refuse_reused_col_name",
             hdr2({"T": [["id", "int"], ["n", "str"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "n": "hi"}),
             'table T { old: str? was n\n n: str = "" }\nmigrate "m1" (row: T) { row.n = "x" }',
             {"col_meta": {"T": {"n": {"def_json": '""'}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            # Edited migrate on renamed table
            ("edited_refuse_renamed_table",
             hdr2({"Old": [["id", "int"], ["x", "int"]]}, migrated=[["m1", "deadbeef00000000"]]) + rowline("Old", {"id": 1, "x": 1}),
             'table New was Old { x: int\n y: int = 0 }\nmigrate "m1" (row: New) { row.y = 2 }',
             {"col_meta": {"New": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            # Edited migrate touching struct column when table changes (`stays` false for named types!)
            ("edited_refuse_struct_stays",
             hdr2({"T": [["id", "int"], ["a", "Addr"], ["x", "int"]]}, types={"Addr": "struct{city: str}"}, migrated=[["m1", "deadbeef00000000"]]) + rowline("T", {"id": 1, "a": {"city": "NYC"}, "x": 1}),
             'struct Addr { city: str\n zip: str = "" }\ntable T { a: Addr\n x: int\n y: int = 0 }\nmigrate "m1" (row: T) { row.a = Addr("LA", "90001") }',
             {"type_meta": {"Addr": {"zip": {"def_json": '""'}}}, "col_meta": {"T": {"y": {"def_json": "0"}}}, "mig_ops": {"m1": [{"op": "nop"}]}}),
            # Cascade delete + non-cascade ref broken vs fixed by second migrate
            ("migrate_cascade_and_dangling_refuse",
             hdr2({"P": [["id", "int"]], "Ch": [["id", "int"], ["p_id", "int"]], "Au": [["id", "int"], ["p_id", "int"]]})
             + rowline("P", {"id": 1}) + rowline("P", {"id": 2})
             + rowline("Ch", {"id": 1, "p_id": 1}) + rowline("Au", {"id": 1, "p_id": 2}),
             'table P { }\ntable Ch { p_id: P.id cascade }\ntable Au { p_id: P.id }\nmigrate "delP" (row: P) { row.delete() }',
             {"col_meta": {"Ch": {"p_id": {"ref": "P", "cascade": True}}, "Au": {"p_id": {"ref": "P"}}},
              "mig_ops": {"delP": [{"op": "del_if_id", "id": 1}, {"op": "del_if_id", "id": 2}]}}),
            ("migrate_cascade_and_dangling_fixed_by_m2",
             hdr2({"P": [["id", "int"]], "Ch": [["id", "int"], ["p_id", "int"]], "Au": [["id", "int"], ["p_id", "int"]]})
             + rowline("P", {"id": 1}) + rowline("P", {"id": 2})
             + rowline("Ch", {"id": 1, "p_id": 1}) + rowline("Au", {"id": 1, "p_id": 2}),
             'table P { }\ntable Ch { p_id: P.id cascade }\ntable Au { p_id: P.id }\nmigrate "delP" (row: P) { row.delete() }\nmigrate "fixAu" (row: Au) { if P.get(row.p_id) == none { row.delete() } }',
             {"col_meta": {"Ch": {"p_id": {"ref": "P", "cascade": True}}, "Au": {"p_id": {"ref": "P"}}},
              "mig_ops": {"delP": [{"op": "del_if_id", "id": 1}, {"op": "del_if_id", "id": 2}],
                          "fixAu": [{"op": "fix_ref", "col": "p_id", "ref": "P"}]}}),
            # Interleaved per-row + once + per-row: deleted row skipped, added row NOT visited by per-row 2!
            ("migrate_interleaved_order",
             hdr2({"T": [["id", "int"], ["v", "int"]]}) + rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": 2}) + rowline("T", {"id": 3, "v": 3}),
             'table T { v: int }\nmigrate "m1" (row: T) { row.v = row.v * 10 }\nmigrate "m2" { if T.get(2) != none { T.get(2)!.delete() }\n T.add(v=999) }\nmigrate "m3" (row: T) { row.v = row.v + 1 }',
             {"mig_ops": {
                 "m1": [{"op": "set_col_arith", "col": "v", "from": "v", "mul": 10, "add": 0}],
                 "m2": [{"op": "once_del_id", "table": "T", "id": 2}, {"op": "add_row", "table": "T", "json": '{"v": 999}'}],
                 "m3": [{"op": "set_col_arith", "col": "v", "from": "v", "mul": 1, "add": 1}],
             }}),
            # Per-row old reads LATEST updated row (not earlier superseded line) on a RENAMED table!
            ("migrate_old_latest_on_renamed_table",
             hdr2({"Old": [["id", "int"], ["s", "str"]]})
             + rowline("Old", {"id": 1, "s": "stale1"})
             + rowline("Old", {"id": 2, "s": "gone"})
             + delline("Old", 2)
             + rowline("Old", {"id": 1, "s": "fresh1"})
             + '[["Old", {"id": 3, "s": "mid3"}], ["Old", {"id": 3, "s": "final3"}]]\n',
             'table New was Old { out: str }\nstruct OldRow { s: str }\nmigrate "cp" (row: New, old: OldRow) { row.out = "ok:" + old.s }',
             {"mig_ops": {"cp": [{"op": "copy_old", "col": "out", "old_idx": 0, "conv": "str_prefix", "prefix": "ok:"}]}}),
            # Column reorder only -> NO .before-* backup, new column order in header & rows
            ("col_reorder_only",
             hdr2({"T": [["id", "int"], ["a", "int"], ["b", "str"]]}) + rowline("T", {"id": 1, "a": 7, "b": "hi"}),
             "table T { b: str\n a: int }", None),
            # Deep mixed inexact path: enum -> list -> map -> struct -> int->float
            ("inexact_deep_mixed_path",
             hdr2({"T": [["id", "int"], ["x", "Wrap"]]}, types={"Wrap": "enum{Items([ {str: Leaf} ])}", "Leaf": "struct{n: int}"})
             + rowline("T", {"id": 1, "x": {"Items": [[{"k": {"n": 1}}, {"k": {"n": 9007199254740993}}]]}}),
             "struct Leaf { n: float }\nenum Wrap { Items([{str: Leaf}]) }\ntable T { x: Wrap }", None),
            # Old struct field rule failure mid-migrate -> refused cleanly, data untouched!
            ("old_struct_rule_fails",
             hdr2({"T": [["id", "int"], ["n", "int"]]}) + rowline("T", {"id": 1, "n": 20}) + rowline("T", {"id": 2, "n": 5}),
             'table T { s: str }\nstruct OldT { n: int(10..) }\nmigrate "conv" (row: T, old: OldT) { row.s = str(old.n) }',
             {"old_meta": {"conv": {"n": {"rule": {"kind": "int_range", "haslo": 1, "lo": 10, "hashi": 0, "hi": 0}}}},
              "mig_ops": {"conv": [{"op": "copy_old", "col": "s", "old_idx": 0, "conv": "int_to_str"}]}}, True),
            # Nested struct / list-of-struct / map-of-struct rules broken by migrate -> refused by data_check byte-for-byte vs Go 0.2.5!
            ("nested_struct_rule_broken_by_migrate",
             hdr2({"T": [["id", "int"], ["a", "Addr"]]}, types={"Addr": "struct{zip: str}"}) + rowline("T", {"id": 1, "a": {"zip": "12345"}}),
             'struct Addr { zip: str(5..5) }\ntable T { a: Addr }\nmigrate "bad zip" (row: T) { row.a.zip = "bad" }',
             {"type_meta": {"Addr": {"zip": {"rule": {"kind": "str_len", "lo": 5, "hi": 5}}}},
              "mig_ops": {"bad zip": [{"op": "set_nested_str", "col": "a", "field_idx": 0, "val": "bad"}]}}),
            ("nested_list_struct_rule_broken_by_migrate",
             hdr2({"T": [["id", "int"], ["xs", "[Addr]"]]}, types={"Addr": "struct{zip: str}"}) + rowline("T", {"id": 1, "xs": [{"zip": "12345"}]}),
             'struct Addr { zip: str(5..5) }\ntable T { xs: [Addr] }\nmigrate "bad list zip" (row: T) { row.xs[0].zip = "x" }',
             {"type_meta": {"Addr": {"zip": {"rule": {"kind": "str_len", "lo": 5, "hi": 5}}}},
              "mig_ops": {"bad list zip": [{"op": "set_nested_str", "col": "xs", "list_idx": 0, "field_idx": 0, "val": "x"}]}}),
            ("nested_map_struct_rule_broken_by_migrate",
             hdr2({"T": [["id", "int"], ["by", "{str: Addr}"]]}, types={"Addr": "struct{zip: str}"}) + rowline("T", {"id": 1, "by": {"home": {"zip": "12345"}}}),
             'struct Addr { zip: str(5..5) }\ntable T { by: {str: Addr} }\nmigrate "bad map zip" (row: T) { row.by["home"].zip = "x" }',
             {"type_meta": {"Addr": {"zip": {"rule": {"kind": "str_len", "lo": 5, "hi": 5}}}},
              "mig_ops": {"bad map zip": [{"op": "set_nested_str", "col": "by", "map_key": "home", "field_idx": 0, "val": "x"}]}}),
        ]

        for c in cases:
            if len(c) == 4:
                self.compare_case(c[0], c[1], c[2], c[3])
            else:
                self.compare_case(c[0], c[1], c[2], c[3], strip_trace=c[4])

        # 57: Locked data folder refusal (byte-for-byte vs Go 0.2.5)
        go_lock_bin, spec_lock = self.cache.build(wrap_zepto("table T { x: int }"))
        d_lg = tempfile.mkdtemp(prefix="lockg-", dir=self.tmp)
        d_lc = tempfile.mkdtemp(prefix="lockc-", dir=self.tmp)
        fd_g = os.open(d_lg, os.O_RDONLY); fcntl.flock(fd_g, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fd_c = os.open(d_lc, os.O_RDONLY); fcntl.flock(fd_c, fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            rc_g, _, err_g, _ = run_go(go_lock_bin, d_lg)
            rc_c, _, err_c = run_c(self.runner_bin, spec_lock, d_lc, self.tmp, arena=self.arena)
            if rc_g != 1 or rc_c != 1 or norm_stderr(err_g, d_lg) != norm_stderr(err_c, d_lc):
                self.fail("locked_folder", f"rc go={rc_g} c={rc_c}\nGO: {err_g!r}\nC:  {err_c!r}")
            else:
                self.ok()
        finally:
            os.close(fd_g); os.close(fd_c)

        # 58: Check 5th divergence (schema.c:530 !any_reads(mine, to->was))
        self.compare_case(
            "diverge_was_read_without_assign",
            hdr2({"T": [["id", "int"], ["a", "str"]]}) + rowline("T", {"id": 1, "a": "hi"}),
            'table T { b: int was a }\nstruct OldT { a: str }\nmigrate "read only" (row: T, old: OldT) { let _ = old.a }',
            {"mig_ops": {"read only": [{"op": "nop"}]}},
            expect_diverge=lambda rc_go, eg, rc_c, ec, dg, dc: (
                rc_go == 0 and rc_c == 1 and "has no value for the new column `b`" in ec
            ),
        )

    # -----------------------------------------------------------------------
    # Suite 2: Format 0.1 (headerless) edge cases
    # -----------------------------------------------------------------------
    def run_fmt01(self):
        print("--- Suite 2: Format 0.1 edge cases ---")
        cases = [
            ("01_clean_upgrade",
             rowline("T", {"id": 1, "name": "a", "n": 10}) + rowline("T", {"id": 2, "name": "b", "n": 20}),
             "table T { name: str\n n: int }", None),
            ("01_missing_col_refuse",
             rowline("T", {"id": 1, "name": "a"}) + rowline("T", {"id": 2}),
             "table T { name: str }", None),
            ("01_missing_col_default",
             rowline("T", {"id": 1, "name": "a"}) + rowline("T", {"id": 2}),
             'table T { name: str = "anon" }',
             {"col_meta": {"T": {"name": {"def_json": '"anon"'}}}}),
            ("01_missing_col_migrate",
             rowline("T", {"id": 1, "n": 10}) + rowline("T", {"id": 2}),
             'table T { n: int }\nmigrate "fill" (row: T) { if row.n == 0 { row.n = row.id * 5 } }',
             # row 1 has n=10, row 2 gets empty 0 -> test simple set_id_mul on both
             None),
            ("01_unify_int_float_refuse",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": 2.5}),
             "table T { v: int }", None),
            ("01_unify_int_float_ok",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": 2.5}),
             "table T { v: float }", None),
            ("01_unify_int_big_ok",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": 999999999999999999999999}),
             "table T { v: big }", None),
            ("01_unify_int_str_json",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": "hi"}),
             "table T { v: str }", None),
            ("01_unify_null_int_refuse",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": None}),
             "table T { v: int }", None),
            ("01_unify_null_int_opt_ok",
             rowline("T", {"id": 1, "v": 1}) + rowline("T", {"id": 2, "v": None}),
             "table T { v: int? }", None),
            ("01_all_null_extra_col",
             rowline("T", {"id": 1, "v": None}),
             "table T { }", None),
            ("01_all_empty_list_extra_col",
             rowline("T", {"id": 1, "v": []}),
             "table T { }", None),
            ("01_all_empty_list_typed_ok",
             rowline("T", {"id": 1, "v": []}),
             "table T { v: [int] }", None),
            ("01_float_2_0_in_int_col",
             '[["T", {"id": 1, "n": 2.0}]]\n',
             "table T { n: int }", None),
            ("01_inexact_int_in_float_col",
             '[["T", {"id": 1, "v": 9007199254740993}]]\n',
             "table T { v: float }", None),
            ("01_struct_ok_and_extra_misfit",
             rowline("T", {"id": 1, "p": {"x": 1}}) + rowline("T", {"id": 2, "p": {"x": 2, "extra": 3}}),
             "struct Pt { x: int\n y: int = 0 }\ntable T { p: Pt }",
             {"type_meta": {"Pt": {"y": {"def_json": "0"}}}}),
            ("01_struct_default_ok",
             rowline("T", {"id": 1, "p": {"x": 1}}),
             "struct Pt { x: int\n y: int = 7 }\ntable T { p: Pt }",
             {"type_meta": {"Pt": {"y": {"def_json": "7"}}}}),
            ("01_enum_ok_and_misfit",
             rowline("T", {"id": 1, "s": "Dot"}) + rowline("T", {"id": 2, "s": {"Circle": {"r": 1.5}}}),
             "enum Sh { Dot\n Circle(r: float) }\ntable T { s: Sh }", None),
            ("01_dup_key_last_wins_good",
             '[["T", {"id": 1, "n": "bad", "n": 42}]]\n',
             "table T { n: int }", None),
            ("01_dup_key_last_wins_bad",
             '[["T", {"id": 1, "n": 42, "n": "bad"}]]\n',
             "table T { n: int }", None),
            ("01_extra_col_rename_and_migrate",
             rowline("T", {"id": 1, "old_n": 10, "extra": "hi"}),
             'table T { n: int was old_n\n tag: str }\nstruct OldT { extra: str }\nmigrate "mv" (row: T, old: OldT) { row.tag = "k:" + old.extra }',
             {"mig_ops": {"mv": [{"op": "copy_old", "col": "tag", "old_idx": 0, "conv": "str_prefix", "prefix": "k:"}]}}),
            ("01_deleted_only_keeps_last",
             delline("T", 42),
             "table T { n: int = 0 }",
             {"col_meta": {"T": {"n": {"def_json": "0"}}}}),
            ("01_empty_tx_line",
             "[]\n",
             "table T { n: int = 0 }",
             {"col_meta": {"T": {"n": {"def_json": "0"}}}}),
            ("01_json_col",
             rowline("T", {"id": 1, "j": {"a": [1, "x", None, True]}}),
             "table T { j: Json }", None),
            ("01_out_of_order_and_updates",
             rowline("T", {"id": 5, "n": 1}) + rowline("T", {"id": 2, "n": 2}) + rowline("T", {"id": 5, "n": 50}) + delline("T", 2) + rowline("T", {"id": 1, "n": 10}),
             "table T { n: int }", None),
            ("01_id_not_first_and_dup_id",
             '[["T", {"n": 10, "id": "bad", "id": 1}]]\n[["T", {"n": 20, "id": 0}]]\n[["T", {"n": 30, "id": -3}]]\n',
             "table T { n: int }", None),
            ("01_old_struct_default_for_missing_col",
             rowline("T", {"id": 1, "old_x": 5}) + rowline("T", {"id": 2}),
             'table T { y: int }\nstruct OldT { old_x: int = 99 }\nmigrate "m" (row: T, old: OldT) { row.y = old.old_x * 2 }',
             {"old_meta": {"m": {"old_x": {"def_json": "99"}}},
              "mig_ops": {"m": [{"op": "copy_old", "col": "y", "old_idx": 0, "conv": "int_mul", "mul": 2, "add": 0}]}}),
            ("01_float_and_int_for_float_col",
             '[["T", {"id": 1, "v": 1}]]\n[["T", {"id": 2, "v": 2.0}]]\n',
             "table T { v: float }", None),
        ]
        for nm, init, body, extra in cases:
            if nm == "01_missing_col_migrate":
                # Use simple deterministic assignment on both Go and C
                body = 'table T { n: int }\nmigrate "fill" (row: T) { row.n = row.id * 5 }'
                extra = {"mig_ops": {"fill": [{"op": "set_id_mul", "col": "n", "mul": 5, "add": 0}]}}
            self.compare_case(nm, init, body, extra)

    # -----------------------------------------------------------------------
    # Suite 3: Cross-build interop (C <-> Go 0.2.5)
    # -----------------------------------------------------------------------
    def run_interop(self):
        print("--- Suite 3: Cross-build interop (C <-> Go 0.2.5) ---")
        v1_code = wrap_zepto('''
struct Addr { city: str
 zip: str = "00000" }
enum Shape { Dot
 Circle(r: float)
 Pair(int, int) }
table Parent { name: str unique }
table Rich {
    p_id: Parent.id cascade
    i: int
    f: float
    g: big
    b: bool
    s: str
    li: [int]
    lb: [bool]
    si: {int}
    ms: {str: float}
    mi: {int: [str]}
    tu: (int, str)
    oi: int?
    os: str?
    ad: Addr
    sh: Shape
    j: Json
    unique(p_id, i)
}
route POST "/seed" -> str {
    let p1 = Parent.add(name="alpha")
    let p2 = Parent.add(name="beta")
    Rich.add(p_id=p1.id, i=10, f=1.5, g=big("123456789012345678901234567890"), b=true, s="hi \\"u\\" café\\nline", li=[1, 2], lb=[true, false], si={1, 2}, ms={"k": 2.5}, mi={1: ["a", "b"]}, tu=(3, "t"), oi=7, os=none, ad=Addr("NYC", "10001"), sh=Circle(3.5), j=parse_json("{\\"x\\":[1,true,null]}"))
    Rich.add(p_id=p2.id, i=20, f=-0.25, g=big("-999999999999999999999"), b=false, s="plain", li=[], lb=[], si={}, ms={}, mi={}, tu=(0, ""), oi=none, os="yes", ad=Addr("LA"), sh=Pair(4, 5), j=parse_json("null"))
    return "seeded"
}
route GET "/dump" -> str {
    let out = ""
    for p in Parent { out += f"P:{p.id}:{p.name}\\n" }
    for r in Rich { out += f"R:{r.id}:{r.p_id}:{r.i}:{r.f}:{r.g}:{r.b}:{r.s}:{r.oi}:{r.os}:{r.ad.city}:{r.ad.zip}:{to_json(r.j)}\\n" }
    return out
}
''')
        v1_extra = {
            "type_meta": {"Addr": {"zip": {"def_json": '"00000"'}}},
            "col_meta": {"Rich": {"p_id": {"ref": "Parent", "cascade": True}}},
            "uniques": {"Rich": [["p_id", "i"]]},
        }
        v2_code = wrap_zepto('''
struct Addr { city: str
 zip: str = "00000"
 country: str = "US" }
enum Shape { Dot
 Circle(r: float)
 Pair(int, float)
 Empty }
table Group was Parent { title: str unique was name }
table Rich {
    p_id: Group.id cascade
    i: float
    f: float
    g: big
    b: bool
    s: str?
    li: [big]
    lb: [bool]
    si: {float}
    ms: {str: float}
    mi: {int: [str]}
    tu: (float, str?)
    oi: int?
    os: str?
    ad: Addr
    sh: Shape
    j: Json
    tag: str
    unique(p_id, i)
}
migrate "tag rich" (row: Rich) { row.tag = f"r-{row.id}" }
route GET "/dump2" -> str {
    let out = ""
    for g in Group { out += f"G:{g.id}:{g.title}\\n" }
    for r in Rich { out += f"R:{r.id}:{r.p_id}:{r.i}:{r.g}:{r.s}:{r.ad.country}:{r.tag}:{to_json(r.j)}\\n" }
    return out
}
''')
        v2_extra = {
            "type_meta": {"Addr": {"zip": {"def_json": '"00000"'}, "country": {"def_json": '"US"'}}},
            "col_meta": {"Rich": {"p_id": {"ref": "Group", "cascade": True}}},
            "uniques": {"Rich": [["p_id", "i"]]},
            "mig_ops": {"tag rich": [{"op": "set_id_str", "col": "tag", "prefix": "r-"}]},
        }

        go_v1, spec_v1 = self.cache.build(v1_code, v1_extra)
        go_v2, spec_v2 = self.cache.build(v2_code, v2_extra)

        # Path A: Go seeds v1 -> C opens v1 (fast path) -> C appends row -> Go opens v1 (fast path) -> C migrates to v2 -> Go opens v2 & dumps!
        dA = tempfile.mkdtemp(prefix="interopA-", dir=self.tmp)
        rc, _, err, res = run_go(go_v1, dA, post_urls=[("POST", "/seed", None), ("GET", "/dump", None)])
        if rc != 0:
            self.fail("interop_A_go_seed", f"rc={rc} err={err}"); return
        # C opens Go-written file (fast path) and adds a new Parent row
        spec_v1_mut = json.loads(json.dumps(spec_v1))
        spec_v1_mut["after"] = [{"op": "add", "table": "Parent", "json": '{"name": "gamma-from-c"}'}]
        rc, out_c1, err_c1 = run_c(self.runner_bin, spec_v1_mut, dA, self.tmp, arena=self.arena)
        if rc != 0 or err_c1 != "":
            self.fail("interop_A_c_fast_mut", f"rc={rc} err={err_c1}"); return
        # Go reads C-mutated file (fast path)
        rc, _, err, res_g1 = run_go(go_v1, dA, post_urls=[("GET", "/dump", None)])
        if rc != 0 or "P:3:gamma-from-c" not in res_g1[0][1]:
            self.fail("interop_A_go_reads_c", f"rc={rc} err={err} dump={res_g1}"); return

        # Clone dA into dB so we compare C migrating dA vs Go migrating dB!
        dB = tempfile.mkdtemp(prefix="interopB-", dir=self.tmp)
        shutil.copy2(os.path.join(dA, "tables.jsonl"), os.path.join(dB, "tables.jsonl"))
        orig_bytes = open(os.path.join(dA, "tables.jsonl")).read()

        # C migrates dA to v2; Go migrates dB to v2
        rc_c2, _, err_c2 = run_c(self.runner_bin, spec_v2, dA, self.tmp, arena=self.arena)
        rc_g2, _, err_g2, res_g2 = run_go(go_v2, dB, post_urls=[("GET", "/dump2", None)])
        if rc_c2 != 0 or rc_g2 != 0:
            self.fail("interop_migrate_v2", f"c_rc={rc_c2} err={err_c2}\ngo_rc={rc_g2} err={err_g2}"); return
        if norm_stderr(err_c2, dA) != norm_stderr(err_g2, dB):
            self.fail("interop_migrate_v2_stderr", f"C:\n{err_c2}\nGO:\n{err_g2}"); return
        jA = open(os.path.join(dA, "tables.jsonl")).read()
        jB = open(os.path.join(dB, "tables.jsonl")).read()
        if norm_jsonl(jA) != norm_jsonl(jB):
            self.fail("interop_migrate_v2_bytes", f"C-migrated vs Go-migrated tables.jsonl differ!\nC:\n{jA}\nGO:\n{jB}"); return
        # Now Go opens C-migrated dA (fast path) and dumps -> must match dB's dump identically!
        rc_ga, _, err_ga, res_ga = run_go(go_v2, dA, post_urls=[("GET", "/dump2", None)])
        if rc_ga != 0 or err_ga != "" or res_ga[0][1] != res_g2[0][1]:
            self.fail("interop_go_opens_c_v2", f"rc={rc_ga} err={err_ga}\nA={res_ga}\nB={res_g2}"); return
        # And C opens Go-migrated dB (fast path) and dumps -> must match C's dump of dA!
        rc_ca, out_ca, err_ca = run_c(self.runner_bin, spec_v2, dA, self.tmp, arena=self.arena)
        rc_cb, out_cb, err_cb = run_c(self.runner_bin, spec_v2, dB, self.tmp, arena=self.arena)
        if rc_ca != 0 or rc_cb != 0 or err_ca != "" or err_cb != "" or out_ca != out_cb:
            self.fail("interop_c_opens_go_v2", f"ca={rc_ca} cb={rc_cb}\n{out_ca}\nvs\n{out_cb}"); return
        # Check backup in dA matches original
        _, bA, _ = read_dir_state(dA)
        if len(bA) != 1 or list(bA.values())[0] != orig_bytes:
            self.fail("interop_backup", "C backup in dA did not match original!"); return
        self.ok()

        # Path C: Format 0.1 -> C migrates -> Go opens & migrates again -> C opens!
        d01 = tempfile.mkdtemp(prefix="interop01-", dir=self.tmp)
        f01 = (
            rowline("Note", {"id": 1, "body": "hello", "score": 5}) +
            rowline("Note", {"id": 2, "body": "world", "score": 10})
        )
        open(os.path.join(d01, "tables.jsonl"), "w").write(f01)
        n1_code = wrap_zepto('table Note { body: str\n score: float }')
        n2_code = wrap_zepto('table Memo was Note { text: str was body\n score: float\n idx: int }\nmigrate "num" { for i, m in enumerate(Memo) { m.idx = i + 1 } }\nroute GET "/m" -> str { return str(len(Memo)) }')
        go_n1, spec_n1 = self.cache.build(n1_code)
        go_n2, spec_n2 = self.cache.build(n2_code, {"mig_ops": {"num": [{"op": "once_number", "table": "Memo", "col": "idx", "start": 1}]}})

        # C upgrades 0.1 -> format 2
        rc, _, err = run_c(self.runner_bin, spec_n1, d01, self.tmp, arena=self.arena)
        if rc != 0:
            self.fail("interop_01_c_up", f"rc={rc} err={err}"); return
        # Go migrates C's upgraded file to n2
        rc, _, err, res = run_go(go_n2, d01, post_urls=[("GET", "/m", None)])
        if rc != 0 or res[0][1] != "2":
            self.fail("interop_01_go_n2", f"rc={rc} err={err} res={res}"); return
        # C opens Go's migrated file (fast path)
        rc, out, err = run_c(self.runner_bin, spec_n2, d01, self.tmp, arena=self.arena)
        if rc != 0 or err != "" or '"idx": 2' not in out:
            self.fail("interop_01_c_final", f"rc={rc} err={err} out={out}"); return
        self.ok()

    # -----------------------------------------------------------------------
    # Suite 4: Random multi-step schema evolution chains (20 chains x 4 steps = 80 steps)
    # -----------------------------------------------------------------------
    def run_chains(self, nchains=20, seed=42):
        print(f"--- Suite 4: Random multi-step schema evolution chains ({nchains} x 4 steps) ---")
        rng = random.Random(seed)
        steps_run = 0
        for ci in range(nchains):
            # Maintain an abstract schema state and evolve it through 4 valid + occasional invalid steps!
            tname = "Item"
            cols = [
                {"name": "title", "type": "str", "unique": False, "def": None, "was": None},
                {"name": "score", "type": "int", "unique": False, "def": None, "was": None},
                {"name": "tag", "type": "str", "unique": False, "def": None, "was": None},
            ]
            has_aux = rng.choice([True, False])
            aux_name = "Aux"
            enum_variants = ["Low", "Mid"]
            struct_fields = [("k", "int", None)]
            use_enum = rng.choice([True, False])
            use_struct = rng.choice([True, False])
            if use_enum:
                cols.append({"name": "prio", "type": "Prio", "unique": False, "def": None, "was": None})
            if use_struct:
                cols.append({"name": "meta", "type": "Meta", "unique": False, "def": None, "was": None})

            # Build initial file (format 2 or format 0.1!)
            fmt01 = (ci % 4 == 0)
            nrows = rng.randint(3, 8)
            lines = []
            if not fmt01:
                hdr_tables = {tname: [["id", "int"]] + [[c["name"], c["type"]] + (["unique"] if c["unique"] else []) for c in cols]}
                if has_aux:
                    hdr_tables[aux_name] = [["id", "int"], ["v", "int"]]
                htypes = {}
                if use_enum:
                    htypes["Prio"] = "enum{" + ", ".join(enum_variants) + "}"
                if use_struct:
                    htypes["Meta"] = "struct{" + ", ".join(f"{fn}: {ft}" + (" =" if fd is not None else "") for fn, ft, fd in struct_fields) + "}"
                lines.append(hdr2(hdr_tables, types=htypes))
            for rid in range(1, nrows + 1):
                obj = {"id": rid, "title": f"t{ci}_{rid}", "score": rid * 3, "tag": f"g{rid}"}
                if use_enum:
                    obj["prio"] = enum_variants[rid % len(enum_variants)]
                if use_struct:
                    obj["meta"] = {"k": rid}
                lines.append(rowline(tname, obj))
            if has_aux:
                lines.append(rowline(aux_name, {"id": 1, "v": 100}))
                lines.append(rowline(aux_name, {"id": 2, "v": 200}))
            init_data = "".join(lines)

            d_go = tempfile.mkdtemp(prefix=f"ch{ci}_go_", dir=self.tmp)
            d_c = tempfile.mkdtemp(prefix=f"ch{ci}_c_", dir=self.tmp)
            open(os.path.join(d_go, "tables.jsonl"), "w").write(init_data)
            open(os.path.join(d_c, "tables.jsonl"), "w").write(init_data)

            ran_migs = [] # list of (name, zcode, ops) that were declared in earlier steps
            col_seq = 0
            for step in range(4):
                # Clear `was` from prior step (already persisted)
                t_was = None
                for c in cols:
                    c["was"] = None
                stored_cols = {c["name"] for c in cols}
                drops = []
                new_migs = []
                extra_spec = {"col_meta": {}, "type_meta": {}, "mig_ops": {}}
                # Occasionally inject an invalid step (refusal check) and then don't advance state!
                invalid_step = (step == 2 and ci % 3 == 0)

                if invalid_step:
                    # Drop a column without `drop` OR add unfilled column without default
                    saved_cols = json.loads(json.dumps(cols))
                    if rng.choice([True, False]):
                        cols.append({"name": f"req_{step}", "type": "int", "unique": False, "def": None, "was": None})
                    else:
                        cols.pop(0)
                else:
                    saved_cols = None
                    # Apply 1-3 random valid schema transformations!
                    actions = rng.sample(["add_def", "add_opt", "add_mig", "rename_col", "drop_col", "widen", "unique_toggle", "enum_struct", "rename_table", "once_mig", "drop_aux"], k=rng.randint(2, 3))
                    for act in actions:
                        col_seq += 1
                        if act == "add_def":
                            cn = f"d{col_seq}"
                            cols.append({"name": cn, "type": "int", "unique": False, "def": ("42", "42"), "was": None})
                        elif act == "add_opt":
                            cn = f"o{col_seq}"
                            cols.append({"name": cn, "type": "str?", "unique": False, "def": ("none", "null"), "was": None})
                        elif act == "add_mig":
                            cn = f"m{col_seq}"
                            cols.append({"name": cn, "type": "int", "unique": False, "def": None, "was": None})
                            mn = f"fill_{ci}_{step}_{col_seq}"
                            z = f'migrate "{mn}" (row: {{T}}) {{ row.{cn} = row.id * 7 + {step} }}'
                            ops = [{"op": "set_id_mul", "col": cn, "mul": 7, "add": step}]
                            new_migs.append((mn, z, ops))
                        elif act == "rename_col":
                            cands = [c for c in cols if c["name"] in stored_cols and c["was"] is None]
                            if cands:
                                c = rng.choice(cands)
                                oldn = c["name"]
                                newn = f"r{col_seq}"
                                c["was"] = oldn
                                c["name"] = newn
                        elif act == "drop_col":
                            cands = [c for c in cols if c["name"] in stored_cols and c["was"] is None and c["name"] not in ("title", "prio", "meta") and len(cols) > 2]
                            if cands:
                                c = rng.choice(cands)
                                cols.remove(c)
                                drops.append((None, c["name"])) # table name filled below
                        elif act == "widen":
                            for c in cols:
                                if c["name"] in stored_cols and c["type"] == "int" and c["was"] is None:
                                    c["type"] = rng.choice(["float", "big", "int?"])
                                    break
                                elif c["name"] in stored_cols and c["type"] == "str" and c["was"] is None and not c["unique"]:
                                    c["type"] = "str?"
                                    break
                        elif act == "unique_toggle":
                            for c in cols:
                                if c["name"] == "title" and c["type"] == "str":
                                    c["unique"] = not c["unique"]
                                    break
                        elif act == "enum_struct":
                            if use_enum:
                                enum_variants.append(f"V{col_seq}")
                            if use_struct:
                                struct_fields.append((f"f{col_seq}", "str", ('"x"', '"x"')))
                        elif act == "rename_table" and t_was is None:
                            t_was = tname
                            tname = f"Item_{ci}_{step}"
                        elif act == "once_mig" and not ran_migs:
                            cn = f"seq_{col_seq}"
                            cols.append({"name": cn, "type": "int", "unique": False, "def": None, "was": None})
                            mn = f"num_{ci}_{step}_{col_seq}"
                            z = f'migrate "{mn}" {{ for i, r in enumerate({{T}}) {{ r.{cn} = i + 10 }} }}'
                            ops = [{"op": "once_number", "table": None, "col": cn, "start": 10}]
                            new_migs.append((mn, z, ops))
                        elif act == "drop_aux" and has_aux:
                            has_aux = False
                            drops.append((aux_name, None))

                # Render Zepto source + extra_spec
                zlines = []
                if use_enum:
                    zlines.append("enum Prio { " + "\n ".join(enum_variants) + " }")
                if use_struct:
                    fls = []
                    tm = {}
                    for fn, ft, fd in struct_fields:
                        if fd is not None:
                            fls.append(f"{fn}: {ft} = {fd[0]}")
                            tm[fn] = {"def_json": fd[1]}
                        else:
                            fls.append(f"{fn}: {ft}")
                    zlines.append("struct Meta { " + "\n ".join(fls) + " }")
                    if tm:
                        extra_spec["type_meta"]["Meta"] = tm
                if has_aux:
                    zlines.append(f"table {aux_name} {{ v: int }}")
                t_hdr = f"table {tname}" + (f" was {t_was}" if t_was else "") + " {"
                zlines.append(t_hdr)
                cm = {}
                for c in cols:
                    parts = [f"  {c['name']}: {c['type']}"]
                    if c["unique"]:
                        parts.append("unique")
                    if c["was"]:
                        parts.append(f"was {c['was']}")
                    if c["def"] is not None:
                        parts.append(f"= {c['def'][0]}")
                        cm[c["name"]] = {"def_json": c["def"][1]}
                    zlines.append(" ".join(parts))
                zlines.append("}")
                if cm:
                    extra_spec["col_meta"][tname] = cm
                for dt, dc in drops:
                    if dc:
                        zlines.append(f"drop {tname}.{dc}")
                    else:
                        zlines.append(f"drop {dt}")
                # Keep previously-run migrates ONLY if they would still compile (skip if table/col renamed)
                all_migs = new_migs
                for mn, mz, mops in all_migs:
                    zlines.append(mz.replace("{T}", tname))
                    fixed_ops = []
                    for op in mops:
                        op2 = dict(op)
                        if "table" in op2 and op2["table"] is None:
                            op2["table"] = tname
                        fixed_ops.append(op2)
                    extra_spec["mig_ops"][mn] = fixed_ops

                code = wrap_zepto("\n".join(zlines))
                go_bin, spec = self.cache.build(code, extra_spec)
                before_c = open(os.path.join(d_c, "tables.jsonl")).read()
                rc_go, _, err_go, _ = run_go(go_bin, d_go)
                rc_c, _, err_c = run_c(self.runner_bin, spec, d_c, self.tmp, arena=self.arena)
                steps_run += 1
                lbl = f"chain{ci}_step{step}"
                if rc_go != rc_c:
                    self.fail(lbl, f"rc mismatch go={rc_go} c={rc_c}\nCODE:\n{code}\nGO:\n{err_go}\nC:\n{err_c}")
                    break
                if norm_stderr(err_go, d_go) != norm_stderr(err_c, d_c):
                    self.fail(lbl, f"stderr mismatch\nGO:\n{norm_stderr(err_go, d_go)!r}\nC:\n{norm_stderr(err_c, d_c)!r}")
                    break
                jg, bg, _ = read_dir_state(d_go)
                jc, bc, lc = read_dir_state(d_c)
                if lc:
                    self.fail(lbl, f"C leftover tmps: {lc}"); break
                if norm_jsonl(jg) != norm_jsonl(jc):
                    self.fail(lbl, f"tables.jsonl mismatch\nGO:\n{jg}\nC:\n{jc}"); break
                if len(bg) != len(bc):
                    self.fail(lbl, f"backup count mismatch: go={len(bg)} c={len(bc)}"); break
                if rc_c != 0 and jc != before_c:
                    self.fail(lbl, "C modified tables.jsonl on refusal!"); break
                self.ok()
                if invalid_step:
                    cols = saved_cols
                else:
                    # Keep state synced
                    pass
        print(f"  completed {steps_run} random chain steps")

    # -----------------------------------------------------------------------
    # Suite 5: Deterministic kill points + random async SIGKILL crash tests
    # -----------------------------------------------------------------------
    def run_kills(self):
        print("--- Suite 5: Deterministic kill points & random async SIGKILLs ---")
        kill_points = ["planned", "migrating", "half-written", "written", "kept", "renamed"]

        scenarios = [
            ("kill_fmt2_keep",
             hdr2({"A": [["id", "int"], ["x", "int"], ["old", "str"]], "B": [["id", "int"], ["v", "int"]]})
             + "".join(rowline("A", {"id": i, "x": i, "old": f"s{i}"}) for i in range(1, 20))
             + "".join(rowline("B", {"id": i, "v": i * 2}) for i in range(1, 10)),
             'table A { x: float\n s: str }\ntable B { v: float }\nstruct OldA { old: str }\nmigrate "mv" (row: A, old: OldA) { row.s = "m:" + old.old }',
             {"mig_ops": {"mv": [{"op": "copy_old", "col": "s", "old_idx": 0, "conv": "str_prefix", "prefix": "m:"}]}},
             True),
            ("kill_fmt2_nokeep",
             hdr2({"A": [["id", "int"], ["k", "str"]]}) + rowline("A", {"id": 1, "k": "a"}) + rowline("A", {"id": 2, "k": "b"}),
             "table A { k: str unique }", None, False),
            ("kill_fmt01_keep",
             "".join(rowline("A", {"id": i, "x": i}) for i in range(1, 15)),
             'table A { x: float\n y: int }\nmigrate "y" (row: A) { row.y = row.id * 3 }',
             {"mig_ops": {"y": [{"op": "set_id_mul", "col": "y", "mul": 3, "add": 0}]}},
             True),
            ("kill_new_folder",
             None,
             'table A { x: int = 0 }\nmigrate "m" (row: A) { row.x = 1 }',
             {"col_meta": {"A": {"x": {"def_json": "0"}}}, "mig_ops": {"m": [{"op": "nop"}]}},
             False),
        ]

        det_kills = 0
        for sname, init_data, zbody, extra, expect_backup in scenarios:
            go_bin, spec = self.cache.build(wrap_zepto(zbody), extra)
            # Clean reference run with C
            d_ref = tempfile.mkdtemp(prefix="kref-", dir=self.tmp)
            if init_data is not None:
                open(os.path.join(d_ref, "tables.jsonl"), "w").write(init_data)
            rc_ref, _, err_ref = run_c(self.runner_bin, spec, d_ref, self.tmp, arena=self.arena)
            assert rc_ref == 0, f"{sname} clean ref failed: {err_ref}"
            ref_jsonl, _, _ = read_dir_state(d_ref)

            for pt in kill_points:
                d = tempfile.mkdtemp(prefix=f"k_{pt}_", dir=self.tmp)
                if init_data is not None:
                    open(os.path.join(d, "tables.jsonl"), "w").write(init_data)
                # Killed run (may exit 0 if this scenario doesn't hit that kill point, e.g. migrating/kept on new_folder)
                rc_k, _, _ = run_c(self.runner_bin, spec, d, self.tmp, env_extra={"ZEPTO_TEST_KILL": pt}, arena=self.arena)
                det_kills += 1
                # Verify that if a .before-* file already exists after the kill, it is COMPLETE (matches init_data)!
                _, bk_mid, _ = read_dir_state(d)
                for bnm, bval in bk_mid.items():
                    if init_data is not None and bval != init_data:
                        self.fail(f"{sname}_{pt}_torn_backup", f"torn backup {bnm} after kill at {pt}!")
                # Restart cleanly -> MUST succeed and match ref_jsonl!
                rc_r, _, err_r = run_c(self.runner_bin, spec, d, self.tmp, arena=self.arena)
                if rc_r != 0:
                    self.fail(f"{sname}_{pt}_recover", f"recovery failed rc={rc_r} err={err_r}"); continue
                j_r, bk_r, left_r = read_dir_state(d)
                if left_r:
                    self.fail(f"{sname}_{pt}_leftover", f"leftovers after recovery: {left_r}"); continue
                if norm_jsonl(j_r) != norm_jsonl(ref_jsonl):
                    self.fail(f"{sname}_{pt}_data", f"data mismatch after recovery at {pt}"); continue
                if expect_backup:
                    if len(bk_r) != 1 or list(bk_r.values())[0] != init_data:
                        self.fail(f"{sname}_{pt}_backup", f"expected 1 exact backup, got {len(bk_r)}"); continue
                else:
                    if len(bk_r) != 0:
                        self.fail(f"{sname}_{pt}_nobackup", f"unexpected backup {list(bk_r.keys())}"); continue
                self.ok()

        # Random async SIGKILLs during 30,000-row rewrites & .before-* copies (if test_scale provided)
        rand_kills = 0
        if self.scale_bin and os.path.exists(self.scale_bin):
            n_rand = 40
            nrows = 30000
            d_src = tempfile.mkdtemp(prefix="rksrc-", dir=self.tmp)
            subprocess.run([self.scale_bin, "gen", d_src, str(nrows)], check=True)
            orig_bytes = open(os.path.join(d_src, "tables.jsonl"), "rb").read()
            # Measure normal migration duration to calibrate kill window
            d_cal = tempfile.mkdtemp(prefix="rkcal-", dir=self.tmp)
            shutil.copy2(os.path.join(d_src, "tables.jsonl"), os.path.join(d_cal, "tables.jsonl"))
            t0 = time.time()
            r_cal = subprocess.run([self.scale_bin, "migrate", d_cal, str(nrows)], capture_output=True, text=True, check=True)
            dur = max(0.02, time.time() - t0)
            m_chk = re.search(r"checksum=([0-9a-f]+)", r_cal.stdout)
            want_chk = m_chk.group(1)

            rng = random.Random(12345)
            killed_mid = 0
            for k in range(n_rand):
                dk = tempfile.mkdtemp(prefix=f"rk_{k}_", dir=self.tmp)
                shutil.copy2(os.path.join(d_src, "tables.jsonl"), os.path.join(dk, "tables.jsonl"))
                p = subprocess.Popen([self.scale_bin, "migrate", dk, str(nrows)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                delay = rng.uniform(0.0, dur * 1.05)
                time.sleep(delay)
                if p.poll() is None:
                    p.send_signal(signal.SIGKILL)
                    killed_mid += 1
                p.wait(timeout=10)
                rand_kills += 1
                # Any .before-* already present must be COMPLETE!
                for nm in os.listdir(dk):
                    if nm.startswith("tables.jsonl.before-"):
                        if open(os.path.join(dk, nm), "rb").read() != orig_bytes:
                            self.fail(f"rand_kill_{k}_torn_bak", f"torn backup {nm}!"); break
                # Recover!
                r_rec = subprocess.run([self.scale_bin, "migrate", dk, str(nrows)], capture_output=True, text=True)
                if r_rec.returncode != 0 or f"checksum={want_chk}" not in r_rec.stdout:
                    self.fail(f"rand_kill_{k}_recover", f"rc={r_rec.returncode} out={r_rec.stdout} err={r_rec.stderr}"); shutil.rmtree(dk); continue
                # Verify exact 1 backup matching original & no leftover tmps
                nms = os.listdir(dk)
                baks = [nm for nm in nms if nm.startswith("tables.jsonl.before-")]
                tmps = [nm for nm in nms if nm.endswith(".new") or nm.endswith(".keep")]
                if len(baks) != 1 or open(os.path.join(dk, baks[0]), "rb").read() != orig_bytes or tmps:
                    self.fail(f"rand_kill_{k}_state", f"baks={baks} tmps={tmps}"); shutil.rmtree(dk); continue
                shutil.rmtree(dk)
                self.ok()
            print(f"  kills: {det_kills} deterministic + {rand_kills} random ({killed_mid} killed mid-flight, dur={dur:.3f}s)")
        else:
            print(f"  kills: {det_kills} deterministic")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--zepto", required=True)
    ap.add_argument("--runner", required=True)
    ap.add_argument("--scale", default="")
    ap.add_argument("--suite", default="all", choices=["all", "refusals", "fmt01", "interop", "chains", "kills"])
    ap.add_argument("--arena", action="store_true")
    ap.add_argument("--chains", type=int, default=20)
    args = ap.parse_args()

    r = Runner(args.zepto, args.runner, args.scale, arena=args.arena)
    try:
        if args.suite in ("all", "refusals"): r.run_refusals()
        if args.suite in ("all", "fmt01"): r.run_fmt01()
        if args.suite in ("all", "interop"): r.run_interop()
        if args.suite in ("all", "chains"): r.run_chains(nchains=args.chains)
        if args.suite in ("all", "kills"): r.run_kills()
    finally:
        r.cleanup()

    print(f"test_vs_go ({args.suite}{', arena' if args.arena else ''}): {r.passed} passed, {r.failed} failed")
    sys.exit(1 if r.failed else 0)


if __name__ == "__main__":
    main()
