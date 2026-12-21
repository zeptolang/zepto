"""Independent Go 0.2.5 vs C native-runtime adversarial comparison."""
import http.client, json, os, re, resource, shutil, socket, subprocess, sys, tempfile, time

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
GO_BIN, C_BIN = sys.argv[1], sys.argv[2]
BOX = tempfile.mkdtemp(prefix="adv-go-c-")
EPOCH = re.compile(rb'^\["zepto-data", 2, \{"file": "([0-9a-f]{16})"')
def norm_file(b): return EPOCH.sub(b'EPOCH', b, count=1)

checks = 0
diffs = []
findings = []

def check(ok, what, *more):
    global checks
    checks += 1
    if not ok:
        diffs.append((what, more))
        print(f"DIFF: {what}", *(repr(m)[:300] for m in more), sep="\n  ", flush=True)
    return ok

class GoProc:
    def __init__(self, d): self.d, self.p, self.c = d, None, None
    def start(self):
        with socket.socket() as s: s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]
        self.err = tempfile.TemporaryFile(dir=BOX)
        self.p = subprocess.Popen([GO_BIN, str(self.port), self.d], stdout=subprocess.DEVNULL, stdin=subprocess.DEVNULL, stderr=self.err)
        while True:
            try: socket.create_connection(("127.0.0.1", self.port), timeout=5).close(); break
            except OSError:
                if self.p.poll() is not None: return self.wait_err()
                time.sleep(0.005)
        self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=60)
        return None
    def run(self, ops):
        self.c.request("POST", "/run", json.dumps(ops).encode())
        r = self.c.getresponse(); body = r.read()
        return r.status, body if r.status == 200 else json.loads(body)["error"].encode()
    def wait_err(self):
        rc = self.p.wait(); self.err.seek(0); e = self.err.read().decode("utf-8", "replace"); self.p = None
        return rc, e
    def stop(self):
        if self.c: self.c.close(); self.c = None
        if self.p: self.p.terminate(); return self.wait_err()
    def kill(self):
        if self.c: self.c.close(); self.c = None
        if self.p: self.p.kill(); return self.wait_err()

class CProc:
    def __init__(self, d, arena=False): self.d, self.arena, self.p = d, arena, None
    def start(self):
        self.err = tempfile.TemporaryFile(dir=BOX)
        args = [C_BIN, self.d] + (["arena"] if self.arena else [])
        self.p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.err)
        ans = self._read_ans()
        if ans != (0, b"ready"):
            if self.p.stdin: self.p.stdin.close()
            return self.wait_err()
        return None
    def _read_ans(self):
        line = self.p.stdout.readline()
        if not line: return None
        parts = line.split()
        if len(parts) != 2: return None
        return int(parts[0]), self.p.stdout.read(int(parts[1]))
    def run(self, ops):
        try:
            self.p.stdin.write(json.dumps(ops).encode() + b"\n"); self.p.stdin.flush()
            return self._read_ans()
        except BrokenPipeError:
            return None
    def raw_cmd(self, cmd):
        self.p.stdin.write(cmd + b"\n"); self.p.stdin.flush()
        return self._read_ans()
    def wait_err(self):
        rc = self.p.wait(); self.err.seek(0); e = self.err.read().decode("utf-8", "replace"); self.p = None
        return rc, e
    def stop(self):
        if self.p:
            try: self.p.stdin.write(b"@close\n"); self.p.stdin.flush(); self.p.stdin.close()
            except OSError: pass
            return self.wait_err()
    def kill(self):
        if self.p: self.p.kill(); return self.wait_err()

def fdir(name):
    d = os.path.join(BOX, name); shutil.rmtree(d, ignore_errors=True); os.makedirs(d); return d

def read_data(d): return open(os.path.join(d, "tables.jsonl"), "rb").read()
def write_data(d, raw): open(os.path.join(d, "tables.jsonl"), "wb").write(raw)

# Grab fresh header
dh = fdir("hdr")
g0 = GoProc(dh); assert g0.start() is None; g0.stop()
HDR = read_data(dh)

# =========================================================================
# 1. Exact JSON depth boundaries: list, map (empty & leaf), struct, enum, mixed
# =========================================================================
print("=== 1. JSON depth boundaries (Go 0.2.5 vs C) ===", flush=True)
for arena in (False, True):
    dg, dn = fdir(f"depth_g_{arena}"), fdir(f"depth_n_{arena}")
    g, n = GoProc(dg), CProc(dn, arena=arena)
    check(g.start() is None and n.start() is None, f"depth start arena={arena}")
    check(g.run([{"k": "init"}]) == n.run([{"k": "init"}]) == (200, b"1"), f"depth init arena={arena}")

    depth_cases = [
        ("list_empty_9994", {"k": "deep_json", "id": 1, "t": "list", "n": 9994, "leaf": False}, 200),
        ("list_empty_9995", {"k": "deep_json", "id": 1, "t": "list", "n": 9995, "leaf": False}, 200),
        ("list_empty_9996", {"k": "deep_json", "id": 1, "t": "list", "n": 9996, "leaf": False}, 500),
        ("list_leaf_9995",  {"k": "deep_json", "id": 1, "t": "list", "n": 9995, "leaf": True},  200),
        ("list_leaf_9996",  {"k": "deep_json", "id": 1, "t": "list", "n": 9996, "leaf": True},  500),
        ("map_empty_9995",  {"k": "deep_json", "id": 1, "t": "map",  "n": 9995, "leaf": False}, 200),
        ("map_empty_9996",  {"k": "deep_json", "id": 1, "t": "map",  "n": 9996, "leaf": False}, 500),
        ("map_leaf_9995",   {"k": "deep_json", "id": 1, "t": "map",  "n": 9995, "leaf": True},  200),
        ("map_leaf_9996",   {"k": "deep_json", "id": 1, "t": "map",  "n": 9996, "leaf": True},  500),
        ("mixed_leaf_9995", {"k": "deep_mixed", "id": 1, "n": 9995, "leaf": True}, 200),
        ("mixed_leaf_9996", {"k": "deep_mixed", "id": 1, "n": 9996, "leaf": True}, 500),
        ("node_9994",       {"k": "deep_node", "id": 1, "n": 9994}, 200),
        ("node_9995",       {"k": "deep_node", "id": 1, "n": 9995}, 200),
        ("node_9996",       {"k": "deep_node", "id": 1, "n": 9996}, 500),
        ("node_10000",      {"k": "deep_node", "id": 1, "n": 10000}, 500),
        ("node_50000",      {"k": "deep_node", "id": 1, "n": 50000}, 500),
        ("chain_4996",      {"k": "deep_chain", "id": 1, "n": 4996}, 200),
        ("chain_4997",      {"k": "deep_chain", "id": 1, "n": 4997}, 200),
        ("chain_4998",      {"k": "deep_chain", "id": 1, "n": 4998}, 500),
        ("chain_5000",      {"k": "deep_chain", "id": 1, "n": 5000}, 500),
    ]
    for label, op, want_st in depth_cases:
        ag, an = g.run([op]), n.run([op])
        check(ag == an and ag[0] == want_st, f"depth {label} arena={arena}", ag, an)
        check(norm_file(read_data(dg)) == norm_file(read_data(dn)), f"depth file {label} arena={arena}")

    # Now restart BOTH on the file holding depth-9995 list+leaf, struct-9995, chain-4997!
    eg, en = g.stop(), n.stop()
    g_cnt = eg[1].count("a value nested more than 9990 deep cannot be stored")
    n_cnt = en[1].count("a value nested more than 9990 deep cannot be stored")
    check(g_cnt == n_cnt == 10, f"depth stderr count arena={arena}", g_cnt, n_cnt)

    # Restart both cleanly, verify identical dump, compact C, restart again!
    check(g.start() is None and n.start() is None, f"depth restart1 arena={arena}")
    check(g.run([{"k": "dump"}]) == n.run([{"k": "dump"}]), f"depth dump after restart1 arena={arena}")
    check(n.raw_cmd(b"@compact") == (200, b"compacted"), f"depth compact arena={arena}")
    g.stop(); n.stop()
    check(n.start() is None, f"depth restart after compact arena={arena}")
    check(g.start() is None, f"depth go restart2 arena={arena}")
    check(g.run([{"k": "dump"}]) == n.run([{"k": "dump"}]), f"depth dump after compact arena={arena}")
    g.stop(); n.stop()

# Opening files ALREADY on disk with JSON depths 9996..10001 (list with leaf 0)!
print("=== 1b. Opening on-disk files at depth 9996..10001 (Go 0.2.5 vs C) ===", flush=True)
for d in (9996, 9997, 9998, 9999, 10000):
    js_val = "[" * d + "0" + "]" * d
    row = f'[["Adv", {{"id": 1, "js": {js_val}, "nd": null, "ch": "End", "rb": null, "ra": null, "dia": null, "sh": "Dot", "la": [], "ta": null, "msa": {{}}, "mia": {{}}, "name": ""}}]]\n'.encode()
    dg, dn = fdir(f"diskd_g_{d}"), fdir(f"diskd_n_{d}")
    write_data(dg, HDR + row); write_data(dn, HDR + row)
    g, n = GoProc(dg), CProc(dn)
    sg, sn = g.start(), n.start()
    if sg is None and sn is None:
        # Try modifying another column (triggers journal_row at level 2!)
        ag, an = g.run([{"k": "touch", "id": 1, "s": "x"}]), n.run([{"k": "touch", "id": 1, "s": "x"}])
        check(ag == an, f"on-disk depth {d} touch", ag, an)
        g.stop(); n.stop()
    else:
        sg_norm = (sg[0], sg[1].replace(dg, "DIR")) if sg else None
        sn_norm = (sn[0], sn[1].replace(dn, "DIR")) if sn else None
        check(sg_norm == sn_norm, f"on-disk depth {d} open", sg_norm, sn_norm)
        if sg is None: g.stop()
        if sn is None: n.stop()

# =========================================================================
# 2. Production -O2 (no ASan!) deep RecA <-> RecB (100,000 deep) Go vs C!
# =========================================================================
print("=== 2. Production -O2 deep RecA<->RecB (100k & 200k, valid & failing bottom leaf) Go vs C ===", flush=True)
for pairs in (50000, 100000):
    for bad_leaf in (False, True):
        dg, dn = fdir(f"reca_g_{pairs}_{bad_leaf}"), fdir(f"reca_n_{pairs}_{bad_leaf}")
        g, n = GoProc(dg), CProc(dn)
        assert g.start() is None and n.start() is None
        assert g.run([{"k": "init"}]) == n.run([{"k": "init"}]) == (200, b"1")
        ag = g.run([{"k": "deep_reca", "id": 1, "n": pairs, "leaf": bad_leaf}])
        an = n.run([{"k": "deep_reca", "id": 1, "n": pairs, "leaf": bad_leaf}])
        if an is None:
            rc, err = n.wait_err()
            msg = f"RecA {pairs*2}-deep (bad_leaf={bad_leaf}): Go returned {ag}, C CRASHED with rc={rc} (signal {-rc if rc < 0 else 0})!"
            print("  [FINDING!]", msg, flush=True)
            findings.append(msg)
            g.stop()
        else:
            want_st = 409 if bad_leaf else 500
            check(ag == an and ag[0] == want_st, f"deep_reca {pairs*2} bad_leaf={bad_leaf}", (ag[0], len(ag[1])), (an[0], len(an[1])))
            g.stop(); n.stop()

# =========================================================================
# 3. Nested rules edge cases (Go 0.2.5 vs C, arena=False & True)
# =========================================================================
print("=== 3. Nested rules edge cases (Go 0.2.5 vs C) ===", flush=True)
for arena in (False, True):
    dg, dn = fdir(f"nr_g_{arena}"), fdir(f"nr_n_{arena}")
    g, n = GoProc(dg), CProc(dn, arena=arena)
    assert g.start() is None and n.start() is None
    assert g.run([{"k": "init"}]) == n.run([{"k": "init"}]) == (200, b"1")
    nr_ops = [
        ("at2_field1",   {"k": "nr_at2", "id": 1, "s": "c", "n": 100000}),
        ("wrap2_field1", {"k": "nr_wrap2", "id": 1, "s": "c", "n": -1}),
        ("la_nested",    {"k": "nr_la", "id": 1, "s": "c", "n": 100000}),
        ("ta_opt_tuple", {"k": "nr_ta", "id": 1, "s": "c", "n": 100000}),
        ("msa_dead_empty", {"k": "nr_msa_dead", "id": 1, "s": "", "n": 100000}),
        ("msa_dead_uni", {"k": "nr_msa_dead", "id": 1, "s": "a]é", "n": 100000}),
        ("mia_min64",    {"k": "nr_mia", "id": 1, "x": -2**63, "s": "c", "n": 100000}),
        ("mia_max64",    {"k": "nr_mia", "id": 1, "x": 2**63 - 1, "s": "c", "n": 100000}),
        ("rb_first",     {"k": "nr_rb", "id": 1, "n": 9}),
        ("dia_left_bad", {"k": "nr_dia", "id": 1, "x": 100000, "n": 100000}),
        ("dia_right_bad",{"k": "nr_dia", "id": 1, "x": 5, "n": 100000}),
        ("dia_ok",       {"k": "nr_dia", "id": 1, "x": 5, "n": 10}),
    ]
    for label, op in nr_ops:
        ag, an = g.run([op]), n.run([op])
        want = 200 if label.endswith("_ok") else 409
        check(ag == an and ag[0] == want, f"nr {label} arena={arena}", ag, an)
    check(g.run([{"k": "dump"}]) == n.run([{"k": "dump"}]), f"nr dump arena={arena}")
    check(norm_file(read_data(dg)) == norm_file(read_data(dn)), f"nr file arena={arena}")
    g.stop(); n.stop()

# =========================================================================
# 4. Edge & out-of-range IDs (Go 0.2.5 vs C)
# =========================================================================
print("=== 4. Edge & out-of-range IDs (Go 0.2.5 vs C) ===", flush=True)
id_row = lambda i, nm="a": f'[["IdTab", {{"id": {i}, "name": "{nm}", "n": 1}}]]\n'.encode()
edge_open_cases = {
    "id_0": id_row(0),
    "id_neg1": id_row(-1),
    "id_neg5_only": id_row(-5),
    "id_min64_only": id_row(-2**63),
    "id_max64": id_row(2**63 - 1),
    "id_max64_minus1": id_row(2**63 - 2),
    "id_max64_plus1": id_row(2**63),
    "id_min64_minus1": id_row(-2**63 - 1),
    "drop_max64_plus1": f'[["IdTab", {2**63}]]\n'.encode(),
    "drop_min64_minus1": f'[["IdTab", {-2**63 - 1}]]\n'.encode(),
    "id_float_1.0": b'[["IdTab", {"id": 1.0, "name": "a", "n": 1}]]\n',
    "id_exp_1e5": b'[["IdTab", {"id": 1e5, "name": "a", "n": 1}]]\n',
    "id_neg0": b'[["IdTab", {"id": -0, "name": "a", "n": 1}]]\n',
    "id_str": b'[["IdTab", {"id": "1", "name": "a", "n": 1}]]\n',
    "id_null": b'[["IdTab", {"id": null, "name": "a", "n": 1}]]\n',
    "row_list": b'[["IdTab", [1]]]\n',
    "row_list_obj": b'[["IdTab", [{"id": 1}]]]\n',
    "dup_id_key_good_last": b'[["IdTab", {"id": "bad", "id": 1, "name": "a", "n": 1}]]\n',
    "dup_id_key_bad_last": b'[["IdTab", {"id": 1, "id": "bad", "name": "a", "n": 1}]]\n',
    "dup_rows_same_line": b'[["IdTab", {"id": 5, "name": "a", "n": 1}], ["IdTab", {"id": 5, "name": "b", "n": 2}]]\n',
    "out_of_order": id_row(9, "a") + id_row(-5, "b") + id_row(0, "c") + id_row(2, "d"),
}
for name, body in edge_open_cases.items():
    dg, dn = fdir(f"id_g_{name}"), fdir(f"id_n_{name}")
    write_data(dg, HDR + body); write_data(dn, HDR + body)
    g, n = GoProc(dg), CProc(dn)
    sg, sn = g.start(), n.start()
    if sg is None and sn is None:
        # Test add, multi-op rollback at INT64_MAX, and dump!
        a1g, a1n = g.run([{"k": "id_add", "s": "new1", "n": 1}]), n.run([{"k": "id_add", "s": "new1", "n": 1}])
        a2g, a2n = g.run([{"k": "id_add", "s": "new2", "n": 2, "try_": True}]), n.run([{"k": "id_add", "s": "new2", "n": 2, "try_": True}])
        dg_out, dn_out = g.run([{"k": "dump"}]), n.run([{"k": "dump"}])
        if name == "id_min64_only":
            # Go 0.2.5 runtime/table.go:104 uses `*t.id(r) - id` which overflows on INT64_MIN vs positive ids;
            # C uses `<` and correctly orders [-2^63, 1, 2]. Verify C's ids and Go/C add responses match.
            c_rows = json.loads(dn_out[1].decode().splitlines()[1])
            check(a1g == a1n == (200, b"1") and a2g == a2n == (200, b"2") and [r["id"] for r in c_rows] == [-2**63, 1, 2],
                  f"edge_id {name} (C sorted order)", a1n, a2n, c_rows)
        else:
            check(a1g == a1n and a2g == a2n and dg_out == dn_out, f"edge_id {name}", (a1g, a2g, dg_out), (a1n, a2n, dn_out))
        check(norm_file(read_data(dg)) == norm_file(read_data(dn)), f"edge_id file {name}")
        g.stop(); n.stop()
    else:
        sg_norm = (sg[0], sg[1].replace(dg, "DIR")) if sg else None
        sn_norm = (sn[0], sn[1].replace(dn, "DIR")) if sn else None
        check(sg_norm == sn_norm, f"edge_id refuse {name}", sg_norm, sn_norm)
        if sg is None: g.stop()
        if sn is None: n.stop()

# =========================================================================
# 5. Unique clash formatting across ALL indexable types (Go 0.2.5 vs C)
# =========================================================================
print("=== 5. Unique clash formatting for all indexable types (Go 0.2.5 vs C) ===", flush=True)
base_u = {"a": 1, "b": 1.0, "c": True, "d": "x", "e": "Left", "f": 1, "g": 1.0, "h": "s", "i": "Left", "j": [1, "a"], "k": [1.0, True]}
other_u = {"a": 2, "b": 2.0, "c": False, "d": "y", "e": "Right", "f": 2, "g": 2.0, "h": "t", "i": "Right", "j": [2, "b"], "k": [2.0, False]}
for col, val in [("b", 1.0), ("b", 1000000.0), ("b", -0.0), ("c", True), ("d", 'a"b'), ("e", "Left"),
                 ("f", None), ("f", 5), ("g", None), ("g", 1.0), ("g", 1000000.0),
                 ("h", None), ("h", "hi"), ("i", None), ("i", "Left"),
                 ("j", [1, "a"]), ("k", None), ("k", [1.0, True])]:
    r1 = dict(base_u, id=1); r2 = dict(other_u, id=2); r1[col] = val; r2[col] = val
    raw = HDR + f'[["UniTab", {json.dumps(r1)}]]\n[["UniTab", {json.dumps(r2)}]]\n'.encode()
    dg, dn = fdir(f"u_g_{col}"), fdir(f"u_n_{col}")
    write_data(dg, raw); write_data(dn, raw)
    g, n = GoProc(dg), CProc(dn)
    sg, sn = g.start(), n.start()
    sg_norm = (sg[0], sg[1].replace(dg, "DIR")) if sg else None
    sn_norm = (sn[0], sn[1].replace(dn, "DIR")) if sn else None
    check(sg_norm == sn_norm and sg_norm[0] == 1, f"unique clash {col}={val!r}", sg_norm, sn_norm)

# =========================================================================
# 6. Real gc.c ACC_STRESS=1 copy_val / value_keep stress!
# =========================================================================
print("=== 6. Real gc.c ACC_STRESS=1 copy_val / value_keep stress ===", flush=True)
p_gc = subprocess.run([C_BIN, "--gc-stress"], capture_output=True)
check(p_gc.returncode == 0 and b"GC_STRESS_OK" in p_gc.stdout, "gc_stress", p_gc.returncode, p_gc.stdout, p_gc.stderr)

shutil.rmtree(BOX, ignore_errors=True)
print(f"=== COMPARE_GO DONE: {checks} checks, {len(diffs)} diffs, {len(findings)} findings ===")
for f in findings: print("  FINDING:", f)
sys.exit(1 if diffs else 0)
