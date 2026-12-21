"""Independent Go 0.2.5 vs C native-runtime adversarial comparison."""
import http.client, json, os, re, resource, shutil, socket, subprocess, sys, tempfile, time

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
GO_BIN, C_BIN = sys.argv[1], sys.argv[2]
BOX = tempfile.mkdtemp(prefix="adv-go-c-")
EPOCH = re.compile(rb'^\["zepto-data", 2, \{"file": "([0-9a-f]{16})"')
def norm_file(b): return EPOCH.sub(b'EPOCH', b, count=1)

checks = 0
diffs = []
known_diffs = []
findings = []

def check(ok, what, *more):
    global checks
    checks += 1
    if not ok:
        diffs.append((what, more))
        print(f"DIFF: {what}", *(repr(m)[:300] for m in more), sep="\n  ", flush=True)
    return ok

def is_known_enum_clone_diff(g_dump, c_dump, g_file, c_file, *, row_id, city, want_zip, go_leaked_zip, expect_file_diff):
    """Exact narrow recognizer for Go 0.2.6 zepto/web.go:1061 (`clone` omits `kEnum`).

    Matches ONLY when:
      1. C preserved the exact isolated payload {"Wrap2": [7, {"city": city, "zip": want_zip}]}.
      2. Go leaked the exact post-store/readout mutation {"Wrap2": [7, {"city": city, "zip": go_leaked_zip}]}
         into Adv row `row_id`'s `sh` column (with go_leaked_zip != want_zip).
      3. Every other table, row, and column in the dump is identical between Go and C.
      4. The normalized tables.jsonl files either match byte-for-byte (when expect_file_diff is False,
         e.g. rolled-back tx) or differ ONLY on that single row's `sh.Wrap2` payload on its written
         journal record(s), with every other line and field identical.
    """
    if want_zip == go_leaked_zip:
        return False
    if g_dump[0] != 200 or c_dump[0] != 200 or g_dump[1] == c_dump[1]:
        return False
    g_lines = g_dump[1].decode("utf-8", "strict").split("\n")
    c_lines = c_dump[1].decode("utf-8", "strict").split("\n")
    if len(g_lines) != 3 or len(c_lines) != 3:
        return False
    if g_lines[1:] != c_lines[1:]:
        return False
    try:
        g_adv = json.loads(g_lines[0])
        c_adv = json.loads(c_lines[0])
    except ValueError:
        return False
    if len(g_adv) != len(c_adv):
        return False
    want_sh = {"Wrap2": [7, {"city": city, "zip": want_zip}]}
    leaked_sh = {"Wrap2": [7, {"city": city, "zip": go_leaked_zip}]}
    matched_row = False
    for gr, cr in zip(g_adv, c_adv):
        if gr.get("id") != cr.get("id"):
            return False
        if cr.get("id") == row_id:
            if cr.get("sh") != want_sh or gr.get("sh") != leaked_sh:
                return False
            gr_fixed = dict(gr, sh=want_sh)
            if gr_fixed != cr:
                return False
            matched_row = True
        elif gr != cr:
            return False
    if not matched_row:
        return False
    gf_norm = norm_file(g_file)
    cf_norm = norm_file(c_file)
    if not expect_file_diff:
        return gf_norm == cf_norm
    if gf_norm == cf_norm:
        return False
    gf_lines = gf_norm.split(b"\n")
    cf_lines = cf_norm.split(b"\n")
    if len(gf_lines) != len(cf_lines):
        return False
    changed_file_lines = 0
    for gl, cl in zip(gf_lines, cf_lines):
        if gl == cl:
            continue
        try:
            g_rec = json.loads(gl.decode("utf-8", "strict"))
            c_rec = json.loads(cl.decode("utf-8", "strict"))
        except ValueError:
            return False
        if not (isinstance(g_rec, list) and isinstance(c_rec, list) and len(g_rec) == len(c_rec)):
            return False
        line_changed = False
        for ge, ce in zip(g_rec, c_rec):
            if ge == ce:
                continue
            if not (isinstance(ge, list) and isinstance(ce, list) and len(ge) == 2 and len(ce) == 2):
                return False
            if ge[0] != "Adv" or ce[0] != "Adv" or not isinstance(ge[1], dict) or not isinstance(ce[1], dict):
                return False
            if ce[1].get("id") != row_id or ge[1].get("id") != row_id:
                return False
            if ce[1].get("sh") != want_sh or ge[1].get("sh") != leaked_sh:
                return False
            if dict(ge[1], sh=want_sh) != ce[1]:
                return False
            line_changed = True
        if not line_changed:
            return False
        changed_file_lines += 1
    return changed_file_lines == 1

def self_test_enum_clone_recognizer(g_dump, c_dump, g_file, c_file, *, row_id, city, want_zip, go_leaked_zip):
    """Negative self-tests proving non-matching or broader diffs are NOT swallowed."""
    kw = dict(row_id=row_id, city=city, want_zip=want_zip, go_leaked_zip=go_leaked_zip)
    # 0. Sanity: real diff matches
    check(is_known_enum_clone_diff(g_dump, c_dump, g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer self-test positive")
    # 1. Identical Go & C (no diff) must NOT be classified as a known diff
    check(not is_known_enum_clone_diff(c_dump, c_dump, c_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects identical outputs")
    # 2. C also mutated to go_leaked_zip must NOT pass
    check(not is_known_enum_clone_diff(g_dump, g_dump, g_file, g_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects mutated C")
    # 3. C having a wrong zip (want_zip + 1) must NOT pass
    bad_c_dump = (200, c_dump[1].replace(f'"zip": {want_zip}'.encode(), f'"zip": {want_zip + 1}'.encode(), 1))
    check(not is_known_enum_clone_diff(g_dump, bad_c_dump, g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects wrong C zip")
    # 4. Go leaking a DIFFERENT unexpected zip must NOT pass
    bad_g_dump = (200, g_dump[1].replace(f'"zip": {go_leaked_zip}'.encode(), f'"zip": {go_leaked_zip + 1}'.encode(), 1))
    check(not is_known_enum_clone_diff(bad_g_dump, c_dump, g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects unexpected Go zip")
    # 5. Unrelated column (`name`) differing must NOT pass
    bad_name_dump = (200, g_dump[1].replace(b'"name": ""', b'"name": "extra"', 1))
    check(not is_known_enum_clone_diff(bad_name_dump, c_dump, g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects unrelated column diff")
    # 6. Wrong row_id specified must NOT pass
    check(not is_known_enum_clone_diff(g_dump, c_dump, g_file, c_file, row_id=row_id + 99, city=city,
                                       want_zip=want_zip, go_leaked_zip=go_leaked_zip, expect_file_diff=True),
          "enum_clone recognizer rejects wrong row_id")
    # 7. City field differing instead of zip must NOT pass
    bad_city_dump = (200, g_dump[1].replace(f'"city": "{city}"'.encode(), b'"city": "other"', 1))
    check(not is_known_enum_clone_diff(bad_city_dump, c_dump, g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects city diff")
    # 8. File diff when expect_file_diff=False must NOT pass
    check(not is_known_enum_clone_diff(g_dump, c_dump, g_file, c_file, expect_file_diff=False, **kw),
          "enum_clone recognizer rejects unexpected file diff")
    # 9. Extra unrelated byte diff in tables.jsonl must NOT pass
    bad_g_file = g_file.replace(b'"name": ""', b'"name": "x"', 1)
    check(not is_known_enum_clone_diff(g_dump, c_dump, bad_g_file, c_file, expect_file_diff=True, **kw),
          "enum_clone recognizer rejects unrelated journal diff")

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

# =========================================================================
# 7. Known Go 0.2.6 diff: zepto/web.go:1061 `clone` omits `kEnum` (C table.c isolates & rolls back)
# =========================================================================
print("=== 7. kEnum mutable-payload isolation & rollback (Go 0.2.6 web.go:1061 vs C table.c) ===", flush=True)
did_self_test = False
for arena in (False, True):
    # 7a. Control (list of struct: both Go & C isolate), enum_add_mut, enum_set_mut
    dg, dn = fdir(f"enum_g_{arena}"), fdir(f"enum_n_{arena}")
    g, n = GoProc(dg), CProc(dn, arena=arena)
    check(g.start() is None and n.start() is None, f"enum_clone start arena={arena}")

    # Control: struct inside list — both Go and C clone properly and MUST match identically
    ag = g.run([{"k": "struct_add_mut", "s": "ctrl", "x": 10, "n": 777}])
    an = n.run([{"k": "struct_add_mut", "s": "ctrl", "x": 10, "n": 777}])
    check(ag == an == (200, b"1"), f"struct_add_mut ctrl resp arena={arena}", ag, an)
    gd, cd = g.run([{"k": "dump"}]), n.run([{"k": "dump"}])
    c_adv = json.loads(cd[1].decode().split("\n")[0])
    check(gd == cd and c_adv[0]["la"] == [[{"city": "ctrl", "zip": 10}]],
          f"struct_add_mut ctrl dump arena={arena}", gd, cd)
    check(norm_file(read_data(dg)) == norm_file(read_data(dn)), f"struct_add_mut ctrl file arena={arena}")

    # enum_add_mut: mutating local Addr after table.add(sh=Shape.Wrap2(7, a))
    ag = g.run([{"k": "enum_add_mut", "s": "add", "x": 10, "n": 777}])
    an = n.run([{"k": "enum_add_mut", "s": "add", "x": 10, "n": 777}])
    check(ag == an == (200, b"2"), f"enum_add_mut resp arena={arena}", ag, an)
    gd, cd = g.run([{"k": "dump"}]), n.run([{"k": "dump"}])
    gf, cf = read_data(dg), read_data(dn)
    if not did_self_test:
        self_test_enum_clone_recognizer(gd, cd, gf, cf, row_id=2, city="add", want_zip=10, go_leaked_zip=777)
        did_self_test = True
    if gd == cd and norm_file(gf) == norm_file(cf):
        c_row2 = json.loads(cd[1].decode().split("\n")[0])[1]
        check(c_row2["sh"] == {"Wrap2": [7, {"city": "add", "zip": 10}]}, f"enum_add_mut agreed arena={arena}", c_row2)
    elif is_known_enum_clone_diff(gd, cd, gf, cf, row_id=2, city="add", want_zip=10, go_leaked_zip=777, expect_file_diff=True):
        checks += 1
        known_diffs.append(f"web.go:1061 kEnum clone (enum_add_mut arena={arena})")
        print(f"  KNOWN GO DIFF (web.go:1061 kEnum clone): enum_add_mut arena={arena} (Go leaked zip=777, C kept zip=10)", flush=True)
    else:
        check(False, f"enum_add_mut unexpected diff arena={arena}", gd, cd)

    # enum_set_mut: mutating local Addr after r.sh = Shape.Wrap2(7, a) on a clean DB
    g.stop(); n.stop()
    dg, dn = fdir(f"enum_set_g_{arena}"), fdir(f"enum_set_n_{arena}")
    g, n = GoProc(dg), CProc(dn, arena=arena)
    check(g.start() is None and n.start() is None, f"enum_set start arena={arena}")
    check(g.run([{"k": "init"}]) == n.run([{"k": "init"}]) == (200, b"1"), f"enum_set init arena={arena}")
    ag = g.run([{"k": "enum_set_mut", "id": 1, "s": "set", "x": 20, "n": 888}])
    an = n.run([{"k": "enum_set_mut", "id": 1, "s": "set", "x": 20, "n": 888}])
    check(ag == an == (200, b"ok"), f"enum_set_mut resp arena={arena}", ag, an)
    gd, cd = g.run([{"k": "dump"}]), n.run([{"k": "dump"}])
    gf, cf = read_data(dg), read_data(dn)
    if gd == cd and norm_file(gf) == norm_file(cf):
        c_row1 = json.loads(cd[1].decode().split("\n")[0])[0]
        check(c_row1["sh"] == {"Wrap2": [7, {"city": "set", "zip": 20}]}, f"enum_set_mut agreed arena={arena}", c_row1)
    elif is_known_enum_clone_diff(gd, cd, gf, cf, row_id=1, city="set", want_zip=20, go_leaked_zip=888, expect_file_diff=True):
        checks += 1
        known_diffs.append(f"web.go:1061 kEnum clone (enum_set_mut arena={arena})")
        print(f"  KNOWN GO DIFF (web.go:1061 kEnum clone): enum_set_mut arena={arena} (Go leaked zip=888, C kept zip=20)", flush=True)
    else:
        check(False, f"enum_set_mut unexpected diff arena={arena}", gd, cd)
    g.stop(); n.stop()

    # 7b. Rollback + read-out isolation on a clean DB: failed route must leave row untouched
    dg, dn = fdir(f"enum_rb_g_{arena}"), fdir(f"enum_rb_n_{arena}")
    g, n = GoProc(dg), CProc(dn, arena=arena)
    check(g.start() is None and n.start() is None, f"enum_rb start arena={arena}")
    check(g.run([{"k": "enum_add_mut", "s": "keep", "x": 20, "n": 20}]) ==
          n.run([{"k": "enum_add_mut", "s": "keep", "x": 20, "n": 20}]) == (200, b"1"),
          f"enum_rb seed arena={arena}")
    check(g.run([{"k": "dump"}]) == n.run([{"k": "dump"}]), f"enum_rb pre-dump arena={arena}")
    ag = g.run([{"k": "enum_rollback_mut", "id": 1, "s": "dirty", "n": 555}])
    an = n.run([{"k": "enum_rollback_mut", "id": 1, "s": "dirty", "n": 555}])
    check(ag == an == (418, b"undone"), f"enum_rb resp arena={arena}", ag, an)
    gd, cd = g.run([{"k": "dump"}]), n.run([{"k": "dump"}])
    gf, cf = read_data(dg), read_data(dn)
    if gd == cd and norm_file(gf) == norm_file(cf):
        c_row1 = json.loads(cd[1].decode().split("\n")[0])[0]
        check(c_row1["sh"] == {"Wrap2": [7, {"city": "keep", "zip": 20}]} and c_row1["name"] == "",
              f"enum_rb agreed arena={arena}", c_row1)
    elif is_known_enum_clone_diff(gd, cd, gf, cf, row_id=1, city="keep", want_zip=20, go_leaked_zip=555, expect_file_diff=False):
        checks += 1
        known_diffs.append(f"web.go:1061 kEnum clone (enum_rollback_mut arena={arena})")
        print(f"  KNOWN GO DIFF (web.go:1061 kEnum clone): enum_rollback_mut arena={arena} (Go leaked zip=555 past rollback, C kept zip=20)", flush=True)
    else:
        check(False, f"enum_rb unexpected diff arena={arena}", gd, cd)
    g.stop(); n.stop()

shutil.rmtree(BOX, ignore_errors=True)
print(f"=== COMPARE_GO DONE: {checks} checks, {len(diffs)} diffs, {len(known_diffs)} known Go diffs, {len(findings)} findings ===")
for f in findings: print("  FINDING:", f)
sys.exit(1 if diffs else 0)
