"""Differential test of `zepto backup` and `zepto repair` against the frozen reference (tests/native/reference.py).

usage (Linux container or macOS host):
    ZEPTO_REF=path/to/zepto-026 python3 compiler/ir/tests/backup_diff.py path/to/zepto

Compares exit code, stdout, stderr, copied files, and repaired files (modulo the fresh random 16-hex-char epoch in the
header) byte for byte on more than 100 journals and paths, with a large 5,000-line journal, then copies a journal while
another thread writes it. tests/web/test_backup.py does the same with running services.
"""
import json, os, re, shutil, subprocess, sys, threading, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tests", "native"))
import reference

EPOCH_RE = re.compile(rb'"file": "[0-9a-f]{16}"')


def norm_epoch(data):
    """Verify any new epoch is 16 lowercase hex chars, then mask it for byte comparison."""
    lines = data.split(b"\n", 1)
    if len(lines) == 2 and lines[0].startswith(b'["zepto-data"'):
        head = EPOCH_RE.sub(b'"file": "<EPOCH>"', lines[0])
        return head + b"\n" + lines[1]
    return data


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    zepto = os.path.abspath(sys.argv[1])

    def ref(args, cwd=None):
        return reference.run(args, cwd=cwd, env={"PWD": cwd} if cwd else {})

    def new(args, cwd=None):
        return subprocess.run([zepto] + args, cwd=cwd, env=dict(os.environ, PWD=cwd) if cwd else None, capture_output=True, timeout=60)

    work = reference.temp()
    passed = 0
    failed = []

    def ok(name, cond, detail=""):
        nonlocal passed
        if cond:
            passed += 1
        else:
            failed.append(f"{name}: {detail}")
            print(f"FAIL {name}: {detail}", flush=True)

    def same_proc(name, p_ref, p_new, replace_pairs=()):
        out_g, err_g = p_ref.stdout, p_ref.stderr
        out_z, err_z = p_new.stdout, p_new.stderr
        for a, b in replace_pairs:
            out_z = out_z.replace(b, a)
            err_z = err_z.replace(b, a)
        cond = (p_ref.returncode == p_new.returncode and out_g == out_z and err_g == err_z)
        detail = ""
        if not cond:
            detail = (
                f"rc reference={p_ref.returncode} new={p_new.returncode}\n"
                f"  reference out={out_g!r}\n  new out={out_z!r}\n"
                f"  reference err={err_g!r}\n  new err={err_z!r}"
            )
        ok(name, cond, detail)

    def compare_journal(name, content):
        """Compare both `backup` and `repair` on identical copies of `content`."""
        dg = os.path.join(work, f"j_{name}_g")
        dz = os.path.join(work, f"j_{name}_z")
        bg = os.path.join(work, f"b_{name}_g")
        bz = os.path.join(work, f"b_{name}_z")
        os.makedirs(dg)
        os.makedirs(dz)
        fg = os.path.join(dg, "tables.jsonl")
        fz = os.path.join(dz, "tables.jsonl")
        open(fg, "wb").write(content)
        open(fz, "wb").write(content)

        # 1. backup
        pg = ref(["backup", dg, bg])
        pz = new(["backup", dz, bz])
        repl = [
            (dg.encode(), dz.encode()),
            (bg.encode(), bz.encode()),
        ]
        same_proc(f"backup:{name}", pg, pz, repl)
        # Verify copied file existence and byte-for-byte equality
        tg = os.path.join(bg, "tables.jsonl")
        tz = os.path.join(bz, "tables.jsonl")
        if os.path.exists(tg) or os.path.exists(tz):
            same_copy = os.path.exists(tg) and os.path.exists(tz) and open(tg, "rb").read() == open(tz, "rb").read()
            ok(f"backup-bytes:{name}", same_copy, f"exists reference={os.path.exists(tg)} new={os.path.exists(tz)}")
        # Original file untouched
        ok(f"backup-orig:{name}", open(fz, "rb").read() == content, "source modified")

        # 2. repair
        rg = ref(["repair", dg])
        rz = new(["repair", dz])
        same_proc(f"repair:{name}", rg, rz, [(dg.encode(), dz.encode())])
        rep_g = fg + ".repaired"
        rep_z = fz + ".repaired"
        if os.path.exists(rep_g) or os.path.exists(rep_z):
            both = os.path.exists(rep_g) and os.path.exists(rep_z)
            if both:
                bg_data = open(rep_g, "rb").read()
                bz_data = open(rep_z, "rb").read()
                eq = norm_epoch(bg_data) == norm_epoch(bz_data)
                ok(f"repair-bytes:{name}", eq, f"reference={bg_data[:120]!r} new={bz_data[:120]!r}")
                # If header had "file": "<hex>" and starts with ["zepto-data", epoch must have changed
                g_lines = bg_data.split(b"\n", 1)
                z_lines = bz_data.split(b"\n", 1)
                orig_lines = content.split(b"\n", 1)
                if len(z_lines) == 2 and z_lines[0].startswith(b'["zepto-data"') and re.search(rb'"file": "[0-9a-f]*"', orig_lines[0]):
                    ok(f"repair-epoch:{name}", bool(EPOCH_RE.search(z_lines[0])) and z_lines[0] != orig_lines[0], f"head={z_lines[0]!r}")
            else:
                ok(f"repair-bytes:{name}", False, f"exists reference={os.path.exists(rep_g)} new={os.path.exists(rep_z)}")
        ok(f"repair-orig:{name}", open(fz, "rb").read() == content, "source modified by repair")

    try:
        # === 1. CLI & usage ===
        for idx, argv in enumerate([
            ["backup"],
            ["repair"],
            ["backup", "onlyone"],
            ["backup", "a", "b", "c"],
            ["repair", "a", "b"],
            ["repair", "--apply", "a"],
        ]):  # both show their usage; 0.2.7 has one for all commands and says before it what is wrong
            r, n = ref(argv), new(argv)
            ok(f"cli:{idx}:{' '.join(argv)}", (r.returncode, n.returncode, r.stdout, n.stdout) == (2, 2, b"", b"") and b"usage:\n" in r.stderr
               and re.match(rb"zepto: `zepto (backup|repair)` takes [^\n]*\n\nusage:\n", n.stderr), f"status {r.returncode} and {n.returncode}, {n.stderr[:200]!r}")

        # === 2. Valid & edge-case journals ===
        hdr = b'["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"Item": [["id", "int"], ["name", "str"]]}, "migrated": []}]\n'
        journal_cases = [
            ("valid_basic", hdr + b'[["Item", {"id": 1, "name": "alpha"}]]\n[["Item", {"id": 2, "name": "beta"}], ["Item", 1]]\n'),
            ("empty_file", b""),
            ("only_partial_damaged", b'[["Item", {"id": 1, "na'),
            ("only_partial_valid", b'[["Item", {"id": 1}]]'),
            ("valid_plus_partial", hdr + b'[["Item", {"id": 1}]]\n[["Item", {"id": 2'),
            ("blank_lines", b'\n   \t\r\n\x0b\x0c\n\xc2\x85\n\xc2\xa0\n[["Item", 1]]\n'),
            ("crlf_lines", hdr[:-1] + b"\r\n" + b'[["Item", {"id": 1}]]\r\n'),
            ("null_and_empty_arr", b'null\n[]\n[[null, 1]]\n[["Item", null]]\n[[null, null]]\n'),
            ("id_variants", b'[["Item", {"ID": 42}]]\n[["Item", {"Id": -0}]]\n[["Item", {"id": 9223372036854775807}]]\n[["Item", {"id": -9223372036854775808}]]\n[["Item", {"id": null, "ID": 5}]]\n[["Item", {"\\u0069d": 7}]]\n'),
            ("escaped_header", b'["zepto\\u002ddata", 2, {"file": "abcdef0123456789"}]\n[["Item", 1]]\n'),
            ("invalid_utf8_and_surrogate", b'[["Item", {"id": 1, "s": "a\xffb"}]]\n[["Item", {"id": 2, "s": "\\uD800"}]]\n'),
            ("trail_rbrack_rbrace", b'[] ]\n[] }\n'),
            # Damaged lines & repair
            ("trunc_middle_obj", hdr + b'[["Item", {"id": 1, "name": "ok"}]]\n[["Item", {"id": 2, "name":\n[["Item", {"id": 3, "name": "end"}]]\n'),
            ("trunc_middle_str", hdr + b'[["Item", {"id": 1, "name": "unclosed\n[["Item", 2]]\n'),
            ("bad_header_line1", b'not json\n[["Item", 1]]\n'),
            ("bad_line1_and_partial_last", b'not json\n[["Item", 1]]\n[["Item", {"id": 9'),
            ("multi_bad_and_mentions", hdr + b'[["Item", {"id": 1, "x": 2}], ["Order", 99], ["Bad\\"Name", 5], [ "Task" , { "id" : 42 \n[["Item", 3]]\n{broken}\n[["Item", {"id": 7'),
            ("hdr_leading_space_bad2", b'  ["zepto-data", 2, {"file": "aabb"}]\n[["Item", {"id": 1\n'),
            ("hdr_empty_file_id", b'["zepto-data", 2, {"file": ""}]\n[\n'),
            ("hdr_dup_file_id", b'["zepto-data", 2, {"file": "aabb", "x": {"file": "ccdd"}}]\n[\n'),
            ("hdr_nonhex_file_id", b'["zepto-data", 2, {"file": "xyz"}]\n[\n'),
            ("top_object", b'{}\n'),
            ("top_number", b'123\n'),
            ("top_string", b'"abc"\n'),
            ("top_bool", b'true\n'),
            ("top_num_garbage", b'12x\n'),
            ("trail_arr", b'[] []\n'),
            ("trail_word", b'[] foo\n'),
            ("trail_comma", b'[] ,\n'),
            ("null_trail", b'null []\n'),
            ("struct_arr_null", b'[null]\n'),
            ("struct_1_elem", b'[["Item"]]\n'),
            ("struct_3_elems", b'[["Item", 1, 2]]\n'),
            ("struct_int_tbl", b'[[1, 2]]\n'),
            ("struct_hdr_4elem", b'["zepto-data", 2, {}, 4]\n'),
            ("struct_hdr_line2", b'\n["zepto-data", 2, {"file": "aabb"}]\n'),
            ("bad_id_null", b'[["Item", {"id": null}]]\n'),
            ("bad_id_float", b'[["Item", {"id": 1.5}]]\n'),
            ("bad_id_str", b'[["Item", {"id": "1"}]]\n'),
            ("bad_id_overflow", b'[["Item", {"id": 9223372036854775808}]]\n'),
            ("bad_id_exp", b'[["Item", {"id": 1e2}]]\n'),
            ("bad_id_missing", b'[["Item", {"name": "x"}]]\n'),
            ("bad_id_5_then_null", b'[["Item", {"id": 5, "ID": null}]]\n'),
            ("bad_id_two_keys_a", b'[["Item", {"id": "bad", "ID": 5}]]\n'),
            ("bad_id_two_keys_b", b'[["Item", {"id": 5, "ID": "bad"}]]\n'),
            ("bad_id_bool", b'[["Item", true]]\n'),
            ("bad_id_turkish_esc", b'[["Item", {"\\u0130d": 1}]]\n'),
            ("bad_id_turkish_raw", '[["Item", {"\u0130d": 1}]]\n'.encode()),
            ("bad_id_dotless_i_esc", b'[["Item", {"\\u0131d": 1}]]\n'),
            ("syn_bad_true", b'truX\n'),
            ("syn_bad_false", b'falsX\n'),
            ("syn_bad_null", b'nulX\n'),
            ("syn_bad_start", b'@\n'),
            ("syn_trail_comma_arr", b'[1,]\n'),
            ("syn_trail_comma_obj", b'[[{"id":1,}]]\n'),
            ("syn_missing_colon", b'[["A", {"id" 1}]]\n'),
            ("syn_bad_key", b'[["A", {1: 2}]]\n'),
            ("syn_lead_zero", b'[["A", {"id": 01}]]\n'),
            ("syn_dot_eof", b'[["A", {"id": 1.}]]\n'),
            ("syn_exp_eof", b'[["A", {"id": 1e}]]\n'),
            ("syn_neg_eof", b'[["A", {"id": -}]]\n'),
            ("syn_1_2_3", b'[["A", {"id": 1.2.3}]]\n'),
            ("syn_missing_comma", b'[["A", 1] ["B", 2]]\n'),
            ("esc_bad_q", b'[["A", {"id":1, "s":"\\q"}]]\n'),
            ("esc_bad_backtick", b'[["A", {"id":1, "s":"\\`"}]]\n'),
            ("esc_bad_u_short", b'[["A", {"id":1, "s":"\\u12"}]]\n'),
            ("esc_bad_u_hex", b'[["A", {"id":1, "s":"\\u123g"}]]\n'),
            ("esc_bad_u_ctrl", b'[["A", {"id":1, "s":"\\u12\x01a"}]]\n'),
            ("esc_bad_nl", b'[["A", {"id":1, "s":"\\\n'),
            ("esc_bad_tab", b'[["A", {"id":1, "s":"\\\t"}]]\n'),
            ("esc_bad_ff", b'[["A", {"id":1, "s":"\\\xff"}]]\n'),
            ("esc_bad_utf8", b'[["A", {"id":1, "s":"\\\xc3\xa9"}]]\n'),
            ("esc_bad_c1", b'[["A", {"id":1, "s":"\\\xc2\x85"}]]\n'),
            ("esc_bad_bom", b'[["A", {"id":1, "s":"\\\xef\xbb\xbf"}]]\n'),
            ("esc_bad_space", b'[["A", {"id":1, "s":"\\ "}]]\n'),
            ("esc_bad_u_space", b'[["A", {"id":1, "s":"\\u12 a"}]]\n'),
            ("esc_bad_u_qspace", b'[["A", {"id":1, "s":"\\u12\\" "}]]\n'),
            ("esc_bad_u_nbsp", b'[["A", {"id":1, "s":"\\u1\xc2\xa0a"}]]\n'),
            ("esc_bad_u_zwsp", b'[["A", {"id":1, "s":"\\u1\xe2\x80\x8b"}]]\n'),
            ("esc_bad_u_bom", b'[["A", {"id":1, "s":"\\u1\xef\xbb\xbf"}]]\n'),
            ("esc_bad_u_tag", '[["A", {"id":1, "s":"\\u1\U000e0001"}]]\n'.encode()),
            ("ctrl_x01", b'[["A", {"id":1, "s":"a\x01b"}]]\n'),
            ("ctrl_tab", b'[["A", {"id":1, "s":"a\tb"}]]\n'),
            ("ctrl_cr", b'[["A", {"id":1, "s":"a\rb"}]]\n'),
            ("ctrl_nul", b'[["A", {"id":1, "s":"a\x00b"}]]\n'),
            ("top_invalid_byte", b'\xff\n'),
            ("top_utf8_char", b'\xc3\xa9\n'),
            ("top_nbsp", b'\xc2\xa0a\n'),
            ("top_shy", b'\xc2\xad\n'),
            ("top_zwsp", b'\xe2\x80\x8b\n'),
            ("top_bom", b'\xef\xbb\xbf\n'),
            ("top_tag", "\U000e0001\n".encode()),
        ]
        for cname, content in journal_cases:
            compare_journal(cname, content)

        # === 3. Path, refusal & OS error cases ===
        good = os.path.join(work, "good_src")
        os.makedirs(good)
        good_data = hdr + b'[["Item", {"id": 1, "name": "hello"}]]\n'
        open(os.path.join(good, "tables.jsonl"), "wb").write(good_data)

        # 3a. Refused overwrite of existing DEST/tables.jsonl (file)
        ex_g, ex_z = os.path.join(work, "ex_g"), os.path.join(work, "ex_z")
        os.makedirs(ex_g); os.makedirs(ex_z)
        open(os.path.join(ex_g, "tables.jsonl"), "wb").write(b"KEEP")
        open(os.path.join(ex_z, "tables.jsonl"), "wb").write(b"KEEP")
        same_proc("refuse_overwrite_file", ref(["backup", good, ex_g]), new(["backup", good, ex_z]), [(ex_g.encode(), ex_z.encode())])
        ok("refuse_overwrite_untouched", open(os.path.join(ex_z, "tables.jsonl"), "rb").read() == b"KEEP", "overwritten!")

        # 3b. Refused overwrite when DEST/tables.jsonl is a directory
        exd_g, exd_z = os.path.join(work, "exd_g"), os.path.join(work, "exd_z")
        os.makedirs(os.path.join(exd_g, "tables.jsonl"))
        os.makedirs(os.path.join(exd_z, "tables.jsonl"))
        same_proc("refuse_overwrite_dir", ref(["backup", good, exd_g]), new(["backup", good, exd_z]), [(exd_g.encode(), exd_z.encode())])

        # 3b2. Dangling symlink at DEST/tables.jsonl must be refused without following outside DEST
        dsym_dst = os.path.join(work, "dangling_dest")
        dsym_out = os.path.join(work, "outside_must_not_exist")
        os.makedirs(dsym_dst)
        os.symlink(dsym_out, os.path.join(dsym_dst, "tables.jsonl"))
        p_dsym = new(["backup", good, dsym_dst])
        ok(
            "dangling_symlink_dest_refused",
            p_dsym.returncode == 2
            and b"already holds data; nothing was copied" in p_dsym.stderr
            and not os.path.exists(dsym_out)
            and os.path.islink(os.path.join(dsym_dst, "tables.jsonl")),
            f"rc={p_dsym.returncode} out_exists={os.path.exists(dsym_out)} err={p_dsym.stderr!r}",
        )

        # 3c. DATA == DEST (same path, trailing slash, dot-dot, both-relative and rel/abs with PWD)
        empty_same = os.path.join(work, "empty_same")
        os.makedirs(empty_same)
        for label, a, b, cwd in [
            ("same_abs", good, good, None),
            ("same_slash", good + "/", good, None),
            ("same_dotdot", good + "/sub/..", good, None),
            ("same_dot_empty", "", ".", good),
            ("same_rel_abs", ".", good, good),
            ("same_both_rel", ".", "../good_src", good),
            ("same_both_rel_empty", ".", "../empty_same", empty_same),
        ]:
            same_proc(f"same_folder:{label}", ref(["backup", a, b], cwd=cwd), new(["backup", a, b], cwd=cwd))

        # 3d. DEST inside DATA (DATA/inner)
        in_g, in_z = os.path.join(work, "in_g"), os.path.join(work, "in_z")
        os.makedirs(in_g); os.makedirs(in_z)
        open(os.path.join(in_g, "tables.jsonl"), "wb").write(good_data)
        open(os.path.join(in_z, "tables.jsonl"), "wb").write(good_data)
        same_proc(
            "dest_inside_data",
            ref(["backup", in_g, os.path.join(in_g, "inner")]),
            new(["backup", in_z, os.path.join(in_z, "inner")]),
            [(in_g.encode(), in_z.encode())],
        )
        ok("dest_inside_data_bytes", open(os.path.join(in_z, "inner", "tables.jsonl"), "rb").read() == good_data)

        # 3e. Non-empty DEST without tables.jsonl
        ne_g, ne_z = os.path.join(work, "ne_g"), os.path.join(work, "ne_z")
        os.makedirs(ne_g); os.makedirs(ne_z)
        open(os.path.join(ne_g, "notes.txt"), "wb").write(b"hi")
        open(os.path.join(ne_z, "notes.txt"), "wb").write(b"hi")
        same_proc("nonempty_dest", ref(["backup", good, ne_g]), new(["backup", good, ne_z]), [(ne_g.encode(), ne_z.encode())])
        ok("nonempty_dest_kept", open(os.path.join(ne_z, "notes.txt"), "rb").read() == b"hi")

        # 3f. Missing DATA dir & empty DATA dir
        miss = os.path.join(work, "does_not_exist")
        same_proc("missing_backup", ref(["backup", miss, os.path.join(work, "mb_g")]), new(["backup", miss, os.path.join(work, "mb_z")]))
        same_proc("missing_repair", ref(["repair", miss]), new(["repair", miss]))
        emp = os.path.join(work, "empty_data")
        os.makedirs(emp)
        same_proc("empty_dir_backup", ref(["backup", emp, os.path.join(work, "eb_g")]), new(["backup", emp, os.path.join(work, "eb_z")]))
        same_proc("empty_dir_repair", ref(["repair", emp]), new(["repair", emp]))

        # 3g. DEST is a regular file, and DEST parent is a regular file
        rfile = os.path.join(work, "regular_file")
        open(rfile, "wb").write(b"x")
        same_proc("dest_is_file", ref(["backup", good, rfile]), new(["backup", good, rfile]))
        same_proc("dest_parent_is_file", ref(["backup", good, os.path.join(rfile, "sub")]), new(["backup", good, os.path.join(rfile, "sub")]))

        # 3h. DATA/tables.jsonl is a directory
        isdir = os.path.join(work, "tables_is_dir")
        os.makedirs(os.path.join(isdir, "tables.jsonl"))
        same_proc("tables_is_dir_backup", ref(["backup", isdir, os.path.join(work, "td_g")]), new(["backup", isdir, os.path.join(work, "td_z")]))
        same_proc("tables_is_dir_repair", ref(["repair", isdir]), new(["repair", isdir]))

        # 3i. Unreadable tables.jsonl (skip if root)
        if os.geteuid() != 0:
            unr = os.path.join(work, "unreadable")
            os.makedirs(unr)
            uf = os.path.join(unr, "tables.jsonl")
            open(uf, "wb").write(good_data)
            os.chmod(uf, 0)
            try:
                same_proc("unreadable_backup", ref(["backup", unr, os.path.join(work, "ub_g")]), new(["backup", unr, os.path.join(work, "ub_z")]))
                same_proc("unreadable_repair", ref(["repair", unr]), new(["repair", unr]))
            finally:
                os.chmod(uf, 0o600)

        # 3j. Relative paths ("", ".") in cwd
        same_proc("rel_repair_empty", ref(["repair", ""], cwd=good), new(["repair", ""], cwd=good))
        same_proc("rel_repair_dot", ref(["repair", "."], cwd=good), new(["repair", "."], cwd=good))
        same_proc(
            "rel_backup_empty",
            ref(["backup", "", "rel_g"], cwd=good),
            new(["backup", "", "rel_z"], cwd=good),
            [(b"rel_g", b"rel_z")],
        )

        # === 4. Repeated repair & post-repair idempotency ===
        repdir = os.path.join(work, "repeat_rep")
        os.makedirs(repdir)
        rf = os.path.join(repdir, "tables.jsonl")
        open(rf, "wb").write(hdr + b'[["Item", {"id": 1}]]\n[["Item", {"id": 2, "x":\n[["Item", {"id": 3}]]\n')
        r1 = new(["repair", repdir])
        rep1 = open(rf + ".repaired", "rb").read()
        r2 = new(["repair", repdir])
        rep2 = open(rf + ".repaired", "rb").read()
        ok("repeat_repair_rc", r1.returncode == 0 and r2.returncode == 0 and r1.stdout == r2.stdout)
        ok("repeat_repair_distinct_epoch", rep1.split(b"\n")[0] != rep2.split(b"\n")[0] and rep1.split(b"\n")[1:] == rep2.split(b"\n")[1:])
        os.rename(rf, rf + ".damaged")
        os.rename(rf + ".repaired", rf)
        r3 = new(["repair", repdir])
        ok("post_repair_clean", r3.returncode == 0 and b"all 3 lines can be read; nothing to repair" in r3.stdout and not os.path.exists(rf + ".repaired"))

        # === 4b. Pre-existing read-only file, directory, or dangling symlink at tables.jsonl.repaired ===
        # Failed repair must NEVER delete a pre-existing file/dir/symlink or follow a dangling symlink.
        bad_journal = hdr + b'bad\n[["Item", 1]]\n'
        # 4b1: pre-existing read-only tables.jsonl.repaired (chmod 0444)
        if os.geteuid() != 0:
            ro_dir = os.path.join(work, "rep_ro")
            os.makedirs(ro_dir)
            open(os.path.join(ro_dir, "tables.jsonl"), "wb").write(bad_journal)
            ro_rep = os.path.join(ro_dir, "tables.jsonl.repaired")
            open(ro_rep, "wb").write(b"KEEP_ME")
            os.chmod(ro_rep, 0o444)
            try:
                p_ro = new(["repair", ro_dir])
                ok(
                    "repair_preserves_readonly_repaired",
                    p_ro.returncode == 1
                    and b"permission denied" in p_ro.stderr
                    and os.path.isfile(ro_rep)
                    and open(ro_rep, "rb").read() == b"KEEP_ME"
                    and open(os.path.join(ro_dir, "tables.jsonl"), "rb").read() == bad_journal,
                    f"rc={p_ro.returncode} exists={os.path.exists(ro_rep)} err={p_ro.stderr!r}",
                )
            finally:
                if os.path.exists(ro_rep):
                    os.chmod(ro_rep, 0o600)

        # 4b2: pre-existing directory tables.jsonl.repaired
        dir_rep_root = os.path.join(work, "rep_isdir")
        os.makedirs(os.path.join(dir_rep_root, "tables.jsonl.repaired"))
        open(os.path.join(dir_rep_root, "tables.jsonl"), "wb").write(bad_journal)
        p_rdir = new(["repair", dir_rep_root])
        ok(
            "repair_preserves_dir_repaired",
            p_rdir.returncode == 1
            and b"is a directory" in p_rdir.stderr
            and os.path.isdir(os.path.join(dir_rep_root, "tables.jsonl.repaired"))
            and open(os.path.join(dir_rep_root, "tables.jsonl"), "rb").read() == bad_journal,
            f"rc={p_rdir.returncode} isdir={os.path.isdir(os.path.join(dir_rep_root, 'tables.jsonl.repaired'))} err={p_rdir.stderr!r}",
        )

        # 4b3: pre-existing dangling symlink tables.jsonl.repaired
        sym_rep_root = os.path.join(work, "rep_dsym")
        sym_rep_out = os.path.join(work, "rep_outside_must_not_exist")
        os.makedirs(sym_rep_root)
        open(os.path.join(sym_rep_root, "tables.jsonl"), "wb").write(bad_journal)
        sym_rep = os.path.join(sym_rep_root, "tables.jsonl.repaired")
        os.symlink(sym_rep_out, sym_rep)
        p_rsym = new(["repair", sym_rep_root])
        ok(
            "repair_preserves_dangling_symlink",
            p_rsym.returncode == 1
            and not os.path.exists(sym_rep_out)
            and os.path.islink(sym_rep)
            and open(os.path.join(sym_rep_root, "tables.jsonl"), "rb").read() == bad_journal,
            f"rc={p_rsym.returncode} out_exists={os.path.exists(sym_rep_out)} islink={os.path.islink(sym_rep)} err={p_rsym.stderr!r}",
        )

        # === 5. Large multi-thousand-line journal (5,000 lines, clean + damaged) ===
        big_lines = [hdr]
        for k in range(1, 5001):
            big_lines.append(f'[["Item", {{"id": {k}, "name": "item-{k:05d}", "tags": ["a", "b", "c"], "score": {k * 1.5}}}] , ["Event", {{"id": {k}, "item_id": {k}}}]]\n'.encode())
        compare_journal("large_5000_clean", b"".join(big_lines))
        big_lines[1234] = big_lines[1234][:30] + b"\n"
        big_lines[4567] = b'[["Item", {"id": 4567, "bad": "\\q"}]]\n'
        big_lines.append(b'[["Item", {"id": 5001, "part')
        compare_journal("large_5000_damaged", b"".join(big_lines))

        # === 6. Live concurrent writer during `zepto backup` ===
        live_dir = os.path.join(work, "live_writer")
        os.makedirs(live_dir)
        live_file = os.path.join(live_dir, "tables.jsonl")
        open(live_file, "wb").write(hdr)
        committed = [0]
        stop_w = threading.Event()
        writer_err = []

        def writer():
            try:
                k = 0
                with open(live_file, "ab", buffering=0) as f:
                    while not stop_w.is_set():
                        k += 1
                        line = f'[["Item", {{"id": {k}, "name": "live-{k}"}}], ["Event", {{"id": {k}, "item_id": {k}}}]]\n'.encode()
                        if k % 7 == 0:
                            # Simulate a partial write finished shortly after
                            half = len(line) // 2
                            f.write(line[:half])
                            time.sleep(0.0005)
                            f.write(line[half:])
                        else:
                            f.write(line)
                        committed[0] = k
            except Exception as exc:
                writer_err.append(exc)

        t = threading.Thread(target=writer)
        t.start()
        live_copies = []
        for idx in range(10):
            time.sleep(0.005)
            before = committed[0]
            dst = os.path.join(work, f"live_copy_{idx}")
            p = new(["backup", live_dir, dst])
            live_copies.append((dst, before, p))
        stop_w.set()
        t.join()
        ok("live_writer_no_err", not writer_err, str(writer_err))
        for idx, (dst, before, p) in enumerate(live_copies):
            if p.returncode != 0 or not p.stdout.startswith(b"copied "):
                ok(f"live_backup_{idx}", False, f"rc={p.returncode} err={p.stderr!r}")
                continue
            files = os.listdir(dst)
            raw = open(os.path.join(dst, "tables.jsonl"), "rb").read()
            # Every line must be complete (\n-terminated) and valid JSON, and count >= before + 1 (header)
            ends_nl = raw == b"" or raw.endswith(b"\n")
            ls = [l for l in raw.split(b"\n") if l]
            valid_json = all(isinstance(json.loads(l), list) for l in ls)
            rep_chk = new(["repair", dst])
            ok(
                f"live_backup_{idx}",
                files == ["tables.jsonl"] and ends_nl and valid_json and len(ls) >= before + 1 and rep_chk.returncode == 0 and b"nothing to repair" in rep_chk.stdout,
                f"files={files} ends_nl={ends_nl} valid={valid_json} lines={len(ls)} before={before} rep={rep_chk.stdout!r}",
            )

    finally:
        shutil.rmtree(work, ignore_errors=True)

    print(f"backup_diff: {passed} checks passed, {len(failed)} failed")
    if failed:
        sys.exit(1)
    print("BACKUP DIFF OK")


if __name__ == "__main__":
    main()
