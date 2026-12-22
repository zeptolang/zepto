"""Do the checks of run_journal.sh notice mistakes? Breaks a copy of the runtime in one place after the other:
    python3 mutants.py path/to/zepto [from] [to]        about 10 seconds for each
Known and not noticed: "seq does not go on after a loss" (a caller that keeps the contract of data_sync cannot see it) and
"replaced row not in the index anew" (no index is there while rows are loaded; schema.c may change that)."""
import os, shutil, subprocess, sys, tempfile
J, T = "journal.c", "table.c"
M = [
 ("data_sync confirms without an fsync", J, "    Str *e = sync_file(journal.fd, journal.path);\n    if (!e) {", "    Str *e = 0;\n    if (!e) {"),
 ("sync_file makes no system call", J, "    i64 r = sys_fsync(fd);\n    return r", "    i64 r = 0 * fd;\n    return r"),
 ("no cut after a failed write", J, "    if (e) {\n        cut_file(journal.size);", "    if (e) {"),
 ("no cut after a failed fsync", J, "    cut_file(journal.done_size);\n", ""),
 ("epoch not new", J, "    random_bytes(r, 8);\n", "    memset(r, 7, 8);\n"),
 ("lines not counted", J, "    journal.size += l->b.n;\n    journal.lines++, journal.seq++;", "    journal.size += l->b.n;\n    journal.seq++;"),
 ("lines after rewriting off by one", J, "journal.lines = 1 + program->ntables", "journal.lines = program->ntables"),
 ("lines after loading include the header", J, "    journal.lines = l.lines, journal.migrated", "    journal.lines = l.lines + 1, journal.migrated"),
 ("lines after reload not set", J, "        journal.lines = l.lines;\n", ""),
 ("no proof after broken", J, "    if (!e && was) e = sync_file(journal.fd, journal.path);", "    if (0) e = sync_file(journal.fd, journal.path);"),
 ("broken not set", J, "journal.done = journal.seq, journal.broken = true;", "journal.done = journal.seq;"),
 ("tables not reloaded", J, "    reload_tables();\n    rt_arena_on", "    if (0) reload_tables();\n    rt_arena_on"),
 ("seq does not go on after a loss", J, "    journal.seq++; // what", "    // what"),
 ("reload reads the lost lines", J, "journal_read(journal.path, journal.size, load_line", "journal_read(journal.path, -1, load_line"),
 ("half line not cut at the start", J, "sys_truncate(journal.fd, size); // a half", "sys_call(62, 199, journal.fd, 0, 2, 0, 0, 0) * 0; // a half"),
 ("no lock", J, "    if (sys_call(32, 131, fd, 2 | 4, 0, 0, 0, 0) < 0)", "    if (0)"),
 (".new not removed", J, '    remove_quietly(strCat(path, S(".new"))); // left', "    // left"),
 ("SIGXFSZ ends the program", J, "    if (rt_os == 0) sys_linux(134, 25,", "    if (0) sys_linux(134, 25,"),
 ("no fsync of the new file", J, "    i64 r = sys_fsync(o.fd);\n", "    i64 r = 0;\n"),
 ("no fsync of the folder", J, "if (d >= 0) sys_fsync(d), sys_close(d);", "if (d >= 0) sys_close(d);"),
 ("last id not written", J, "table_last(t)));", "table_size(t)));"),
 ("invalid text stored", "json.c", "if (w->stored) failStatus", "if (0) failStatus"),
 ("deleted row does not raise the last id", T, "    if (r) take(d->table, r);\n    table_set_last(d, id);", "    if (r) take(d->table, r);"),
 ("default shared", T, "r[c] = value_copy(type, def());", "r[c] = def();"),
 ("replaced row not in the index anew", T, "    unlink_row(t, old);\n    memcpy(old, r, 8 * d->ncols);\n    link_row(t, old);", "    memcpy(old, r, 8 * d->ncols);"),
 ("rows loaded into the memory of a request", J, "    bool arena = rt_arena_on;\n    rt_arena_on = false;\n    rt_err_str(rt_sprintf(\"%s: cannot store", "    bool arena = rt_arena_on;\n    rt_arena_on = true;\n    rt_err_str(rt_sprintf(\"%s: cannot store"),
 ("compaction when a write waits drops the old done", J, "journal.size = journal.done_size = n, journal.done = journal.seq;", "journal.size = n;"),
 ("no compaction while running", T, "    clear_tx();\n    journal_compact();\n", "    clear_tx();\n"),
 ("compaction before the limit", J, "2 * rows_in_tables() + 1000;", "2 * rows_in_tables() + 999;"),
 ("failed compaction tried at every line", J, "        journal.lines = 0;\n        rt_arena_on = arena;", "        rt_arena_on = arena;"),
 ("rules not checked at the start", J, "        data_check(path);\n", ""),
 ("data_lost says no", J, "return no > journal.lost_from && no <= journal.lost_to;", "return no > journal.lost_to;"),
 ("failing route does not wait", "test_table/harness_journal.c", "        a->wait = journal_last();\n", "        a->wait = 0;\n"),
 ("rights of the folder", J, "make_dirs(dir, 0700);", "make_dirs(dir, 0755);"),
 ("the old file is gone before the new one is last", J, "    i64 r = sys_fsync(o.fd);\n", "    sys_rename(cpath(o.path), cpath(path));\n    i64 r = sys_fsync(o.fd);\n"),
 ("header only compared by length", J, "strEq(schema_text(s), schema_text(schema_declared()))", "schema_text(s)->len == schema_text(schema_declared())->len"),
 ("a missing line end is forgiven", J, "        if (r <= 0) return r;\n", "        if (r == 0 && in->to > in->from) { *line = in->b + in->from, r = in->to + 1 - in->from, in->from = in->to = 0; return r; }\n        if (r <= 0) return r;\n"),
 ("sync even without new lines", J, "if (!journal.open || journal.done == journal.seq) return journal.seq;", "if (!journal.open) return journal.seq;"),
 ("id 0 not found", T, "    if (id > t->last) return 0;", "    if (id < 1 || id > t->last) return 0;"),
 ("enum in unique shown or compared by number", T, "i64 i = 1; i <= set[0] && same; i++) same = same_value(t, seen[at], r, set[i]);\n        if", "i64 i = 1; i < set[0] && same; i++) same = same_value(t, seen[at], r, set[i]);\n        if"),
 ("tmp descriptor leaks", J, "        if (rewriting >= 0) sys_close(rewriting), rewriting = -1;\n", ""),
]
zepto = os.path.abspath(sys.argv[1]); lo, hi = (int(x) for x in (sys.argv[2:] + ["0", str(len(M))][len(sys.argv) - 2:]))
os.chdir(os.path.dirname(os.path.abspath(__file__)) + "/..")
refs = tempfile.mkdtemp(prefix="mut-refs-")
r = subprocess.run(["sh", "test_table/run_journal.sh", zepto, "4", "300", "20"], env=dict(os.environ, KEEP=refs), capture_output=True, text=True)
if "JOURNAL OK" not in r.stdout: sys.exit("the checks fail without a mistake:\n" + r.stdout[-2000:] + r.stderr[-2000:])
for name, f, old, new in M[lo:hi]:
    d = tempfile.mkdtemp(prefix="mut-")
    shutil.copytree(".", d + "/rt"); p = f"{d}/rt/{f}"; s = open(p).read()
    assert s.count(old) == 1, (name, s.count(old)); s = s.replace(old, new); open(p, "w").write(s)
    os.makedirs(d + "/k")
    for x in ("ref", "refm"): os.link(f"{refs}/{x}", f"{d}/k/{x}")
    try:
        r = subprocess.run(["sh", d + "/rt/test_table/run_journal.sh", zepto, "4", "300", "20"], env=dict(os.environ, KEEP=d + "/k"), capture_output=True, text=True, timeout=60)
        o = (r.stdout + r.stderr).splitlines(); first = next((o[i + 1].strip() for i, l in enumerate(o) if l.startswith("DIFFERS")), "")
        print(f"{'noticed' if 'JOURNAL OK' not in r.stdout else 'NOT NOTICED'}: {name}: {o[-1][:90] if o else ''} | {first[:100]}", flush=True)
    except subprocess.TimeoutExpired: print(f"noticed: {name}: hangs", flush=True)
    shutil.rmtree(d, ignore_errors=True)
shutil.rmtree(refs, ignore_errors=True)
