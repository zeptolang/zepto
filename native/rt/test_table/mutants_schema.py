"""Breaks schema.c, schema_types.c and what they use in one place at a time and looks whether test_schema.py notices.

    mutants_schema.py [cases|cross|kills ...]     needs the programs of test_schema.py to be built: run that first
"""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RT = HERE.parent
MUTANTS = [ # file, what stands there, what stands there instead
    ("schema_types.c", "if (a->k == 'i' && (b->k == 'f' || b->k == 'g')) return true;", "if (a->k == 'i' && b->k == 'f') return true;"),
    ("schema_types.c", "!(extra && g->def)", "!g->def"),
    ("schema_types.c", "if (!carries(b->args[0], a->args[0], eb, ea, &back)) return false;", ""),
    ("schema_types.c", "(v <= (i64)1 << 53 && v >= -((i64)1 << 53))", "(v <= (i64)1 << 62 && v >= -((i64)1 << 62))"),
    ("schema_types.c", "(f < 9.2e18 && f > -9.2e18 && (i64)f == v)", "false"),
    ("schema_types.c", "depth > MAX_DEPTH", "depth > 2"),
    ("schema_types.c", "if (!field_of(fs, c->keys[i])) return false;", ";"),
    ("schema_types.c", "if (a->k != b->k) return json_type();", "if (a->k != b->k) return a;"),
    ("schema_types.c", "if (def) s[i] = def();", "if (0) s[i] = def();"),
    ("schema_types.c", "if (strEq(p->a, a->name) && strEq(p->b, b->name)) return true;", "if (strEq(p->a, a->name)) return true;"),
    ("schema.c", "if (p->size) sparse_rebuild(p, p->size);", ""),
    ("schema.c", "if (json_field(row, name) != v) continue;", ""),
    ("schema.c", "if (!row || place_get(&f->at, recs[i].id).off != recs[i].off) continue;", "if (!row) continue;"),
    ("schema.c", "if (r->id > f->max) f->max = r->id;", "if (r->row && r->id > f->max) f->max = r->id;"),
    ("schema.c", "if (from && column_gets(d, f, to->name) != to) from = 0;", ""),
    ("schema.c", "cp->wider = !strEq(from->type, to->type) || st_named(from->t);", "cp->wider = !strEq(from->type, to->type);"),
    ("schema.c", "if (a && b && a->rows > 0 && b->rows > 0)", "if (a && b && a->rows > 0)"),
    ("schema.c", "bool renamed = nfresh == 1 && !fresh->was && orphans == 1;", "bool renamed = nfresh == 1 && !fresh->was;"),
    ("schema.c", "!(d->was && from_named(j, d->was)) && ", ""),
    ("schema.c", "!unfilled[i] || offered[i] ||", "!unfilled[i] ||"),
    ("schema.c", "if (to->was && col_named(f, to->was) && !any_reads(mine, to->was)) continue;", ""),
    ("schema.c", "if (!any_assigns(mine, d, to->name, true) && !any_assigns(mine, d, to->name, false))", "if (1)"),
    ("schema.c", "c->unique ? \" unique\" : \"\"", "\"\""),
    ("schema.c", "!others_change(j->c, what)) return true;\n    }\n    for", "true) return true;\n    }\n    for"),
    ("schema.c", "table_set_last(j->from[i]->to, j->from[i]->max)", "(void)0"),
    ("schema.c", "tables_migrating = true;", ""),
    ("schema.c", "if (!row) continue; // deleted", "if (!row) failc(\"gone\"); // deleted"),
    ("schema.c", "tx_commit(); // nothing", "; // nothing"),
    ("schema.c", "if (stored > 0) run_once(j, m);", "run_once(j, m);"),
    ("schema.c", "    check_unique(j, m, m->table);\n", ""),
    ("schema.c", "for (i64 i = 0; i < j->p->ntables; i++) check_unique(j, m, j->p->tables[i]);", ""),
    ("schema.c", "for (; i < far->len && (i64)list_get(far, i) < 0; i++)", "for (; 0;)"),
    ("schema.c", "sortList(far, (Desc *)&number, 0);", ""),
    ("schema.c", "keep = keep || f->plan->changed || (c->stored->version == 0 && f->rows > 0);", "keep = keep || f->plan->changed;"),
    ("schema.c", "same_content(path, strCat(prefix, o))", "false"),
    ("schema.c", "for (i64 i = 2; has((Str **)names->data, names->len, name); i++)", "for (i64 i = 2; 0; i++)"),
    ("schema.c", "    data_check(c->path);\n", ""),
    ("schema.c", "for (i64 i = 0; i < c->stored->migrated.n; i++) ran.m[ran.n++] = c->stored->migrated.m[i];", ""),
    ("schema.c", "if (j->problems.n) return;", ""),
    ("schema.c", "if (strEq(list[i], s)) return true;", "if (str_startswith(list[i], s)) return true;"),
    ("schema.c", "same_table = false;\n        }\n        if (from->have", "\n        }\n        if (from->have"),
    ("schema.c", "    journal_kill(\"planned\");\n", ""),
    ("schema.c", "Str *tmp = strCat(path, S(\".keep\")), *to", "Str *tmp = strCat(prefix, name), *to"),
    ("schema.c", "    i64 r = sys_fsync(out);", "    i64 r = 0;"),
    ("schema.c", "filling.types[filling.n++] = d->row", "filling.types[0] = d->row"),
    ("schema.c", "v->parent = out, v->at = c->at;", ""),
]


def main():
    parts = sys.argv[1:] or ["cases"]; box = tempfile.mkdtemp(prefix="mutants-"); missed = []
    only = os.environ.get("ONLY")
    for i, (name, old, new) in enumerate(MUTANTS):
        if only and str(i) not in only.split(","): continue
        rt = Path(box, f"rt{i}"); rt.mkdir()
        for f in RT.glob("*.c"): shutil.copy(f, rt)
        s = (rt / name).read_text(); assert s.count(old) >= 1, (name, old)
        (rt / name).write_text(s.replace(old, new, 1))
        h = f"{box}/h{i}"; r = subprocess.run(["sh", str(HERE / "schema_build.sh"), h], env={**os.environ, "RT": str(rt), "MORE": "-w"}, capture_output=True, text=True)
        if r.returncode: print(f"{i}: DOES NOT COMPILE {old[:70]}\n{r.stderr[:600]}", flush=True); continue
        found = []
        for p in parts:
            r = subprocess.run([sys.executable, str(HERE / "test_schema.py"), *p.split(",")], env={**os.environ, "HARNESS": h, "SHOW": "0"}, capture_output=True, text=True)
            last = (r.stdout.strip().split("\n") or [""])[-1]
            if r.returncode: found.append(f"{p}: {last if last.startswith('SCHEMA') else r.stderr.strip()[-200:]}")
        if not found: missed.append(i)
        print(f"{i}: {'; '.join(found) or 'NOT NOTICED'}   <- {' '.join(old.split())[:90]}", flush=True)
        shutil.rmtree(rt); os.remove(h)
    shutil.rmtree(box); print(f"{len(MUTANTS)} mutants, not noticed: {missed}")


main()
