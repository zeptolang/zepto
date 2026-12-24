#!/bin/sh
# mutants.sh [SECONDS=20]     small mistakes in journal.c and jproc.c, one at a time: does the comparison notice each, and by what?
# After run.sh, which builds the rest. A line below: fixed (or today: a journal.c without journal-fix.patch), the name, OLD=>NEW; ~ is a line end.
cd "$(dirname "$0")/.." || exit 2
o=build/tie-$(uname) missed=0 n=0
while IFS='|' read -r base name change; do
    n=$((n + 1))
    sh tie/build.sh "$o" mutant "$base" "$change" </dev/null || exit 1
    said=$("$o/drive-mutant" "$base" 1 "${1:-20}s" 2>/dev/null </dev/null | build/replay | sed -n '/^DIFFERENT/{s/^DIFFERENT, *//;p;q;}' | cut -c1-230)
    [ -n "$said" ] || missed=$((missed + 1))
    printf '%s: %s: %s\n' "$base" "$name" "${said:-NOT NOTICED}"
done <<'END'
fixed|no fsync of the new file before the rename|i64 r = sys_fsync(o.fd);=>i64 r = 0;
fixed|the new file is not removed after a failure|remove_quietly(strCat(journal.path, S(".new")));~=>;~
fixed|the size is not set back after a loss|    journal.size = journal.done_size;~=>
fixed|lost_from is one too small|journal.lost_from = journal.done,=>journal.lost_from = journal.done - 1,
fixed|the last lost line counts as stored|no <= journal.lost_to=>no < journal.lost_to
fixed|reading back reads the whole file|journal_read(journal.path, journal.size,=>journal_read(journal.path, -1,
fixed|done_size is not set after writing the file anew|journal.size = journal.done_size = n,=>journal.size = n,
fixed|the numbers do not go on after a loss|    journal.seq++; // what is=>    // what is
fixed|done_size is not set by an fsync|journal.done = journal.seq, journal.done_size = journal.size;~        return=>journal.done = journal.seq;~        return
fixed|the start does not cut half a line|sys_truncate(journal.fd, size); // a half-=>sys_call(62, 199, journal.fd, size, 0, 0, 0, 0); // a half-
fixed|the last ids are lost when the file is written anew|", %d]]\n", table_last(t))=>", %d]]\n", table_last(t) * 0)
fixed|the position stays behind after a cut|r = sys_call(62, 199, fd, size, 0, 0, 0, 0);=>
fixed|a write that writes nothing is a success|if (w == 0) return E_SHORT;=>if (w == 0) return 0;
fixed|a short write is not continued|p += w, n -= w;=>n = 0;
fixed|an interrupted fsync is a failure|} while (r == -E_INTR);~    return rec_io(r < 0 ? r : 0);~}~~i64 sys_rename=>} while (0);~    return rec_io(r < 0 ? r : 0);~}~~i64 sys_rename
fixed|the new file is not emptied when it is opened|L_CREAT | L_TRUNC | L_WRONLY=>L_CREAT | L_WRONLY
fixed|the tables are not emptied before they are read back|tables_reset();~        Loading=>Loading
fixed|the start keeps the old length after writing the file anew|if (mostly_history()) whole = journal_rewrite=>if (mostly_history()) journal_rewrite
fixed|an empty line does not count in the length of the file|        }~        *whole += n;=>            *whole += n;~        }
fixed|a big table: what went out before does not count|if (o.b.n >= 200) put_out(&o);=>if (o.b.n >= 200) { write_fully(o.fd, o.b.p, o.b.n); o.b.n = 0; }
fixed|a repair is tried while lines wait|(journal.done != journal.seq || !repair())=>!repair()
fixed|repair: the fsync before the cut|if (cut_file(journal.size)) journal.broken = sync_file(journal.fd, journal.path) != 0;=>if (!sync_file(journal.fd, journal.path)) journal.broken = !cut_file(journal.size);
fixed|repair: no fsync|if (cut_file(journal.size)) journal.broken = sync_file(journal.fd, journal.path) != 0;=>if (cut_file(journal.size)) journal.broken = false;
fixed|broken is not set when the cut fails|return jproc_cut(size), true;~    journal.broken = true;=>return jproc_cut(size), true;
fixed|no cut after a failed write|cut_file(journal.size); // before a text=>// before a text
fixed|done is not set after writing the file anew|journal.done_size = n, journal.done = journal.given = journal.seq;=>journal.done_size = n;
fixed|500 in the place of 503|if (r == E_LOST) return -2;~        if (r == E_GONE &&=>if (r == E_LOST) return -1;~        if (r == E_GONE &&
fixed|the start forgets which migrates have run|journal.header = 0, journal.migrated = s->migrated;=>journal.header = 0;
fixed|the start does not make the name last|if (!e) e = sync_folder(path);~=>
fixed|the start goes on after a failed fsync|e = sync_file(journal.fd, path);~    if (!e) e = sync_folder=>sync_file(journal.fd, path), e = 0;~    if (!e) e = sync_folder
fixed|a failed fsync of the folder is ignored|rt_err_str(rt_sprintf("cannot store the data: %s\n", e));~        sys_exit(1);=>rt_err_str(rt_sprintf("cannot store the data: %s\n", e));
fixed|no repair right after a loss|    repair(); // before anybody=>    // before anybody
fixed|turn: a failed write of the lines counts as stored|if (r < 0) e = path_error("write", journal.path, r);~    if (!e) e = sync_file=>if (!e) e = sync_file
fixed|turn: the fsync comes, but the lines are not written before it|void jproc_turn(bool on) {~    if (!on || !kept.on) jproc_write();=>void jproc_turn(bool on) {~    if (!on) kept.n = 0;
fixed|turn: the lines are written twice|    else kept.n = 0;~    return r;=>    return r;
fixed|turn: after a failed write the next line is taken|if (kept.lost) return E_LOST;=>if (kept.lost) kept.lost = kept.n = 0;
fixed|turn: a failed write is forgotten at once|if (r < 0) kept.lost = r;=>if (r < 0) kept.n = 0;
fixed|turn: a line that is written at once overtakes those that are kept|return jproc_write() < 0 ? E_LOST : E_GONE; // nothing before it=>return E_GONE; // nothing before it
fixed|turn: too many lines, and those before them are lost|if (n > KEPT - kept.n && jproc_write() < 0) return E_LOST;=>if (n > KEPT - kept.n) kept.n = 0;
fixed|turn: a file written anew gets the kept lines once more|    kept.n = kept.lost = 0; // it holds them, or they are lost=>    kept.lost = 0;
fixed|turn: after a loss the lost lines are written after all|P.at = P.last_end, P.dead_error = 0;~    kept.n = kept.lost = 0;=>P.at = P.last_end, P.dead_error = 0;
fixed|turn: lines are kept when the loop is in no turn|if (rec_on || !kept.on || P.fd < 0)=>if (rec_on || P.fd < 0)
fixed|turn: it does not end with data_sync|    kept.on = on;=>    kept.on = kept.on || on;
END
echo "$n mutants, $missed not noticed"
[ $missed = 0 ]
