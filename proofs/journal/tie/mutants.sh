#!/bin/sh
# mutants.sh [SECONDS=20]     small mistakes in journal.c, one at a time: does the comparison notice each, and by what?
# After run.sh, which builds the rest. A line below: today or fixed (with journal-fix.patch), the name, OLD=>NEW; ~ is a line end.
cd "$(dirname "$0")/.." || exit 2
o=build/tie-$(uname) missed=0 n=0
while IFS='|' read -r base name change; do
    n=$((n + 1))
    sh tie/build.sh "$o" mutant "$base" "$change" </dev/null || exit 1
    said=$("$o/drive-mutant" "$base" 1 "${1:-20}s" 2>/dev/null </dev/null | build/replay | sed -n '/^DIFFERENT/{s/^DIFFERENT, *//;p;q;}' | cut -c1-230)
    [ -n "$said" ] || missed=$((missed + 1))
    printf '%s: %s: %s\n' "$base" "$name" "${said:-NOT NOTICED}"
done <<'END'
today|no fsync of the new file before the rename|i64 r = sys_fsync(o.fd);=>i64 r = 0;
today|the new file is not removed after a failure|remove_quietly(strCat(journal.path, S(".new")));~=>;~
today|the size is not set back after a loss|    journal.size = journal.done_size;~=>
today|lost_from is one too small|journal.lost_from = journal.done,=>journal.lost_from = journal.done - 1,
today|the last lost line counts as stored|no <= journal.lost_to=>no < journal.lost_to
today|broken is not set after a loss|journal.done = journal.seq, journal.broken = true;=>journal.done = journal.seq;
today|broken is not set when the cut fails|return true;~    journal.broken = true;=>return true;
today|no cut after a failed write|if (e) {~        cut_file(journal.size);=>if (e) {
today|no cut after a failed fsync|cut_file(journal.done_size);=>
today|reading back reads the whole file|journal_read(journal.path, journal.size,=>journal_read(journal.path, -1,
today|done is not set after writing the file anew|journal.size = journal.done_size = n, journal.done = journal.seq;=>journal.size = journal.done_size = n;
today|done_size is not set after writing the file anew|journal.size = journal.done_size = n,=>journal.size = n,
today|the numbers do not go on after a loss|    journal.seq++; // what is=>    // what is
today|done_size is not set by an fsync|journal.done = journal.seq, journal.done_size = journal.size;~        return=>journal.done = journal.seq;~        return
today|no fsync for the line that proves the disk|if (!e && was) e =>if (0) e =
today|the start does not cut half a line|sys_truncate(journal.fd, size); // a half-=>sys_call(62, 199, journal.fd, size, 0, 0, 0, 0); // a half-
today|500 in the place of 503|return was ? -2 : -1;=>return -1;
today|the last ids are lost when the file is written anew|", %d]]\n", table_last(t))=>", %d]]\n", table_last(t) * 0)
today|the position stays behind after a cut|r = sys_call(62, 199, fd, size, 0, 0, 0, 0);=>
today|a write that writes nothing is a success|if (w == 0) return E_SHORT;=>if (w == 0) return 0;
today|a short write is not continued|p += w, n -= w;=>n = 0;
today|an interrupted fsync is a failure|} while (r == -E_INTR);~    return rec_io(r < 0 ? r : 0);~}~~i64 sys_rename=>} while (0);~    return rec_io(r < 0 ? r : 0);~}~~i64 sys_rename
today|the new file is not emptied when it is opened|L_CREAT | L_TRUNC | L_WRONLY=>L_CREAT | L_WRONLY
today|a line is written although the cut before it failed|if (was && !cut_file(journal.size)) return -2;=>if (was) cut_file(journal.size);
today|the tables are not emptied before they are read back|tables_reset();~        Loading=>Loading
today|a row whose deletion is read back stays|else if (t) table_drop(t, recs[i].id);=>else if (t) {}
today|the start keeps the old length after writing the file anew|if (mostly_history()) whole = journal_rewrite=>if (mostly_history()) journal_rewrite
today|an empty line does not count in the length of the file|        }~        *whole += n;=>            *whole += n;~        }
today|the start forgets which migrates have run|journal.lines = l.lines, journal.migrated = s->migrated;=>journal.lines = l.lines;
today|a big table: what went out before does not count|if (o.b.n >= 200) put_out(&o);=>if (o.b.n >= 200) { write_fully(o.fd, o.b.p, o.b.n); o.b.n = 0; }
fixed|a repair is tried while lines wait|(journal.done != journal.seq || !repair())=>!repair()
fixed|repair: the fsync before the cut|if (cut_file(journal.size)) journal.broken = sync_file(journal.fd, journal.path) != 0;=>if (!sync_file(journal.fd, journal.path)) journal.broken = !cut_file(journal.size);
fixed|repair: no fsync|if (cut_file(journal.size)) journal.broken = sync_file(journal.fd, journal.path) != 0;=>if (cut_file(journal.size)) journal.broken = false;
fixed|the start does not make the name last|    if (r >= 0) r = sync_folder(path);~=>
fixed|the start goes on after a failed fsync|if (r >= 0) r = sys_fsync(journal.fd);=>if (r >= 0) sys_fsync(journal.fd);
fixed|a failed fsync of the folder is ignored|rt_errno_text(-r)));~        sys_exit(1);~    }~    return o.n;=>rt_errno_text(-r)));~    }~    return o.n;
fixed|no repair right after a loss|    repair();~    journal.losses++;=>    journal.losses++;
END
echo "$n mutants, $missed not noticed"
[ $missed = 0 ]
