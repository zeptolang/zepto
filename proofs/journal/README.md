# The journal of one thread

What the service keeps in `tables.jsonl`, and what clients may rely on. The code: `native/rt/journal.c`, the lines of a turn in
`native/rt/jproc.c` (`jproc.c:jproc_keep`, `jproc.c:jproc_write`), and `tx_commit` in `native/rt/table.c`. The promises: `SPEC-ops.md`, "Durability" and "The file is written anew".

**Check everything:** `sh proofs/journal/check.sh` (10 s). It fails, too, when a theorem or a small run says something else than `claims.txt`. **Compare with the real C code:** `sh proofs/journal/tie/run.sh`.

## How it works

`Model.lean` writes the functions of `journal.c` that change the file down once more, one system call after another: `journalWrite`,
`dataSync`, `compact`, `dataOpen`. What such a function does next depends only on whether the call before it succeeded. Around them is a
disk that forgets and tears writes (`File`, `power`), and a server that sends answers (`step`). `tie/` lets the real C code run on a
simulated disk and checks that it makes the same calls in the same order and ends with the same variables and tables. So the
theorems are about the code, and **a change of `journal.c` that is not made in `Model.lean` too makes `tie/run.sh` fail.**

**The lines of a turn.** While the loop is in a turn, a line is only kept in memory, and `data_sync` writes all of them with one `write` before its fsync. `Way` in the model says what happens to each line:
`keep`, `flush` (too many are kept: those go out first) or `direct` (it is written at once, behind those that are kept). The theorems hold for any choice, for each line anew. The one `write` of many lines
stands in the model as one `write` for each line, of which one may fail, with or without a piece of it: a real one that ends early, fails or is killed has written some whole lines and perhaps a piece of the
next. After it has failed, `keptLost` holds until `data_sync`: no line is taken (503), and `data_sync` tells all who wait, as after an fsync that failed.

| file | what |
|---|---|
| `Model.lean` | the code, the disk, the server: read this first |
| `Theorems.lean` | the theorems, for any changes, failures, kills and power losses |
| `Today.lean` | a turn whose write ends early, and one that is killed in it; for each of the fixes a run that goes wrong without it; that the assumptions are needed; that the theorems are not empty |
| `Small.lean`, `SmallMain.lean`, `Walk.lean` | a program that goes through all small runs and prints the shortest one that goes wrong |
| `Replay.lean`, `ReplayMain.lean`, `tie/` | the comparison with the C code |
| `claims.txt` | what the main theorems say, the definitions that they use, and the small runs with the number of their states: written by `check.sh`, compared by it |

## The theorems

| theorem | in words | code | tied by |
|---|---|---|---|
| `told_stays` | Whatever an answer, or a request to another service (`fetch`), could know of is still in the tables whenever the program runs, in the same order | `journal_write`, `data_sync`, `journal_compact`, `data_open` | `tie/run.sh`: calls, variables, tables after every step |
| `refused_stays` | A change in `refused` is not there, and does not come back: its request may be told so (500, 503) | the same, and `web.c`, see *in doubt* below | the same |
| `was_there` | The tables are always the beginning of a state that the service had | the same | the same |
| `starts_again` | The file can always be read, holds all that was told, and the program starts with exactly what it holds | `read_lines`, `data_open` | the same |
| `after_loss` | After a write or an fsync at the end of a turn has failed the tables hold what the disk holds; every answer that waited either knew nothing of what is lost, or its change is not there. That is so for every line of the turn, also for those that the file had taken before the write failed | `data_sync`, `jproc_write`, `reload_tables`, `data_lost` | the same |
| `takes_again` | When no call fails any more, the next `data_sync` leaves nobody waiting, and the change after it is taken and answered, whatever has failed before. That `data_sync` loses the lines of its turn only if writing them had failed already | `journal_write`, `data_sync` | the same |

They are proven for `fixed`: the code with four changes. Without any one of them a promise can be broken (`Today.lean`): `openSyncs` (the start makes last what it has read, and the name of the
file), `cutSyncs` (a cut after a failed fsync is made last, and no line is written before that has worked), `dirSyncs` (a failed fsync of the folder is not ignored), `fetchWaits` (`fetch` waits for the
fsync before its first byte). The first three are in `journal.c`; `tie/journal-fix.patch` is for an older one that does not have them. The fourth is a change of `web.c` and `fetch.c`: **`tie/` has no `fetch`, so for requests to
other services `told_stays` is proven and not compared with the code** (the change has a test of its own, `tests/native/fetch_stored.py`).

**In doubt.** If the cut after a failed fsync fails as well, or the fsync behind the cut, a kill or a power loss can bring the lost lines back (`doubt` in the model). Then neither "stored" nor "did not happen" is true, and
the server must close the connection without an answer; `refused_stays` says nothing about such a change. The server knows the case (`refused_stays`, second half: only while `broken`). `web.c`
asks for it (`web.c:rt_data_in_doubt`) and closes these connections; `tie/` counts the cases (`DOUBT`) and does not look at `web.c`.

## What is assumed

`check.sh` looks up the places that are named here (`file:name`) and fails when one is gone.

| assumption | why it holds, and what happens if not | what fails when it no longer does |
|---|---|---|
| An fsync that says "ok" has stored everything written before it, except lines whose fsync has failed earlier | `journal.c:sys_fsync`: on macOS `F_FULLFSYNC` (the call `fcntl` with the number 51: `journal.c:fd, 51`), on Linux `fsync`; a disk that lies breaks every database | only the place: no test can pull the plug |
| `Repaired`: the program does not end while lines are in the file whose fsync has failed. Three cases: it is killed between a failed fsync and the cut behind it (`journal.c:data_sync`), a few microseconds; **that cut fails as well, and the program is killed before a later one works, which is as long as the disk is bad**; or **the fsync at a start fails, the program ends itself, and a service manager starts it again** | needed: `without_repaired`, `without_repaired''` and `without_repaired'` in this order. Linux forgets which lines it did not store, so the next start cannot know it either, unless the file says up to where it is safe | nothing; `tie/` counts such losses, they are no error there |
| `FrontToBack`, only for `starts_again`: after a power loss no later write of a file is there without the ones before it | needed: `out_of_order`. Then the program refuses to start, and nothing is lost | - |
| Room that is reserved behind the end of the file (`jproc.c:reserve`) changes nothing that a reader or the next start sees; not even after a power loss | `fallocate` with `KEEP_SIZE`, `F_PREALLOCATE`: the length stays | - |
| `rename` is all or nothing; a cut is not overtaken by later writes at the same place | what journaling file systems do | - |
| The folder can be synced | most file systems can. Where the system says that it cannot, the service goes on; then a power loss may bring back the file from before it was written anew | - |
| One program at a time works on a folder | `journal.c:lock_folder` (flock; it ends with the program) | `tests/web/test_crash.py`, `native/rt/test_accept/folder.py` |
| No answer leaves before the fsync that covers what it has seen | `web.c:queue_answer`, `web.c:flush_queued`; in the model it is a part of the step `sync` | `tests/web/test_crash.py`: while an fsync fails, nobody gets 201 |
| A file that was written anew gives the same tables as the lines before | not proven: `journal.c:journal_rewrite` | `tie/`: the tables, last ids included, after every rewriting; `native/rt/test_table/test_journal.py` |
| The text of a line is read as it was written | not proven: json.c | `native/rt/test_table/test_journal.py`, `native/rt/test_accept/exchange.py` |

## What the model leaves out

**Several processes** (`ZEPTO_WORKERS`: the ring, the journal process, readers): all here is about the service without that switch, and `tie/` runs it without. **That the loop ends each turn with `data_sync`** (`web.c:sync_and_flush`):
`tie/` checks that nothing is kept outside of a turn, and plays the turns itself; if the loop forgot the end of one, its requests would wait, and no answer would be wrong. `tests/web/test_turn.py` runs the real
server. A program that ends itself (`jproc.c:jproc_leave`) still writes what is kept: that is the step `sync`, killed before its fsync. The sizes of 256 KB (`KEPT`) and 64 KB (room) are 400 and 128 bytes in `tie/`.

**A connection that ends without an answer** says nothing: after `kill -9` in the write of a turn the lines that had reached the file are there at the next start (`killed_in_the_write`). That is as before, only for more requests at once.

Changing the tables at a start (`schema_change`, `migrate`), `zepto backup` and `repair`, a disk that damages what it has stored, the
tables in memory themselves (indexes, undo): these have tests, not proofs.
