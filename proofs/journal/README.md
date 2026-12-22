# The journal of one thread

What the service keeps in `tables.jsonl`, and what clients may rely on. The code: `native/rt/journal.c`, and `tx_commit` in
`native/rt/table.c`. The promises: `SPEC-ops.md`, "Durability" and "The file is written anew".

**Check everything:** `sh proofs/journal/check.sh` (15 s). **Compare with the real C code:** `sh proofs/journal/tie/run.sh`.

## How it works

`Model.lean` writes the functions of `journal.c` that change the file down once more, one system call after another: `journalWrite`,
`dataSync`, `compact`, `dataOpen`. What such a function does next depends only on whether the call before it succeeded. Around them is a
disk that forgets and tears writes (`File`, `power`), and a server that sends answers (`step`). `tie/` lets the real C code run on a
simulated disk and checks that it makes the same calls in the same order and ends with the same variables and tables. So the
theorems are about the code, and **a change of `journal.c` that is not made in `Model.lean` too makes `tie/run.sh` fail.**

| file | what |
|---|---|
| `Model.lean` | the code, the disk, the server: read this first |
| `Theorems.lean` | the four theorems, for any changes, failures, kills and power losses |
| `Today.lean` | for each of the fixes a run that goes wrong without it; that the assumptions are needed; that the theorems are not empty |
| `Small.lean`, `SmallMain.lean`, `Walk.lean` | a program that goes through all small runs and prints the shortest one that goes wrong |
| `Replay.lean`, `ReplayMain.lean`, `tie/` | the comparison with the C code |

## The theorems

| theorem | in words | code | tied by |
|---|---|---|---|
| `told_stays` | Whatever an answer, or a request to another service, could know of is still in the tables whenever the program runs, in the same order | `journal_write`, `data_sync`, `journal_compact`, `data_open` | `tie/run.sh`: calls, variables, tables after every step |
| `refused_stays` | A change whose request got 500 or 503 is not there, and does not come back | the same | the same |
| `starts_again` | The file can always be read, holds all that was told, and the program starts with exactly what it holds | `read_lines`, `data_open` | the same |
| `after_loss` | After a failed fsync the tables hold what the disk holds; every answer that waited either knew nothing of what is lost, or its change is not there | `data_sync`, `reload_tables`, `data_lost` | the same |

They are proven for `fixed`: the code with the five changes of `tie/journal-fix.patch`. Without them each promise can be broken
(`Today.lean`): `openSyncs` (the start makes last what it has read, and the name of the file), `cutSyncs` (a cut after a failed fsync is made
last, and no line is written before that has worked), `dirSyncs` (a failed fsync of the folder is not ignored), `fetchWaits` (`fetch.c`).

## What is assumed

`check.sh` looks up the places that are named here (`file:name`) and fails when one is gone.

| assumption | why it holds, and what happens if not | what fails when it no longer does |
|---|---|---|
| An fsync that says "ok" has stored everything written before it, except lines whose fsync has failed earlier | `journal.c:sys_fsync`: on macOS `F_FULLFSYNC` (`journal.c:fd, 51`), on Linux `fsync`; a disk that lies breaks every database | only the place: no test can pull the plug |
| `Fair` (1): the program is not killed between a failed fsync and the cut behind it (`journal.c:data_sync`, a few microseconds) | needed: `without_fair`. Linux forgets which lines it did not store, so the next start cannot know it either, unless the file says up to where it is safe | - |
| `Fair` (2), only for `starts_again`: after a power loss no later write of a file is there without the ones before it | needed: `out_of_order`. Then the program refuses to start, and nothing is lost | - |
| `rename` is all or nothing; a cut is not overtaken by later writes at the same place | what journaling file systems do | - |
| The folder can be synced | most file systems can. Where the system says that it cannot, the service goes on; then a power loss may bring back the file from before it was written anew | - |
| One program at a time works on a folder | `journal.c:lock_folder` (flock; it ends with the program) | `tests/web/test_crash.py`, `native/rt/test_accept/folder.py` |
| No answer leaves before the fsync that covers what it has seen | `web.c:queue_answer`, `web.c:flush_queued`; in the model it is the step `leave` | `tests/web/test_crash.py`: while an fsync fails, nobody gets 201 |
| A file that was written anew gives the same tables as the lines before | not proven: `journal.c:journal_rewrite` | `tie/`: the tables, last ids included, after every rewriting; `native/rt/test_table/test_journal.py` |
| The text of a line is read as it was written | not proven: json.c | `native/rt/test_table/test_journal.py`, `native/rt/test_accept/exchange.py` |

## What the model leaves out

Changing the tables at a start (`schema_change`, `migrate`), `zepto backup` and `repair`, a disk that damages what it has stored, the
tables in memory themselves (indexes, undo): these have tests, not proofs.
