# Several cores

What has to hold when several workers answer requests at once, and why the service then still behaves as SPEC.md says: "a route runs
alone and completely". Two designs are proven here:

- **the first one**: a route that changes something holds a lock while it runs. The prototype `native/rt/mc_store.h` with `web.c` on branch `mc-proto` works like that;
- **the one that will be built** (branch `workers`): routes run without a lock on a version that never changes, and only the commit takes a lock.
  Its rules have the numbers of the design's text, which comes into the repository with the code.

**Check everything:** `sh proofs/cores/check.sh` (a minute). It fails, too, when a theorem or a small run says something else than `claims.txt`. **Compare with the real C code:**
`sh proofs/cores/tie/run.sh` (what it can do stands at its beginning). It looks for the prototype in a folder `mc-proto` beside this checkout, or in `RUNTIME=`, and for the programs that limit memory
(`bin/memcap`) and use the Linux container (`bin/heavy`) there, too; call it by its real path.

## How it works

A *section* is what a route does between two pauses (`fetch`, `send`, `sleep`, its end). `Core.lean` says what **every** design has to respect:
where a section may get into the order of all sections, with which clock, when an answer may leave, what may be cut off after a
failure (`Move`). `core` proves that this is enough for everything that is promised (`Right`). A design then only has to show that each of
its steps is one of these moves or none. If the design changes, that part changes and the rest stays.

| file | what |
|---|---|
| `Core.lean` | what a design has to respect, and what is promised: **read this first** |
| `CoreProof.lean`, `CoreSent.lean`, `CoreTold.lean` | the proof of `core`; what a client can observe: `real_time`, `same_connection`, `in_order` |
| `Commit.lean` | **the design that will be built**, step by step, with a switch for each of its rules |
| `CommitProof.lean`, `CommitInv.lean`, `CommitSteps.lean`, `CommitKept.lean`, `CommitRight.lean` | it follows the core: `commit_right`; who has the right of way gets through: `way_wins`; `late_only`, `excused_by` |
| `CommitTold.lean` | what its clients can observe, and which clock a section has read (`clock_read`) |
| `CommitAlive.lean`, `CommitAlone.lean` | it answers: `commit_leaves`, `never_stuck`, `alone_answers`; no 500 without a failure: `no_refusal`; no answer is left out: `commit_no_gap` |
| `CommitNeeded.lean` | for each rule and each assumption about the runtime a run that goes wrong without it; two runs in which much happens |
| `Model.lean`, `Lock.lean`, `Needed.lean`, `Alive.lean` | the same for the first design: `lock_right`, `without_...`, `answers_leave` |
| `Reclaim.lean` | old versions are freed only when nobody reads them: `Reclaim.safe`, and how the prototype breaks it |
| `Explore.lean`, `Cases.lean`, `CommitCases.lean`, `Main.lean` | a program that goes through all small cases and prints the shortest run that goes wrong |
| `Replay.lean`, `ReplayMain.lean`, `tie/` | the comparison with the C code |
| `claims.txt` | what all main theorems say, the definitions that they use, and the small runs with the number of their states: written by `check.sh`, compared by it |

## What is promised, for any program, any number of workers and connections, and any crash, power loss or failed fsync

| part of `Right` | in words | code of the prototype | tied by |
|---|---|---|---|
| `serial` | There is one order in which a single thread would have given exactly these answers and these tables | snapshots, the lock: `mc_store.h:mc_begin`, `mc_store.h:mc_need`, `mc_store.h:mc_commit`, `mc_store.h:mc_publish` | `tie/`: the schedule, `X-Pos` |
| `orderly` | A client cannot tell it from a single thread: what had left the service when a section began stands before it | `web.c:work`, `mc_store.h:mc_batch` | `tie/`: histories with times |
| `clock` | The clock never goes back along this order, but for E1 below | `mc_store.h:mc_clock_read`; for reading routes only in the design, **not in the prototype** | `tie/` counts the violations |
| `told` | What anybody has seen is never taken back | `web.c:queue_answer`, `web.c:flush_queued` | `tie/`: kills |
| `asked`, `once`, `sent` | Every answer belongs to a request; nothing leaves twice and nothing counts twice (a run may be thrown away and begin again); a route goes on only when what it sent before its pause has left | `mc_store.h:mc_effect`, `mc_store.h:mc_once_more` | `tie/twice.py`, `tie/`: histories |
| `refused` | 500 and 503 mean that the section did not happen. What its route did before a pause (`fetch`, `send`, `sleep`) had been stored before that, and stays | the design; the prototype stops at a failed fsync | explored and proven only |

And beyond `Right`: the answers of a connection leave in the order of its requests, 500 included (`in_order`); a request that was sent behind another one on the
same connection sees its changes (`same_connection`), and gets no answer while an earlier one is missing, as long as no worker dies and the service is not killed (`commit_no_gap`); the time that a route stores or tells
is never older than its section (`clock_read`); every section can take its next step, also after a failed fsync (`never_stuck`).

**Two promises with conditions.** `alone_answers`: a section that is to begin, or to begin again, can always come to its end, and its answer can leave, by its own steps and those of the journal process alone, however much
time passes before each of them. There, the earlier answers of its connection have left, and nobody else holds the right of way or stands in the middle of a commit. Who does hold one of these can stop others: a commit for
its few steps; the right of way, until its run is over, everybody who needs it himself or wants to change what it has reserved. In one order of these steps the answer is a 500: an fsync has failed, and a section after a pause
takes the right of way before the service has stepped back (14). `no_refusal`: without a failed fsync nobody gets a 500 because of other requests, if no route that the compiler marks as reading changes anything
(`hreads`, see the assumptions).

**E1, the one difference to a single thread.** A section that has the right of way, or runs for more than 5 ms, keeps its clock although a later time was already
given out. It may store a time that is earlier than one that others have seen. A slow *reading* route may also tell a time and not show a change of an earlier
time. `excused_by`: nobody else does that.

**Not promised:** that a request is answered in any case, or in what time. A connection can break and a worker can die; the theorems say that the next steps exist and lead to an answer, not that somebody is awake to
do them. How often a run begins again while others change what it looks at is not limited here: in the design it asks for the right of way after two attempts.

## The rules of the design that will be built, and what goes wrong without each (`CommitNeeded.lean`)

Three words of the design: *the right of way* (9): one run at a time that nobody may overtake: what it looks at is reserved, and who wants to change that has to wait. `closing` (12): set while a commit compares
clocks; reading runs that want a place wait for it. `stored` (8): the number of the newest version that the disk has; answers wait for it.

| rule | switch | without it |
|---|---|---|
| 1 | `ownNewest` | a client that sends two requests at once misses its own change |
| 4 | `forwardChecks` | a sum of an old and a new row |
| 4, 12 | `ownTime` | a run that has moved forward tells a time before the change it shows |
| 6 | `commitChecks` | an update is lost |
| 8, 11 | `waits` | a client, or another service, hears of a change that a power loss takes back |
| 9 | `reservedHolds`, `reservesFirst` | an update is lost |
| 9 | `wayFirst` | a route that has sent a request to another service is refused at its end |
| 9, E1 | `wayLate` | the same, because of its clock |
| 11 | `sentFirst` | a route goes on, and what it does counts, although what it sent before never left |
| 12 | `clockChecks`, `closingWaits`, `gaveStays`, `timeChecks`, `timeGrows` | a reader says 12:01 and does not show the row of 12:00 |
| 14 | `backChanges` | a sum with a change that is lost |
| "Every failure and its end" | `startWrites` | a start after a failed fsync shows changes that the next power loss takes away |

The first design has nine rules of the same kind (`Needed.lean`, `Rules` in `Model.lean`).

## What is assumed

`check.sh` looks up the places that are named here (`file:name`) and fails when one is gone. What only the branches `mc-proto` and `workers` have is looked up as soon as it is here.

| assumption | why it holds, and what happens if not | what fails when it no longer does |
|---|---|---|
| **The runtime notes everything that a run looks at** (`Honest.notes`), rule 3 | not built yet. Needed: `without_notes`, a lost update | not there yet. Proposal: run each route of the tests a second time on tables in which everything that it did not note is changed; the answer must be the same |
| **It knows how fine a route reads the clock** (`Honest.clock`), rule 12 | not built yet. Needed: `without_clock` | the same with another time of the same second or millisecond |
| **A change touches nothing that it does not name** (`Lawful`): an index, a last id, a cascade are things of their own | not built yet. Needed: `without_lawful`. If the tables forget something, one thread with these tables does, too | the comparison of the tables with those of one thread, as `tie/` does it for the prototype |
| A route that the compiler marks as reading (`web.c:ROUTE_READS`) changes nothing (`hreads`; the first design, and `no_refusal` of the new one) | `web.zepto:ReadCheck`. Needed: `without_reads`. In the new design every other theorem holds without it: a wrong mark costs a second run, and a 500 after a pause | nothing: the prototype notices a mistake (`mc_store.h:mc_write`) and runs the route again, which is right only before its first pause |
| A version never changes | first design: the copied trees of `mc_store.h`, not proven | `tie/`: the tables of every version after every step; mutants `index`, `row`, `ids` |
| What happens under the lock happens at one moment for all others, and every step of the model does | the order of memory: see the seam below | `tests/workers/` on branch `workers` (lock, versions, clock, lost ranges), `Reclaim.lean` for `mc_store.h:mc_begin` |
| A worker does one thing at a time | the model lets every connection run by itself, which allows more orders, not fewer | - |
| A section reads the clock once | rule 12 gives a run one value, for its first 5 ms. **A section that runs longer can read two times; then no single moment explains it, and `serial` does not cover it.** That belongs to E1 | - |
| The clock never goes back | the model has only a clock that grows. If the system's clock is set back, the time of a version stays (12), and runs that read the clock are refused until they get the right of way: slow, but the order holds | - |
| Nobody is killed between a failed fsync and the cut behind it (`Fair`; **only the first design**) | needed: `without_fair`. In the new design a start writes again what lies behind the safe place (`startWrites`), for which the file has to name that place | - |
| The disk, and one program for each folder | as in `../journal/README.md`; here a batch is stored from front to back | the same tests |
| What comes from outside (a request, the answer of another service, a random number) is part of the request | the model cannot tell it apart; a run that is repeated has to get the same again | not there yet; `tie/twice.py` for what leaves |

## What the model leaves out, and the seam to the exploration of single steps

- **The order of memory** of ARM64 and x86-64. The model takes every access as happening at one moment for all. For the numbers that
  decide (`cur`, `stored`, the announcements, the times given out, `closing`, the lock) the code uses `__ATOMIC_SEQ_CST` and acquire/release, for which such an order
  exists. What stands behind them (the nodes of a version, the text in the journal buffer) has to be complete before its number is
  seen: that is what `tests/workers/explore.py` on branch `workers` shows, under the rules of C11. `Reclaim.lean` is the one step that both cover.
- **Rules without a switch:** 2, 3, 7 and 16 are steps of the model. One step is stricter than the design: a run with the right of way that has changed nothing goes through the lock here, too (7 says that it needs none). Left out are 5 (`print`), 10 (files), 13 (`every`), 15 (freeing: only `Reclaim.lean`, for the prototype), 17 (clients that have gone). Of 6: room in the ring and on the disk. Of 8: versions
  without a line in the journal. Of 9: the queue for the right of way, and that a run asks for it after two attempts. Of 11: the rows that a waiting route still points to.
- **Globals** are things like rows, but a new start of the service empties them. For a service with globals the theorems speak of the time from one start to the next. That a failing route keeps
  its changes of globals (7) is not modelled.
- 503 and limits of time; connections that break; the death of the journal process; "add 1" to a counter without a conflict.
- **Requests that a worker passes to another one,** and the 502 when that one dies: this 502 may stand for a change that counts, so it does *not* mean that it did not happen.
- A new start whose own fsync fails; writing the file anew while several workers run (for one thread: `../journal/`); tables that a crash in the middle of a commit has damaged (the design then starts the whole service again).
- In the model the next request of a connection waits for a 500 before it. In the design it may run already; it then sees no more than if the refused one had never been sent.

## The comparison with the C code

`tie/` ties the **first** design to the prototype: A, the real store under random schedules, where every step is made in the model too and all versions are compared; B, a whole server with
parallel clients, kills and requests to another service, where a program looks for the order that explains every answer. Four mistakes of the prototype are known (`tie/run.sh`), `tie/mc_store-fix.patch`
repairs them. `run.sh mutants` puts small mistakes into the repaired store and checks that A or B notices. (One change is not in that list, because it does no harm in the repaired store, and neither A nor B notices it: `mc_begin` without its second look at the version that is shown.) **The new design is not tied yet:** its commit is not written in C. B then needs only the header
`X-Pos` from it, the place of each request in the order (the prototype gives it with `ZEPTO_MC_POS=1`), and `RUNTIME=`; A needs `Commit.lean` instead of `Model.lean` in `Replay.lean`, and a line for every commit (what was noted, what was changed, the time).

**When the design changes:** change `Commit.lean`; `check.sh` then says which step no longer is a move. A new rule gets a switch, a case in `CommitCases.lean` that shows the shortest run without it, and that run
in `CommitNeeded.lean`.
