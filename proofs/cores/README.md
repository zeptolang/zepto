# Several cores

What has to hold when several workers answer requests at once, and why the service then still behaves as SPEC.md says: "a route runs
alone and completely". The code: the prototype `native/rt/mc_store.h` with `web.c` on branch `mc-proto`; the product branch `workers` follows.

**Check everything:** `sh proofs/cores/check.sh` (50 s; `proofs/journal/check.sh` once before). **Compare with the real C code:**
`sh proofs/cores/tie/run.sh`.

## How it works

A *section* is what a route does between two pauses (`fetch`, `send`, `sleep`, its end). `Core.lean` says what **every** design has to respect:
where a section may get into the order of all sections, with which clock, when an answer may leave, what may be cut off after a
failure (`Move`). `core` proves that this is enough for everything that is promised (`Right`). A design then only has to show that each of
its steps is one of these moves or none. If the design changes, that part changes and the rest stays.

| file | what |
|---|---|
| `Core.lean` | what a design has to respect, and what is promised: read this first |
| `CoreProof.lean`, `CoreTold.lean` | the proof of `core` |
| `Model.lean` | the first design, step by step, with a switch for each of its rules |
| `Lock.lean` | the first design follows the core: `lock_right` |
| `Needed.lean` | for each rule a run that goes wrong when only this rule is off; a run in which much happens |
| `Alive.lean` | no answer gets stuck: `answers_leave` |
| `Reclaim.lean` | old versions are freed only when nobody reads them: `Reclaim.safe`, and how the prototype breaks it |
| `Explore.lean`, `Cases.lean`, `Main.lean` | a program that goes through all small cases and prints the shortest run that goes wrong |
| `Keeper*.lean` | the second design (routes propose, one keeper accepts): explored only, no theorem; it was given up |
| `Replay.lean`, `ReplayMain.lean`, `tie/` | the comparison with the C code |

## What is promised (`Right`), for any program, any number of connections, and any crash, power loss or failed fsync

| part | in words | code | tied by |
|---|---|---|---|
| `serial` | There is one order in which a single thread would have given exactly these answers and these tables | snapshots, the lock: `mc_begin`, `mc_need`, `mc_commit`, `mc_publish` | `tie/`: the schedule, `X-Pos` |
| `orderly` | A client cannot tell it from a single thread: what had left the service when a section began stands before it | `work` in web.c (`c->qhead`), `mc_batch`: `cur` before `durable` | `tie/`: histories with times |
| `clock` | The clock never goes back along this order | `mc_clock_read`; for reading routes only in the design, **not in the prototype** | `tie/` counts the violations |
| `told` | What anybody has seen is never taken back | `mc_batch`: shown after the fsync; `queue_answer`, `flush_queued` | `tie/`: kills |
| `once` | Nothing leaves twice, nothing runs twice | `mc_effect`, `mc_once_more` | `tie/twice.py` |
| `refused` | 500 and 503 mean that it did not happen | the design; the prototype stops at a failed fsync | explored and proven only |

## The rules, and what goes wrong without each (`Needed.lean`)

| rule | without it |
|---|---|
| `nextWaits`: the next request of a connection starts when its last answer has left | a client that sends two requests at once misses its own change |
| `clockLocked`: a route that changes something reads the clock under the lock | rows with later ids have earlier times |
| `clockCapped`: a route on a snapshot never gets a later clock than the first change that is not in the snapshot | a reader says 12:01 and does not show the row of 12:00 |
| `effectWaits`: `fetch` and `send` wait for the disk as answers do | another service hears of an order that a power loss takes back |
| `tryStops`: a first run on a snapshot stops before `fetch` and `send` | they happen twice |
| `curFirst`: a snapshot is shown before its number is announced | a client misses its own change |
| `lossKept`: every loss is remembered until all answers from before it are settled | a slow worker sends 200 for a lost change |
| `openSyncs`, `cutSynced` | see `../journal/README.md` |

## What is assumed

| assumption | where it comes from, and what happens if not |
|---|---|
| `hreads`: a route that the compiler marks as reading (ROUTE_READS) changes nothing | `ReadCheck` in the compiler. Needed: `without_reads`. The runtime notices a mistake (`mc_write`) and runs the route again, which is right only before its first pause; after one it should fail with 500 instead |
| A snapshot never changes | the copied trees of `mc_store.h`: not proven, compared after every step by `tie/` |
| A worker does one thing at a time | the model lets every connection run by itself, which allows more orders, not fewer |
| A section reads the clock once | two readings in one section can show that two routes overlapped (1, 3 in one and 2 in the other) |
| The clock itself never goes back | as in the service with one thread: a clock that is set back is seen by programs |
| The disk | as in `../journal/README.md`; here a batch is stored from front to back |

## What the model leaves out, and the seam to the exploration of single steps

- **The order of memory** of ARM64 and x86-64. The model takes every access as happening at one moment for all. For the numbers that
  decide (`cur`, `durable`, the announcements, `lock`) the code uses `__ATOMIC_SEQ_CST` and acquire/release, for which such an order exists.
  What stands behind them (the nodes of a version, the text in the journal buffer) has to be complete before its number is
  seen: that is what the exploration of each lock-free step under the rules of C11 has to show. `Reclaim.lean` is the one step that both cover;
  its list of accesses is the seam: load `cur`, store the announcement, load `cur` again; the writer loads `cur`, then each announcement.
- Sleeping and waking of processes (a bell that is missed). `answers_leave` says that a next step exists, not that somebody is awake to do it.
- Changed global variables, `every`, files, several readings of the clock in one section, the memory that waiting routes still point to.
- Connections that break: an answer that was computed and never arrived. The change stays, as with one thread.
