/-!
# The journal of one thread: `native/rt/journal.c`, and `tx_commit` of `table.c`

The functions that change the data file are written down again here, system call by system call (`Code`): what they do next
depends only on whether the call before succeeded. `tie/` runs the real C code on a simulated disk with the same calls,
failures and crashes, and compares every call, every variable and the tables. So a change of `journal.c` that these
definitions do not follow makes a test fail.

A file is a list of lines. Bytes appear only as `half`, some bytes of a line without its end, and `bad`, a line with its end that
cannot be read.
-/
namespace Journal

/-- One line of the file; the bytes of one that lacks its end (cut off, or zeros where a write was lost); or one whose end is there and
whose bytes are not right. -/
inductive Cell (T : Type)
  | line (t : T)
  | half
  | bad
  deriving Repr, BEq, DecidableEq

/-- Is there the end of a line? -/
def Cell.ends : Cell T → Bool | .half => false | _ => true

/-- `read_lines`: the lines up to the end; bytes after the last line end never happened; a line that cannot be read, with a
line end somewhere behind it, is damage (`none`), and the program refuses to start. -/
def read : List (Cell T) → Option (List T)
  | [] => some []
  | .line t :: r => (read r).map (t :: ·)
  | .half :: r => if r.any Cell.ends then none else some []
  | .bad :: _ => none

/-- A change of the file that no fsync covers yet. -/
inductive FOp (T : Type)
  | app (c : Cell T)
  | cut (n : Nat)
  deriving Repr, BEq, DecidableEq

def FOp.isApp : FOp T → Bool | .app _ => true | _ => false

def FOp.on (l : List (Cell T)) : FOp T → List (Cell T)
  | .app c => l ++ [c]
  | .cut n => l.take n

/-- `start`: the changes that the beginning of the file stands for: header and rows, as `journal_rewrite` writes them (or an
empty file). `cells`: the lines after it, as the running system shows them. `base`: those that the last fsync has made
last; `pend`: what happened since. `lies`: an fsync has failed while a write waited for it, and the system has forgotten that this is not
on the disk: a later fsync says "stored" and does not store it (Linux does so), until it is cut off. `safe`: the beginning is on
the disk. A file that does not exist is one without a beginning and without lines. -/
structure File (T : Type) where
  start : List T
  safe : Bool
  cells : List (Cell T)
  base : List (Cell T)
  pend : List (FOp T)
  lies : Bool
  deriving Repr, BEq, DecidableEq

/-- The folder: `tables.jsonl`, `tables.jsonl.new`, and the files that a power loss can bring back under the first name
while no fsync of the folder covers the renames. `newDone`: 0 begun, 1 all is written, 2 and an fsync covers it. -/
structure Disk (T : Type) where
  main : File T
  new : Option (List T × Nat)
  old : List (File T)
  deriving Repr, BEq, DecidableEq

inductive Sys (T : Type)
  | write (t : T)      -- one line at the end of the file (`write_fully`)
  | cut (n : Nat)      -- `sys_truncate` to so many lines after `start`
  | sync               -- `sync_file`
  | newOpen | newWrite (h : List T) | newSync | newDrop
  | rename | dirSync
  | reopen             -- `journal_compact` opens the file that has taken the place
  deriving Repr, BEq, DecidableEq

/-- `no true`: a write that failed after some bytes. -/
inductive Res | ok | no (bytes : Bool)
  deriving Repr, BEq, DecidableEq

def File.fsyncOk (f : File T) : File T := if f.lies then f else { f with safe := true, base := f.cells, pend := [] }

def Sys.on [DecidableEq T] (d : Disk T) : Sys T → Res → Disk T
  | .write t, .ok => { d with main := { d.main with cells := d.main.cells ++ [.line t], pend := d.main.pend ++ [.app (.line t)] } }
  | .write _, .no true => { d with main := { d.main with cells := d.main.cells ++ [.half], pend := d.main.pend ++ [.app .half] } }
  | .cut n, .ok =>
    { d with main := { d.main with cells := d.main.cells.take n, pend := d.main.pend ++ [.cut n], lies := d.main.lies && !decide (d.main.cells.take n <+: d.main.base) } }
  | .sync, .ok => { d with main := d.main.fsyncOk }
  | .sync, .no _ => { d with main := { d.main with lies := d.main.lies || d.main.pend.any FOp.isApp } }
  | .newOpen, .ok => { d with new := some ([], 0) }
  | .newWrite h, .ok => { d with new := d.new.map fun _ => (h, 1) }
  | .newSync, .ok => { d with new := d.new.map fun n => (n.1, if n.2 = 1 then 2 else n.2) }
  | .newDrop, _ => { d with new := none }
  | .rename, .ok => match d.new with
    | some (h, n) => { main := ⟨h, n = 2, [], [], [], false⟩, new := none, old := d.main :: d.old }
    | none => d
  | .dirSync, .ok => { d with old := [] }
  | _, _ => d

/-- A piece of the C code: it ends, or does a system call and goes on. -/
inductive Code (T α : Type)
  | ret (a : α)
  | sys (s : Sys T) (k : Bool → Code T α)

/-- Runs it with these results of its calls. If they end before the code does, the program was killed there: `none`. -/
def Code.run [DecidableEq T] : Code T α → Disk T → List Res → Disk T × Option α
  | .ret a, d, _ => (d, some a)
  | .sys _ _, d, [] => (d, none)
  | .sys s k, d, r :: rs => (k (r == .ok)).run (s.on d r) rs

/-- The variables of `journal.c`; `size` and `doneSize` in lines after `start`. `kept` and `keptLost` are those of `jproc.c`: the lines of this
turn of the loop that are not in the file yet (`size` and `seq` count them already), and whether writing them has failed. -/
structure J (T : Type) where
  size : Nat := 0
  seq : Nat := 0
  done : Nat := 0
  doneSize : Nat := 0
  lostFrom : Nat := 0
  lostTo : Nat := 0
  broken : Bool := false
  losses : Nat := 0
  kept : List T := []
  keptLost : Bool := false
  deriving Repr, BEq, DecidableEq

/-- What today's code does not do yet (`false`); the theorems say what each is needed for. -/
structure Fixes where
  /-- `data_open` ends with an fsync of what it has read, and one of the folder -/
  openSyncs : Bool
  /-- after a failed fsync the cut is made last too, and no line is written before that has worked -/
  cutSyncs : Bool
  /-- `journal_rewrite` does not go on as if nothing was when the fsync of the folder fails -/
  dirSyncs : Bool
  /-- `fetch` waits for `data_sync` before its first byte -/
  fetchWaits : Bool
  deriving Repr, BEq, DecidableEq

def today : Fixes := ⟨false, false, false, false⟩
def fixed : Fixes := ⟨true, true, true, true⟩

/-- After a failure (only with the fix `cutSyncs`): the cut, and an fsync that makes it last. The disk takes data again if both
succeed. -/
def repair (j : J T) (k : J T → Code T α) : Code T α :=
  .sys (.cut j.size) fun ok => if !ok then k { j with broken := true } else
  .sys .sync fun ok => k { j with broken := !ok }

/-- `jproc_write` (jproc.c): what is kept goes into the file. It is one `write` for all lines, and one that ends early or fails has written some
whole lines and perhaps a piece of the next: the same as one `write` for each line, of which one fails. -/
def writeLines (j : J T) (k : J T → Code T α) : List T → Code T α
  | [] => k { j with kept := [] }
  | t :: r => .sys (.write t) fun ok => if ok then writeLines j k r else k { j with keptLost := true }

def writeKept (j : J T) (k : J T → Code T α) : Code T α := if j.keptLost then k j else writeLines j k j.kept

/-- What `jproc_keep` (jproc.c) does with a line. The theorems hold whichever it chooses, for each line anew. -/
inductive Way
  /-- the line is kept until `data_sync` -/
  | keep
  /-- what is kept is written first, because there are 256 KB of it, and then the line is kept -/
  | flush
  /-- what is kept is written, and then the line itself: outside of a turn of the loop, when a recording is made, when the disk has no room for it
  or cannot promise it, or when it is very long -/
  | direct
  deriving Repr, BEq, DecidableEq

/-- `put_line` (journal.c) while the disk works: the number of the line, -1 (500), or -2 (503). -/
def putLine (j : J T) (t : T) : Way → Code T (J T × Int)
  | .keep => .ret (if j.keptLost then (j, -2) else ({ j with size := j.size + 1, seq := j.seq + 1, kept := j.kept ++ [t] }, j.seq + 1))
  | .flush => writeKept j fun j => .ret (if j.keptLost then (j, -2) else ({ j with size := j.size + 1, seq := j.seq + 1, kept := [t] }, j.seq + 1))
  | .direct => writeKept j fun j => if j.keptLost then .ret (j, -2) else
    .sys (.write t) fun ok =>
      if ok then .ret ({ j with size := j.size + 1, seq := j.seq + 1 }, j.seq + 1)
      else .sys (.cut j.size) fun ok => .ret ({ j with broken := !ok }, -1)

/-- `journal_write` (journal.c). -/
def journalWrite (fx : Fixes) (j : J T) (t : T) (way : Way) : Code T (J T × Int) :=
  if !j.broken then putLine j t way
  else if fx.cutSyncs then
    if j.done ≠ j.seq then .ret (j, -2) else -- an fsync that fails here would not be reported to `data_sync`, and lines wait for it
    repair j fun j => if j.broken then .ret (j, -2) else putLine j t way
  else -- the line itself has to prove that the disk takes data again
    let failed : Code T (J T × Int) := .sys (.cut j.size) fun _ => .ret (j, -2)
    .sys (.cut j.size) fun ok => if !ok then .ret (j, -2) else
    .sys (.write t) fun ok => if !ok then failed else
    .sys .sync fun ok => if !ok then failed else
    .ret ({ j with size := j.size + 1, seq := j.seq + 1, broken := false, done := j.seq + 1, doneSize := j.size + 1 }, j.seq + 1)

/-- `data_sync` (journal.c): first the lines of the turn go into the file, then the fsync. If one of the two fails, all lines since the last
`data_sync` are lost. (If `done = seq`, nothing is kept: `Live.keptDone` in Theorems.lean.) -/
def dataSync (fx : Fixes) (j : J T) : Code T (J T × Int) :=
  if j.done = j.seq then .ret (j, j.seq) else
  let lost : J T :=
    { j with
      size := j.doneSize, lostFrom := j.done, lostTo := j.seq, seq := j.seq + 1, done := j.seq + 1, broken := true, losses := j.losses + 1
      kept := [], keptLost := false }
  let lose : Code T (J T × Int) := if fx.cutSyncs then repair lost fun j => .ret (j, -1) else .sys (.cut j.doneSize) fun _ => .ret (lost, -1)
  writeKept j fun j => if j.keptLost then lose else
  .sys .sync fun ok => if ok then .ret ({ j with done := j.seq, doneSize := j.size }, j.seq) else lose

/-- `journal_rewrite` (journal.c); `h`: the changes that the tables in memory hold. `gone`: the program ends itself. -/
def rewrite (fx : Fixes) (h : List T) (failed gone done : Code T α) : Code T α :=
  .sys .newOpen fun ok => if !ok then failed else
  .sys (.newWrite h) fun ok => if !ok then failed else
  .sys .newSync fun ok => if !ok then failed else
  .sys .rename fun ok => if !ok then failed else
  .sys .dirSync fun ok => if !ok && fx.dirSyncs then gone else done

/-- `journal_compact` (journal.c), while the service runs. The new file holds the lines that are kept, too: `h` has them. `none`: the program ends itself. -/
def compact (fx : Fixes) (j : J T) (h : List T) : Code T (Option (J T)) :=
  rewrite fx h (.sys .newDrop fun _ => .ret (some j)) (.ret none) <|
    .sys .reopen fun ok => .ret (if ok then some { j with size := 0, doneSize := 0, done := j.seq, kept := [], keptLost := false } else none)

/-- The end of `data_open` (journal.c): `n` lines could be read. -/
def dataOpen (fx : Fixes) (n : Nat) : Code T (Option (J T)) :=
  .sys (.cut n) fun ok => if !ok then .ret none else
  if fx.openSyncs then
    .sys .sync fun ok => if !ok then .ret none else
    .sys .dirSync fun ok => .ret (if ok then some { size := n, doneSize := n } else none)
  else .ret (some { size := n, doneSize := n })

/-- `data_open` when the file is mostly history, and at the first start in an empty folder: it is written anew first. -/
def dataOpenNew (fx : Fixes) (h : List T) : Code T (Option (J T)) := rewrite fx h (.ret none) (.ret none) (dataOpen fx 0)

/-! ## The server around it -/

/-- An answer that waits: the number that `tx_commit` gave, and all changes it can know of. -/
structure Wait (T : Type) where
  no : Nat
  seen : List T
  /-- the change that the request itself has made -/
  own : Option T
  deriving Repr, BEq, DecidableEq

structure S (T : Type) where
  j : J T
  disk : Disk T
  /-- the changes that the tables in memory hold; `none`: the program does not run -/
  mem : Option (List T)
  waiting : List (Wait T)
  /-- for each answer or `fetch` that has left: the changes it could know of -/
  told : List (List T)
  /-- changes whose request was told that it did not happen -/
  refused : List T
  /-- changes that are lost, but the disk has not taken an fsync since, so a power loss may bring them back: nobody can tell their
  requests anything true, and the server closes their connections without an answer -/
  doubt : List T
  /-- all changes so far -/
  used : List T
  /-- the tables as every request has made them, also those that were refused then: all states that the service ever had -/
  was : List (List T)
  deriving Repr, BEq, DecidableEq

/-- What the power loss does to a change of the file that no fsync covers. -/
inductive Fate | done | torn | bad
  deriving Repr, BEq, DecidableEq

/-- The file after a power loss: of the changes since the last fsync the first ones, as many as there are fates, some of
their writes torn. Cuts and the writes behind them keep their order. -/
def power : List (Cell T) → List (FOp T) → List Fate → List (Cell T)
  | l, o :: os, .done :: fs => power (o.on l) os fs
  | l, .app _ :: os, .torn :: fs => power (l ++ [.half]) os fs
  | l, .app _ :: os, .bad :: fs => power (l ++ [.bad]) os fs
  | l, .cut n :: os, _ :: fs => power (l.take n) os fs
  | l, _, _ => l

/-- Only the last write can be torn, and from its end: a file system that writes a file from front to back. -/
def inOrder : List Fate → Bool
  | [] => true
  | .torn :: fs => fs.isEmpty
  | .bad :: _ => false
  | .done :: fs => inOrder fs

inductive Act (T : Type)
  | commit (t : T) (way : Way) (rs : List Res) -- a route that changes something: `tx_commit`
  | compact (rs : List Res)
  | sync (rs : List Res)               -- `data_sync`, and what web.c `sync_and_flush` does with the answers
  | read                               -- a route that changes nothing: its answer waits
  | fetch                              -- a route calls `fetch` on a connection that is open already
  | kill
  | power (fates : List Fate) (name : Nat) -- 0: the name stands for the newest file, n + 1: for `old[n]`
  | start (rs : List Res)
  | startNew (rs : List Res)           -- a start that writes the file anew
  deriving Repr, BEq, DecidableEq

def File.afterPower (f : File T) (fates : List Fate) : File T :=
  let c := power f.base f.pend fates
  if f.safe then ⟨f.start, true, c, c, [], false⟩ else ⟨[], true, [], [], [], false⟩ -- without its beginning nothing is left

/-- The disk works again: what was cut off is gone for good. -/
def S.settle (s : S T) : S T := if s.j.broken then s else { s with refused := s.doubt ++ s.refused, doubt := [] }

/-- The program has ended: nobody waits any more. -/
def S.over (s : S T) (d : Disk T) : S T := { s with disk := d, mem := none, waiting := [], doubt := [] }

def step [DecidableEq T] (fx : Fixes) (s : S T) : Act T → Option (S T)
  | .commit t way rs => do
    let h ← s.mem
    if t ∈ s.used then none else
    let s := { s with used := t :: s.used, was := (h ++ [t]) :: s.was }
    match (journalWrite fx s.j t way).run s.disk rs with
    | (d, none) => some (s.over d)
    | (d, some (j, no)) =>
      if no < 0 then some (S.settle { s with j, disk := d, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] })
      else some (S.settle { s with j, disk := d, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] })
  | .compact rs => do
    let h ← s.mem
    if s.j.broken || s.j.keptLost then none else -- it comes only after a line that was written
    match (compact fx s.j h).run s.disk rs with
    | (d, some (some j)) => some { s with j, disk := d }
    | (d, _) => some (s.over d)
  | .sync rs => do
    let h ← s.mem
    match (dataSync fx s.j).run s.disk rs with
    | (d, none) => some (s.over d)
    | (d, some (j, no)) =>
      if no < 0 then
        let lost w := decide (j.lostFrom < w.no ∧ w.no ≤ j.lostTo)
        some (S.settle { s with
          j, disk := d, waiting := []
          mem := (read (d.main.cells.take j.size)).map (d.main.start ++ ·) -- `reload_tables`
          told := s.told ++ (s.waiting.filter (!lost ·)).map (·.seen)
          refused := if fx.cutSyncs then s.refused else (s.waiting.filter lost).filterMap (·.own) ++ s.refused
          doubt := if fx.cutSyncs then (s.waiting.filter lost).filterMap (·.own) ++ s.doubt else [] })
      else some { s with j, disk := d, waiting := [], told := s.told ++ s.waiting.map (·.seen), mem := some h }
  | .read => do
    let h ← s.mem
    some { s with waiting := s.waiting ++ [⟨s.j.seq, h, none⟩] }
  | .fetch => do
    let h ← s.mem
    if fx.fetchWaits && s.j.done != s.j.seq then none else some { s with told := s.told ++ [h] }
  | .kill => do
    let _ ← s.mem
    some (s.over s.disk)
  | .power fates name => do
    let f ← (s.disk.main :: s.disk.old)[name]?
    some (s.over { main := f.afterPower fates, new := none, old := [] })
  | .start rs =>
    if s.mem.isSome then none else do
    let l ← read s.disk.main.cells -- `none`: the program refuses to start
    match (dataOpen fx l.length).run { s.disk with new := none } rs with
    | (d, some (some j)) => some { s with j, disk := d, mem := some (d.main.start ++ l) }
    | (d, _) => some { s with disk := d }
  | .startNew rs =>
    if s.mem.isSome then none else do
    let l ← read s.disk.main.cells
    match (dataOpenNew fx (s.disk.main.start ++ l)).run { s.disk with new := none } rs with
    | (d, some (some j)) => some { s with j, disk := d, mem := some (s.disk.main.start ++ l) }
    | (d, _) => some { s with disk := d }

/-- The program has not run yet, and there is no file. -/
def init : S T :=
  { j := {}, disk := ⟨⟨[], true, [], [], [], false⟩, none, []⟩, mem := none, waiting := [], told := [], refused := [], doubt := [], used := [], was := [[]] }

/-- What is assumed of the world, 1: **the program does not end** (killed, or by itself) **while the system hides that lines are not
stored**: after a failed fsync, until they are cut off. The next start would read these lines, and its own fsync would say that
they are stored. That includes a start whose fsync fails. See README.md, "What is assumed". -/
def Repaired [DecidableEq T] (fx : Fixes) (s : S T) (a : Act T) : Prop := ∀ s', step fx s a = some s' → s'.mem = none → s'.disk.main.lies = false

/-- 2, only for `starts_again`: a power loss does not keep a later write of a file without the ones before it. -/
def FrontToBack (a : Act T) : Prop := ∀ fs o, a = .power fs o → inOrder fs = true

inductive Reach [DecidableEq T] (fx : Fixes) (ok : S T → Act T → Prop) : S T → Prop
  | init : Reach fx ok init
  | step {s s'} (a : Act T) : Reach fx ok s → ok s a → step fx s a = some s' → Reach fx ok s'

end Journal
