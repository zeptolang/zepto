/-!
# The journal of one thread: `native/rt/journal.c`, and `tx_commit` of `table.c`

The functions that change the data file are written down again here, system call by system call (`Code`): what they do next
depends only on whether the call before succeeded. `tie/` runs the real C code on a simulated disk with the same calls,
failures and crashes, and compares every call, every variable and the tables. So a change of `journal.c` that these
definitions do not follow makes a test fail.

A file is a list of lines. Bytes appear only as `half`: some bytes of a line without its end.
-/
namespace Journal

/-- One line of the file, or the bytes of one that lacks its end (cut off, or zeros where a write was lost). -/
inductive Cell (T : Type)
  | line (t : T)
  | half
  deriving Repr, BEq, DecidableEq

def Cell.isLine : Cell T → Bool | .line _ => true | .half => false

/-- `read_lines`: the lines up to the end; bytes after the last line end never happened; a line that cannot be read, with a
line end somewhere behind it, is damage (`none`), and the program refuses to start. -/
def read : List (Cell T) → Option (List T)
  | [] => some []
  | .line t :: r => (read r).map (t :: ·)
  | .half :: r => if r.any Cell.isLine then none else some []

/-- A change of the file that no fsync covers yet. -/
inductive FOp (T : Type)
  | app (c : Cell T)
  | cut (n : Nat)
  deriving Repr, BEq, DecidableEq

def FOp.on (l : List (Cell T)) : FOp T → List (Cell T)
  | .app c => l ++ [c]
  | .cut n => l.take n

/-- `start`: the changes that the beginning of the file stands for: header and rows, as `journal_rewrite` writes them (or an
empty file). `cells`: the lines after it, as the running system shows them. `base`: those that the last fsync has made
last; `pend`: what happened since. `lies`: an fsync has failed, and the system has forgotten that these lines are not on the
disk: a later fsync says "stored" and does not store them (Linux does so). `safe`: the beginning is on the disk. -/
structure File (T : Type) where
  start : List T
  safe : Bool
  cells : List (Cell T)
  base : List (Cell T)
  pend : List (FOp T)
  lies : Bool
  deriving Repr, BEq, DecidableEq

/-- The folder: `tables.jsonl`, `tables.jsonl.new`, and the file that a power loss can bring back under the first name
while no fsync of the folder covers the rename. `newDone`: 0 begun, 1 all is written, 2 and an fsync covers it. -/
structure Disk (T : Type) where
  main : File T
  new : Option (List T × Nat)
  old : Option (File T)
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

def Sys.on (d : Disk T) : Sys T → Res → Disk T
  | .write t, .ok => { d with main := { d.main with cells := d.main.cells ++ [.line t], pend := d.main.pend ++ [.app (.line t)] } }
  | .write _, .no true => { d with main := { d.main with cells := d.main.cells ++ [.half], pend := d.main.pend ++ [.app .half] } }
  | .cut n, .ok =>
    { d with main := { d.main with cells := d.main.cells.take n, pend := d.main.pend ++ [.cut n], lies := d.main.lies && d.main.base.length < n } }
  | .sync, .ok => { d with main := d.main.fsyncOk }
  | .sync, .no _ => { d with main := { d.main with lies := d.main.lies || !d.main.pend.isEmpty } }
  | .newOpen, .ok => { d with new := some ([], 0) }
  | .newWrite h, .ok => { d with new := d.new.map fun _ => (h, 1) }
  | .newSync, .ok => { d with new := d.new.map fun n => (n.1, if n.2 = 1 then 2 else n.2) }
  | .newDrop, _ => { d with new := none }
  | .rename, .ok => match d.new with
    | some (h, n) => { main := ⟨h, n = 2, [], [], [], false⟩, new := none, old := some (d.old.getD d.main) }
    | none => d
  | .dirSync, .ok => { d with old := none }
  | _, _ => d

/-- A piece of the C code: it ends, or does a system call and goes on. -/
inductive Code (T α : Type)
  | ret (a : α)
  | sys (s : Sys T) (k : Bool → Code T α)

/-- Runs it with these results of its calls. If they end before the code does, the program was killed there: `none`. -/
def Code.run : Code T α → Disk T → List Res → Disk T × Option α
  | .ret a, d, _ => (d, some a)
  | .sys _ _, d, [] => (d, none)
  | .sys s k, d, r :: rs => (k (r == .ok)).run (s.on d r) rs

/-- The variables of `journal.c`; `size` and `doneSize` in lines after `start`. -/
structure J where
  size : Nat := 0
  seq : Nat := 0
  done : Nat := 0
  doneSize : Nat := 0
  lostFrom : Nat := 0
  lostTo : Nat := 0
  broken : Bool := false
  losses : Nat := 0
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
def repair (j : J) (k : J → Code T α) : Code T α :=
  .sys (.cut j.size) fun ok => if !ok then k { j with broken := true } else
  .sys .sync fun ok => k { j with broken := !ok }

/-- `journal_write` (journal.c): the number of the line, -1 (500), or -2 (503). -/
def journalWrite (fx : Fixes) (j : J) (t : T) : Code T (J × Int) :=
  let failed : Code T (J × Int) :=
    .sys (.cut j.size) fun ok => .ret ({ j with broken := j.broken || !ok }, if j.broken then -2 else -1)
  let stored : Code T (J × Int) :=
    .ret ({ j with
      size := j.size + 1, seq := j.seq + 1, broken := false
      done := if j.broken then j.seq + 1 else j.done
      doneSize := if j.broken then j.size + 1 else j.doneSize }, j.seq + 1)
  if !j.broken then .sys (.write t) fun ok => if ok then stored else failed
  else if fx.cutSyncs then
    if j.done ≠ j.seq then .ret (j, -2) else -- an fsync that fails here would not be reported to `data_sync`, and lines wait for it
    repair j fun j => if j.broken then .ret (j, -2) else
    .sys (.write t) fun ok =>
      if ok then .ret ({ j with size := j.size + 1, seq := j.seq + 1 }, j.seq + 1)
      else .sys (.cut j.size) fun ok => .ret ({ j with broken := !ok }, -1)
  else -- the line itself has to prove that the disk takes data again
    .sys (.cut j.size) fun ok => if !ok then .ret (j, -2) else
    .sys (.write t) fun ok => if !ok then failed else
    .sys .sync fun ok => if ok then stored else failed

/-- `data_sync` (journal.c). -/
def dataSync (fx : Fixes) (j : J) : Code T (J × Int) :=
  if j.done = j.seq then .ret (j, j.seq) else
  let lost : J :=
    { j with size := j.doneSize, lostFrom := j.done, lostTo := j.seq, seq := j.seq + 1, done := j.seq + 1, broken := true, losses := j.losses + 1 }
  .sys .sync fun ok =>
    if ok then .ret ({ j with done := j.seq, doneSize := j.size }, j.seq)
    else if fx.cutSyncs then repair lost fun j => .ret (j, -1)
    else .sys (.cut j.doneSize) fun _ => .ret (lost, -1)

/-- `journal_compact` with `journal_rewrite` (journal.c); `h`: the changes that the tables in memory hold. `none`: the
program ends itself. -/
def compact (fx : Fixes) (j : J) (h : List T) : Code T (Option J) :=
  let stay : Code T (Option J) := .sys .newDrop fun _ => .ret (some j)
  .sys .newOpen fun ok => if !ok then stay else
  .sys (.newWrite h) fun ok => if !ok then stay else
  .sys .newSync fun ok => if !ok then stay else
  .sys .rename fun ok => if !ok then stay else
  .sys .dirSync fun ok => if !ok && fx.dirSyncs then .ret none else
  .sys .reopen fun ok => .ret (if ok then some { j with size := 0, doneSize := 0, done := j.seq } else none)

/-- The end of `data_open` (journal.c): `n` lines could be read. -/
def dataOpen (fx : Fixes) (n : Nat) : Code T (Option J) :=
  .sys (.cut n) fun ok => if !ok then .ret none else
  if fx.openSyncs then
    .sys .sync fun ok => if !ok then .ret none else
    .sys .dirSync fun ok => .ret (if ok then some { size := n, doneSize := n } else none)
  else .ret (some { size := n, doneSize := n })

/-! ## The server around it -/

/-- An answer that waits: the number that `tx_commit` gave, and all changes it can know of. -/
structure Wait (T : Type) where
  no : Nat
  seen : List T
  /-- the change that the request itself has made -/
  own : Option T
  deriving Repr, BEq, DecidableEq

structure S (T : Type) where
  j : J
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
  deriving Repr, BEq, DecidableEq

/-- What the power loss does to a change of the file that no fsync covers. -/
inductive Fate | done | torn
  deriving Repr, BEq, DecidableEq

/-- The file after a power loss: of the changes since the last fsync the first ones, as many as there are fates, some of
their writes torn. Cuts and the writes behind them keep their order. -/
def power : List (Cell T) → List (FOp T) → List Fate → List (Cell T)
  | l, o :: os, .done :: fs => power (o.on l) os fs
  | l, .app _ :: os, .torn :: fs => power (l ++ [.half]) os fs
  | l, .cut n :: os, .torn :: fs => power (l.take n) os fs
  | l, _, _ => l

/-- Only the last write can be torn: a file system that writes a file from front to back. -/
def inOrder : List Fate → Bool
  | [] => true
  | .torn :: fs => fs.isEmpty
  | .done :: fs => inOrder fs

inductive Act (T : Type)
  | commit (t : T) (rs : List Res)     -- a route that changes something: `tx_commit`
  | compact (rs : List Res)
  | sync (rs : List Res)               -- `data_sync`, and what web.c `sync_and_flush` does with the answers
  | read                               -- a route that changes nothing: its answer waits
  | fetch                              -- a route calls `fetch` on a connection that is open already
  | kill
  | power (fates : List Fate) (oldName : Bool)
  | start (rs : List Res)
  deriving Repr, BEq, DecidableEq

def File.afterPower (f : File T) (fates : List Fate) : File T :=
  let c := power f.base f.pend fates
  if f.safe then ⟨f.start, true, c, c, [], false⟩ else ⟨[], true, [], [], [], false⟩ -- without its beginning nothing is left

/-- The disk works again: what was cut off is gone for good. -/
def S.settle (s : S T) : S T := if s.j.broken then s else { s with refused := s.doubt ++ s.refused, doubt := [] }

/-- The program has ended: nobody waits any more. -/
def S.over (s : S T) (d : Disk T) : S T := { s with disk := d, mem := none, waiting := [], doubt := [] }

def step [DecidableEq T] (fx : Fixes) (s : S T) : Act T → Option (S T)
  | .commit t rs => do
    let h ← s.mem
    if t ∈ s.used then none else
    let s := { s with used := t :: s.used }
    match (journalWrite fx s.j t).run s.disk rs with
    | (d, none) => some (s.over d)
    | (d, some (j, no)) =>
      if no < 0 then some (S.settle { s with j, disk := d, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] })
      else some (S.settle { s with j, disk := d, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] })
  | .compact rs => do
    let h ← s.mem
    if s.j.broken then none else -- it comes only after a line that was written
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
  | .power fates oldName =>
    let f := if oldName then s.disk.old.getD s.disk.main else s.disk.main
    some (s.over { main := f.afterPower fates, new := none, old := none })
  | .start rs =>
    if s.mem.isSome then none else do
    let l ← read s.disk.main.cells -- `none`: the program refuses to start
    let d := { s.disk with new := none }
    match (dataOpen fx l.length).run d rs with
    | (d, some (some j)) => some { s with j, disk := d, mem := some (d.main.start ++ l) }
    | (d, _) => some { s with disk := d }

def init : S T :=
  { j := {}, disk := ⟨⟨[], true, [], [], [], false⟩, none, none⟩, mem := some [], waiting := [], told := [], refused := [], doubt := [], used := [] }

inductive Reach [DecidableEq T] (fx : Fixes) (ok : S T → Act T → Prop) : S T → Prop
  | init : Reach fx ok init
  | step {s s'} (a : Act T) : Reach fx ok s → ok s a → step fx s a = some s' → Reach fx ok s'

end Journal
