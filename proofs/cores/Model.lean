/-!
# Several cores: the protocol, small enough to run and to prove

What it models: `wt/multicore/design.md`, "How it works", steps 3 to 8, and the prototype `native/rt/mc_store.h` with
`web.c` (branch `mc-proto`). Every action below names the code it stands for. One definition, `step`, is explored
(`Explore.lean`), proven right (`Theorems.lean`) and compared with the real code (`tie/`).

Left out, and who looks at it: `README.md`, "What the model leaves out".

Everything that a route gets from outside, the body of the request, the answer of a `fetch`, random numbers, is part of its request
`r`: what is said for every list of requests is said for every choice of these.

A *section* is what a route does without letting others run: from its start, or from the end of a pause, to its next
`fetch`, `send`, `sleep`, or to its answer. SPEC.md promises that sections run one after another.
-/
namespace Cores

/-- What one section does with the tables: the changed tables, what leaves the service at its end (an answer, an event, a
request to another service), and where the route goes on after that (`none`: it is over). -/
structure Done (D L O : Type) where
  new : Option D
  out : O
  next : Option L

/-- A program. `L` is what a route keeps in its variables between two sections; the `Nat` is the clock.
`reads` is the flag ROUTE_READS of the compiler (web.c, `r->d->reads`). -/
structure Prog (R D L O : Type) where
  start : R → L
  sect : R → L → D → Nat → Done D L O
  reads : R → Bool

/-- The rules of the protocol. `Rules.good` is the protocol the theorems are about; each `false` is a mistake that the
review of the first draft found, or that this model found. -/
structure Rules where
  /-- a connection starts its next request after its last answer has left (web.c `work`: `!(mc_on && c->qhead)`) -/
  nextWaits : Bool := true
  /-- a route that may change something reads the clock under the lock (mc_store.h `mc_clock_read`) -/
  clockLocked : Bool := true
  /-- the clock of a route on a snapshot is never later than the first change that the snapshot does not hold -/
  clockCapped : Bool := true
  /-- `fetch` and `send` wait, as answers do, until what the route has seen is on the disk -/
  effectWaits : Bool := true
  /-- a first run on a snapshot ends before `fetch` and `send`, and starts again under the lock (`mc_effect`) -/
  tryStops : Bool := true
  /-- a new snapshot is shown before its number is announced (mc_store.h `mc_batch`: `M->cur`, then `M->durable`) -/
  curFirst : Bool := true
  /-- every loss is remembered until all answers from before it are settled, not only the last one -/
  lossKept : Bool := true
  /-- the start makes what it has read last (an fsync before the first request) -/
  openSyncs : Bool := true
  /-- after a failed fsync the cut of the file is made last before anything else is written or promised -/
  cutSynced : Bool := true
  deriving Repr, BEq

/-- connection, number of the request on it, number of the section in it -/
abbrev Id := Nat × Nat × Nat

/-- A section that has run: what it was given, what it gave, and what had left the service when it began. -/
structure Exec (R L O : Type) where
  id : Id
  r : R
  l : L
  t : Nat
  changed : Bool
  out : O
  next : Option L
  before : List Id
  /-- the clock that it has read, if that is not its place in time (`t`): exception E1 of the design in `Commit.lean`; never in this file -/
  late : Option Nat
  deriving Repr, BEq, Hashable

/-- The clock that a section has read. -/
abbrev Exec.clk (e : Exec R L O) : Nat := e.late.getD e.t

/-- The tables after a number of changes, the change that made them, and the sections that saw them and changed nothing,
in the order in which they ran. `cap`: when the lock was taken for the next change. The list of all segments is the
history that the theorems speak of; the code has only the newest tables (`M->work`), the snapshots, and the file. -/
structure Seg (R D L O : Type) where
  d : D
  made : Option (Exec R L O)
  reads : List (Exec R L O)
  cap : Option Nat
  deriving Repr, BEq, Hashable

inductive Phase (R L : Type)
  /-- between two requests -/
  | idle
  /-- a section is to begin. `must`: only under the lock. `clk`: the clock, if it was read before the lock -/
  | ready (r : R) (l : L) (sec : Nat) (must : Bool) (clk : Option Nat)
  /-- it runs on snapshot `k` (mc_store.h `mc_begin(1)`) -/
  | snap (r : R) (l : L) (sec : Nat) (k : Nat) (before : List Id)
  /-- it has had the lock since `t0` (mc_store.h `mc_need`); `k`: what was shown to readers then (only for the proof) -/
  | locked (r : R) (l : L) (sec : Nat) (k : Nat) (t0 : Nat) (clk : Option Nat) (before : List Id)
  deriving Repr, BEq, Hashable

/-- What has been computed and has not left yet (web.c `RespQ`, `queue_answer`). `free`: it need not wait. `k`, `gen`: it
has seen the tables after `k` changes, in this generation (in the code both together are the number `wait`). `more`: the
route goes on after it. -/
structure Wait (O : Type) where
  id : Id
  out : O
  free : Bool
  k : Nat
  gen : Nat
  more : Bool
  deriving Repr, BEq, Hashable

structure Conn (R L O : Type) where
  todo : List R
  req : Nat
  phase : Phase R L
  queue : List (Wait O)
  deriving Repr, BEq, Hashable

/-- A batch of the journal process (mc_store.h `mc_batch`). -/
inductive Stage
  | sealed   -- the roots are copied, the lines are being written
  | written  -- all lines are in the file, no fsync yet
  | failed   -- a write or the fsync has failed; until `rollback` nothing of the batch is settled
  | synced   -- it has not
  | half     -- one of the two, snapshot and number, is shown
  deriving Repr, BEq, Hashable, DecidableEq

structure St (R D L O : Type) where
  now : Nat
  /-- never empty -/
  segs : List (Seg R D L O)
  lock : Option Nat
  /-- the snapshot that readers take (`M->cur`) -/
  cur : Nat
  /-- answers that saw this much may leave (`M->durable`) -/
  dur : Nat
  /-- how often changes were lost by a failed fsync, and how many changes were left each time -/
  gen : Nat
  ends : List Nat
  batch : Option (Nat × Stage)
  /-- the changes that are surely on the disk -/
  synced : Nat
  /-- lines of a batch whose fsync failed that may come back after a power loss -/
  tail : List (Seg R D L O)
  conns : List (Conn R L O)
  /-- what clients and other services have got -/
  delivered : List (Id × O)
  /-- requests that were told that they did not happen (500, 503) -/
  refused : List Id
  deriving Repr, BEq, Hashable

inductive Act
  | tick
  | start (c : Nat)      -- the connection takes its next request
  | clock (c : Nat)      -- the mistake `clockLocked = false`: a route reads the clock while it waits for the lock
  | snap (c : Nat)       -- `mc_begin(1)`: takes the newest snapshot
  | lock (c : Nat)       -- `mc_need`
  | run (c : Nat)        -- the section runs to its end: `mc_commit`, or `mc_once_more`
  | again (c : Nat)      -- a first run on a snapshot is thrown away without a result: it began a change that failed (`mc_write`)
  | refuse (c : Nat)     -- a route is given up under the lock with 500 or 503, an answer that says nothing but that
  | close (c : Nat)      -- the connection is gone; what its requests have stored stays, their answers never arrive
  | leave (c : Nat)      -- the first waiting answer leaves, or becomes 500 (web.c `flush_queued`)
  | seal | write | fsyncOk | fsyncFail | show1 | show2 | rollback   -- the journal process
  | kill (m : Nat)       -- all processes end; the file holds `m` changes
  | power (m : Nat) (j : Nat)  -- the power fails; the disk holds `m` changes, and `j` refused ones
  deriving Repr, BEq, Hashable

variable {R D L O : Type}

def St.last (s : St R D L O) : Nat := s.segs.length - 1

def St.conn? (s : St R D L O) (c : Nat) : Option (Conn R L O) := s.conns[c]?
def St.setConn (s : St R D L O) (c : Nat) (x : Conn R L O) : St R D L O := { s with conns := s.conns.set c x }

/-- What had left the service, or was computed on this connection, when a section begins. -/
def St.seen (s : St R D L O) (x : Conn R L O) : List Id := s.delivered.map (·.1) ++ x.queue.map (·.id)

/-- May this connection go on although answers of it wait? -/
def goesOn (rules : Rules) (x : Conn R L O) : Bool :=
  x.queue.isEmpty || match x.phase with
    | .idle => !rules.nextWaits
    | .ready _ _ sec _ _ => if sec = 0 then !rules.nextWaits else !rules.effectWaits
    | _ => false

/-- The clock of a route on snapshot `k`. Rule `clockCapped`: at most the time at which the lock was taken for the first
change that is not in the snapshot, also while that change is still being made. -/
def St.readClock (rules : Rules) (s : St R D L O) (k : Nat) : Nat :=
  if !rules.clockCapped then s.now else
  match (s.segs[k]?).bind (·.cap) with
  | some c => min s.now c
  | none => match s.lock.bind (s.conn? ·) with
    | some { phase := .locked _ _ _ _ t0 _ _, .. } => if k = s.last then min s.now t0 else s.now
    | _ => s.now

/-- After a section: its output waits, and the route goes on or is over. -/
def Conn.after (rules : Rules) (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (must : Bool) (next : Option L) : Conn R L O :=
  let w := { w with more := next.isSome, free := w.free || (next.isSome && !rules.effectWaits) }
  { x with
    queue := x.queue ++ [w]
    phase := match next with
      | some l => .ready r l (sec + 1) must none
      | none => .idle }

inductive Verdict | yes | lost | notYet deriving DecidableEq

/-- May a waiting answer leave? Number `k` of an older generation: only if that much was left when it ended. -/
def St.verdict (rules : Rules) (s : St R D L O) (w : Wait O) : Verdict :=
  if w.free then .yes
  else if w.gen = s.gen then if w.k ≤ s.dur then .yes else .notYet
  else if !rules.lossKept && w.gen + 1 < s.gen then .yes -- only the last loss is known: a small number counts as stored
  else if w.k ≤ s.ends.getD w.gen 0 then .yes else .lost

def modifyAt (l : List α) (i : Nat) (f : α → α) : List α :=
  match l, i with
  | [], _ => []
  | a :: l, 0 => f a :: l
  | a :: l, i + 1 => a :: modifyAt l i f

/-- After a crash: a new start from `segs`, of which `synced` are surely on the disk. All connections are gone, and so are the
answers that waited; clients come back and send what they have not sent yet. -/
def St.restart (s : St R D L O) (segs : List (Seg R D L O)) (synced : Nat) : St R D L O :=
  { s with
    segs := modifyAt segs (segs.length - 1) ({ · with cap := none })
    lock := none, batch := none, tail := []
    cur := segs.length - 1, dur := segs.length - 1, gen := 0, ends := [], synced
    conns := s.conns.map fun x => { x with phase := .idle, queue := [] } }

/-- How much the file holds at least and at most if all processes are killed now (`dur` is what the file was cut to). -/
def St.inFile (s : St R D L O) : Nat × Nat := match s.batch with
  | none => (s.dur, s.dur)
  | some (k, .sealed) | some (k, .failed) => (s.dur, k)
  | some (k, _) => (k, k)

/-- A failed fsync is not settled: the system no longer knows that these lines are not stored. -/
def St.forgets (s : St R D L O) : Bool := match s.batch with | some (_, .failed) => true | _ => false

def step (p : Prog R D L O) (rules : Rules) (s : St R D L O) : Act → Option (St R D L O)
  | .tick => some { s with now := s.now + 1 }
  | .start c => do
    let x ← s.conn? c
    match x.phase, x.todo with
    | .idle, r :: rest =>
      if goesOn rules x then some (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 false none })
      else none
    | _, _ => none
  | .clock c => do
    let x ← s.conn? c
    match x.phase with
    | .ready r l sec must none =>
      if rules.clockLocked || p.reads r then none
      else some (s.setConn c { x with phase := .ready r l sec must (some s.now) })
    | _ => none
  | .snap c => do
    let x ← s.conn? c
    match x.phase with
    | .ready r l sec false _ =>
      if goesOn rules x then some (s.setConn c { x with phase := .snap r l sec s.cur (s.seen x) }) else none
    | _ => none
  | .lock c => do
    let x ← s.conn? c
    match x.phase with
    | .ready r l sec _ clk =>
      if goesOn rules x && s.lock.isNone then
        some { s.setConn c { x with phase := .locked r l sec s.cur s.now clk (s.seen x) } with lock := some c }
      else none
    | _ => none
  | .run c => do
    let x ← s.conn? c
    match x.phase with
    | .snap r l sec k before =>
      let g ← s.segs[k]?
      let t := s.readClock rules k
      let a := p.sect r l g.d t
      if a.new.isSome || (a.next.isSome && !p.reads r && rules.tryStops) then
        some (s.setConn c { x with phase := .ready r (p.start r) 0 true none }) -- from the start of the route, under the lock
      else
        let e : Exec R L O := ⟨(c, x.req, sec), r, l, t, false, a.out, a.next, before, none⟩
        let x := x.after rules ⟨e.id, a.out, true, k, s.gen, false⟩ r sec (!p.reads r && rules.tryStops) a.next
        some { s.setConn c x with segs := modifyAt s.segs k fun g => { g with reads := g.reads ++ [e] } }
    | .locked r l sec _ t0 clk before =>
      let g ← s.segs[s.last]?
      let t := clk.getD s.now
      let a := p.sect r l g.d t
      let e : Exec R L O := ⟨(c, x.req, sec), r, l, t, a.new.isSome, a.out, a.next, before, none⟩
      match a.new with
      | some d =>
        let x := x.after rules ⟨e.id, a.out, false, s.last + 1, s.gen, false⟩ r sec (!p.reads r) a.next
        some { s.setConn c x with
          lock := none
          segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++ [⟨d, some e, [], none⟩] }
      | none =>
        let x := x.after rules ⟨e.id, a.out, false, s.last, s.gen, false⟩ r sec (!p.reads r) a.next
        some { s.setConn c x with
          lock := none
          segs := modifyAt s.segs s.last fun g => { g with reads := g.reads ++ [e] } }
    | _ => none
  | .again c => do
    let x ← s.conn? c
    match x.phase with
    | .snap r _ 0 _ _ => some (s.setConn c { x with phase := .ready r (p.start r) 0 true none })
    | _ => none
  | .refuse c => do
    let x ← s.conn? c
    match x.phase with
    | .locked _ _ sec _ _ _ _ => some { s.setConn c { x with phase := .idle } with lock := none, refused := s.refused ++ [(c, x.req, sec)] }
    | _ => none
  | .close c => do
    let x ← s.conn? c
    match x.phase with
    | .locked .. => none -- it runs to its end
    | _ => some (s.setConn c { x with phase := .idle, queue := [] })
  | .leave c => do
    let x ← s.conn? c
    match x.queue with
    | [] => none
    | w :: rest => match s.verdict rules w with
      | .yes => some { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
      | .lost =>
        let x := { x with queue := rest, phase := if w.more then .idle else x.phase }
        some { s.setConn c x with refused := s.refused ++ [w.id] }
      | .notYet => none
  | .seal =>
    if s.batch.isNone && s.lock.isNone && s.dur < s.last then some { s with batch := some (s.last, .sealed) } else none
  | .write => match s.batch with
    | some (k, .sealed) => some { s with batch := some (k, .written) }
    | _ => none
  | .fsyncOk => match s.batch with
    | some (k, .written) => some { s with batch := some (k, .synced), synced := k, tail := [] }
    | _ => none
  | .fsyncFail => match s.batch with
    | some (k, .written) | some (k, .sealed) => some { s with batch := some (k, .failed) }
    | _ => none
  | .show1 => match s.batch with
    | some (k, .synced) => some (if rules.curFirst then { s with cur := k, batch := some (k, .half) } else { s with dur := k, batch := some (k, .half) })
    | _ => none
  | .show2 => match s.batch with
    | some (k, .half) => some (if rules.curFirst then { s with dur := k, batch := none } else { s with cur := k, batch := none })
    | _ => none
  | .rollback => match s.batch with -- under the lock: back to what the disk holds; it comes when the cut of the file is made last
    | some (k, .failed) =>
      if s.lock.isNone then some { s with
        batch := none
        segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none })
        tail := if rules.cutSynced then [] else (s.segs.take (k + 1)).drop (s.dur + 1)
        gen := s.gen + 1, ends := s.ends ++ [s.dur] }
      else none
    | _ => none
  | .kill m =>
    let (lo, hi) := s.inFile
    -- the system has forgotten that it did not store the lines of a failed fsync: the fsync of the start does not store them
    let stored := rules.openSyncs && !s.forgets || m ≤ s.synced
    if lo ≤ m ∧ m ≤ hi then
      some { s.restart (s.segs.take (m + 1)) (if stored then m else s.synced) with tail := if stored then [] else s.tail }
    else none
  | .power m j =>
    let hi := match s.batch with | some (k, _) => k | none => s.dur
    if s.synced ≤ m ∧ m ≤ hi ∧ (j = 0 ∨ m = s.synced ∧ j ≤ s.tail.length) then
      let segs := s.segs.take (m + 1) ++ s.tail.take j
      some (s.restart segs (segs.length - 1))
    else none

def init (d : D) (todo : List (List R)) : St R D L O :=
  { now := 0, segs := [⟨d, none, [], none⟩], lock := none, cur := 0, dur := 0, gen := 0, ends := [], batch := none
    synced := 0, tail := [], conns := todo.map fun t => ⟨t, 0, .idle, []⟩, delivered := [], refused := [] }

/-- What is assumed of the world: the processes do not end between a failed fsync and the moment at which the cut of the file is made
last. (Or not on a system that forgets which lines it did not store, as Linux does. `Needed.lean`: `without_fair`.) -/
def Fair (s : St R D L O) (a : Act) : Prop := ∀ k m, s.batch = some (k, .failed) → a = .kill m → m ≤ s.synced

inductive Reach (p : Prog R D L O) (rules : Rules) (d : D) (todo : List (List R)) : St R D L O → Prop
  | init : Reach p rules d todo (init d todo)
  | step {s s'} (a : Act) : Reach p rules d todo s → Fair s a → step p rules s a = some s' → Reach p rules d todo s'

/-! ## What is promised -/

/-- The one-thread server: the sections of `es` run one after another from the tables `d`; `none` if one of them gives
anything else than what is written in it. -/
def serial [BEq O] [BEq L] (p : Prog R D L O) (d : D) : List (Exec R L O) → Option D
  | [] => some d
  | e :: es =>
    let a := p.sect e.r e.l d e.clk
    if a.out == e.out && a.next == e.next && a.new.isSome == e.changed then serial p (a.new.getD d) es else none

/-- The order of all sections that count. -/
def Seg.execs (g : Seg R D L O) : List (Exec R L O) := g.made.toList ++ g.reads
def St.order (s : St R D L O) : List (Exec R L O) := s.segs.flatMap Seg.execs

end Cores
