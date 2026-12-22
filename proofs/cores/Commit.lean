import Model
/-!
# The design that will be built: routes run on versions, a short lock only for the commit

What it models: of the rules of the design of the branch `workers` those that decide what clients can see: 1 to 4, 6 to 9, 11, 12, 14 and 16; the numbers in
this file are those of the rules. What it leaves out stands in README.md.
A route runs without any lock on a version that never changes, and notes what it looks at. At its end it takes the
lock for about a microsecond: if nothing that it has looked at has changed, its changes become the next version; otherwise it
runs again, and nobody has seen the first run.

The history (`Seg`, `Exec`) and what is promised are those of `Model.lean` and `Core.lean`. A *thing* is a row, a value in an indexed
column, a table, the last id, a global, ...: the tables are a value for every thing. (Globals are empty again after a new start of the service. This is
not modelled, so for a service with globals the theorems speak of the time from one start to the next.)
-/
namespace Cores.Commit
open Cores

/-- What a section does: the things it looks at, in this order, what it changes, what leaves, how the route goes on, and how fine it
reads the clock: 0 not at all, otherwise it does the same for all times of a block of `clock` (1 for `now_ms()`, 1000 for `now()`). Which thing it looks at next depends only on what it has seen before (`Honest.notes` in `CommitProof.lean`). -/
structure Did (X V L O : Type) where
  looked : List X
  writes : List (X × V)
  out : O
  next : Option L
  clock : Nat
  deriving Repr, BEq, Hashable

/-- Tables of any shape. -/
class Tables (D : Type) (X V : outParam Type) where
  get : D → X → V
  put : D → List (X × V) → D

structure CProg (R X V L O : Type) where
  start : R → L
  run : R → L → (X → V) → Nat → Did X V L O
  reads : R → Bool

/-- The same program as the one-thread server runs it. -/
def CProg.toProg [Tables D X V] (p : CProg R X V L O) : Prog R D L O where
  start := p.start
  reads := p.reads
  sect r l d t :=
    let a := p.run r l (Tables.get d) t
    ⟨if a.writes.isEmpty then none else some (Tables.put d a.writes), a.out, a.next⟩

/-- `false`: the mistake that the rule is there to prevent. -/
structure CRules where
  /-- 1: a request that finds an older answer of its connection waiting starts on a version that has what that one saw -/
  ownNewest : Bool := true
  /-- 4: moving to a newer version, everything looked at so far must be unchanged -/
  forwardChecks : Bool := true
  /-- 6: a commit is refused if something that the run has looked at was changed -/
  commitChecks : Bool := true
  /-- 9: nobody changes what is reserved -/
  reservedHolds : Bool := true
  /-- 9: the run with the right of way looks at the newest version, after it has reserved -/
  reservesFirst : Bool := true
  /-- 9: a section after a wait gets the right of way before its first look -/
  wayFirst : Bool := true
  /-- 12: a commit is refused if a later time was given out already -/
  clockChecks : Bool := true
  /-- 9, E1: a run with the right of way is not refused because of its clock -/
  wayLate : Bool := true
  /-- 12: the time of a version never goes down, whatever clock its change has read -/
  timeGrows : Bool := true
  /-- 12: a run that changes nothing waits while `closing` is set -/
  closingWaits : Bool := true
  /-- 12: the time that a worker has given out stays in its word -/
  gaveStays : Bool := true
  /-- 12: a run that changes nothing compares its clock with the time of the next version -/
  timeChecks : Bool := true
  /-- 4 and 12: a run that has read the clock, moved forward and changed nothing: its block does not end before the time of its version -/
  ownTime : Bool := true
  /-- 14: after stepping back every thing counts as changed -/
  backChanges : Bool := true
  /-- 8: answers wait until what they have seen is stored, also those of `fetch` and `send` (11) -/
  waits : Bool := true
  /-- 11: a section after a wait begins when all that the route has sent before had left -/
  sentFirst : Bool := true
  /-- "Every failure and its end": a new start writes everything behind the safe place of the file once more, because after a failed fsync the system
  takes these lines for stored -/
  startWrites : Bool := true
  deriving Repr, BEq

/-- A section that runs: `k` is the version on which it began, of generation `gen`, and `before` what had left the service or was
computed on its connection then. -/
structure Run (R L : Type) where
  r : R
  l : L
  sec : Nat
  k : Nat
  gen : Nat
  before : List Id
  /-- E1: when it began -/
  since : Nat
  deriving Repr, BEq, Hashable

inductive CPhase (R D X V L : Type)
  | idle
  /-- a section is to begin; `chg`: it notes what it looks at (3), otherwise it is a reading run (2) -/
  | ready (r : R) (l : L) (sec : Nat) (chg : Bool)
  /-- it runs on version `v`, whose tables are `d`; `known`: what it had seen when it last moved forward; `clk`: the time that it has
  read (once) -/
  | runs (u : Run R L) (v : Nat) (d : D) (known : List (X × V)) (chg : Bool) (clk : Option Nat)
  /-- 12: a run that changes nothing has put the start of its block into the word of its worker and now looks at `closing`; `t`: the time that
  it has read -/
  | asks (u : Run R L) (v : Nat) (known : List (X × V)) (t : Nat)
  /-- 6: it has the lock, has set `closing` and has seen that the time `gave` was given out; `known`: all that it has looked at; `clk`: the
  time that it has read (0 if none) -/
  | commits (u : Run R L) (v : Nat) (known : List (X × V)) (clk : Nat) (gave : Nat)
  /-- 9: it has the right of way; `known`: what it has reserved and looked at -/
  | way (u : Run R L) (known : List (X × V)) (clk : Option Nat)
  /-- it was given up; the 500 waits for the earlier answers of its connection. (The next request of the connection waits for it, too. In the design it
  may run already; it then sees no more than a request on a connection where the refused one was never sent) -/
  | fails (u : Run R L)
  deriving Repr, BEq, Hashable

structure CConn (R D X V L O : Type) where
  worker : Nat
  todo : List R
  req : Nat
  phase : CPhase R D X V L
  queue : List (Wait O)
  deriving Repr, BEq, Hashable

structure S (R D X V L O : Type) where
  now : Nat
  /-- the versions since the last loss, `cur` is the last one -/
  segs : List (Seg R D L O)
  /-- for each version: the things that it has changed, and its time (12) -/
  info : List (List X × Nat)
  /-- `stored` -/
  dur : Nat
  gen : Nat
  ends : List Nat
  /-- the lock of the commit, with `closing`: who has it -/
  closing : Option Nat
  /-- 9 -/
  right : Option Nat
  reserved : List X
  batch : Option (Nat × Stage)
  synced : Nat
  /-- for each worker the latest time that it has given out -/
  gave : List Nat
  conns : List (CConn R D X V L O)
  delivered : List (Id × O)
  refused : List Id
  /-- a run with the right of way, or a section after a wait whose route may change something, was refused although nothing was lost: that
  must not happen -/
  blamed : Bool
  /-- E1: sections that had the right of way, or ran for more than 5 ms, and whose clock did not fit their place -/
  excused : List Id
  deriving Repr, BEq, Hashable

inductive CAct
  | tick (n : Nat)
  | start (c : Nat)
  | begin (c : Nat)     -- 1, 3
  | clock (c : Nat)     -- the run reads the clock
  | forward (c : Nat) (n : Nat)  -- 4, after it has looked at `n` things
  | over (c : Nat)      -- the run is over: on to 6, or to 7 and 12
  | place (c : Nat) (slow : Bool)    -- 7 and 12: a run that changed nothing gets its place; `slow`: it ran for more than 5 ms
  | publish (c : Nat) (slow : Bool)  -- 6: check, apply, publish, open the lock
  | right (c : Nat)     -- 9: gets the right of way
  | reserve (c : Nat)   -- 9: reserves the next thing and looks at it
  | leave (c : Nat)     -- 8
  | seal | write | fsyncOk | fsyncFail | back  -- the journal process, and 14
  | die (w : Nat)       -- 16
  | kill (m : Nat) | power (m : Nat)
  deriving Repr, BEq, Hashable

variable {R D X V L O : Type} [BEq X] [Tables D X V]

def S.last (s : S R D X V L O) : Nat := s.segs.length - 1

/-- The version of the last change of a thing. -/
def S.stamp (s : S R D X V L O) (x : X) : Nat := s.info.zipIdx.foldl (fun m (i, j) => if i.1.contains x then max m j else m) 0

def S.time (s : S R D X V L O) (v : Nat) : Nat := (s.info[v]?.map (·.2)).getD 0

/-- The first place in time for a section that stands on version `v` behind the sections `ids`. (The code does not know this number, only the
history has it.) -/
def S.point (s : S R D X V L O) (v : Nat) (ids : List Id) : Nat :=
  (((s.segs.take (v + 1)).flatMap Seg.execs).filter fun e => ids.contains e.id).foldl (fun m e => max m e.t) (s.time v)

/-- The start of the block of `g` that the time `t` lies in; 0 if `g` is 0. -/
def block (g t : Nat) : Nat := t / g * g

/-- A section that changes nothing stands among the others on its version by its clock. -/
def insertRead (g : Seg R D L O) (e : Exec R L O) : Seg R D L O :=
  { g with reads := g.reads.takeWhile (·.t ≤ e.t) ++ e :: g.reads.dropWhile (·.t ≤ e.t) }

def CConn.after (rules : CRules) (x : CConn R D X V L O) (w : Wait O) (r : R) (sec : Nat) (reads : Bool) (next : Option L) : CConn R D X V L O :=
  { x with
    queue := x.queue ++ [{ w with more := next.isSome, free := w.free || !rules.waits }]
    phase := match next with | some l => .ready r l (sec + 1) (!reads) | none => .idle }

def S.setConn (s : S R D X V L O) (c : Nat) (x : CConn R D X V L O) : S R D X V L O := { s with conns := s.conns.set c x }

/-- Has a run on version `v` of generation `g` seen something that is lost now? -/
def S.lost (s : S R D X V L O) (v g : Nat) : Bool := g != s.gen && s.ends.getD g 0 < v

def S.verdict (s : S R D X V L O) (w : Wait O) : Verdict :=
  if w.free then .yes
  else if w.gen = s.gen then if w.k ≤ s.dur then .yes else .notYet
  else if w.k ≤ s.ends.getD w.gen 0 then .yes else .lost

def S.restart (s : S R D X V L O) (m : Nat) : S R D X V L O :=
  { s with
    segs := s.segs.take (m + 1), info := s.info.take (m + 1), dur := m, gen := 0, ends := [], closing := none, right := none, reserved := []
    batch := none, synced := m, conns := s.conns.map fun x => { x with phase := .idle, queue := [] } }

/-- What a run does that knows some values already and finds the others in `f`. -/
def on (known : List (X × V)) (f : X → V) (x : X) : V := match known.find? (·.1 == x) with | some k => k.2 | none => f x

/-- What it has looked at, with the values. -/
def seen (known : List (X × V)) (f : X → V) (xs : List X) : List (X × V) := xs.map fun x => (x, on known f x)

/-- What a run does that knows only this. -/
def only [Inhabited V] (p : CProg R X V L O) (r : R) (l : L) (known : List (X × V)) (t : Nat) : Did X V L O := p.run r l (on known fun _ => default) t

/-- A failed fsync is not settled: the system no longer knows that these lines are not stored (`Model.lean`). -/
def S.forgets (s : S R D X V L O) : Bool := match s.batch with | some (_, .failed) => true | _ => false

/-- The latest time that any worker has given out. -/
def S.gaveMax (s : S R D X V L O) : Nat := s.gave.foldl max 0

/-- What leaves the lock again. -/
def S.opens (s : S R D X V L O) (mine : Bool) : S R D X V L O :=
  if mine then { s with right := none, reserved := [], closing := none } else { s with closing := none }

/-- What has begun on something that is lost now: before the first wait it runs again, after it the route ends with 500. -/
def S.thrown (s : S R D X V L O) (c : Nat) (x : CConn R D X V L O) (u : Run R L) (chg : Bool) : S R D X V L O :=
  s.setConn c { x with phase := if u.sec = 0 then .ready u.r u.l 0 chg else .fails u }

/-- 7: a run that changed nothing gets its place. -/
def S.placed (rules : CRules) (reads : Bool) (s : S R D X V L O) (c : Nat) (x : CConn R D X V L O) (u : Run R L) (v t : Nat) (late : Option Nat) (a : Did X V L O) : S R D X V L O :=
  { s.setConn c (x.after rules ⟨(c, x.req, u.sec), a.out, false, v, s.gen, false⟩ u.r u.sec reads a.next) with
    segs := modifyAt s.segs v (insertRead · ⟨(c, x.req, u.sec), u.r, u.l, t, false, a.out, a.next, u.before, late⟩) }

def step [Inhabited V] (p : CProg R X V L O) (rules : CRules) (s : S R D X V L O) : CAct → Option (S R D X V L O)
  | .tick n => some { s with now := s.now + n }
  | .start c => do
    let x ← s.conns[c]?
    match x.phase, x.todo with
    | .idle, r :: rest => some (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 (!p.reads r) })
    | _, _ => none
  | .begin c => do
    let x ← s.conns[c]?
    match x.phase with
    | .ready r l sec chg =>
      if sec > 0 && (!x.queue.isEmpty && rules.sentFirst || !p.reads r && rules.wayFirst) then none else -- 11, 9
      if x.queue.any fun w => s.verdict w == .lost then none else
      let own := x.queue.foldl (fun m w => max m w.k) 0
      let v := if chg then s.last else if rules.ownNewest then max s.dur own else s.dur
      let g ← s.segs[v]?
      some (s.setConn c { x with phase := .runs ⟨r, l, sec, v, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩ v g.d [] chg none })
    | _ => none
  | .clock c => do
    let x ← s.conns[c]?
    match x.phase with
    | .runs u v d known chg none => some (s.setConn c { x with phase := .runs u v d known chg (some s.now) })
    | .way u known none => some (s.setConn c { x with phase := .way u known (some s.now) })
    | _ => none
  | .forward c n => do
    let x ← s.conns[c]?
    match x.phase with
    | .runs u v d known true clk =>
      let a := p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)
      let newest ← s.segs[s.last]?
      let far := a.looked.take n
      if u.gen = s.gen ∧ v < s.last ∧ n ≤ a.looked.length ∧ known.length ≤ n ∧ (!rules.forwardChecks ∨ far.all (s.stamp · ≤ v)) then
        some (s.setConn c { x with phase := .runs u s.last newest.d (seen known (Tables.get d) far) true clk })
      else none
    | _ => none
  | .over c => do
    let x ← s.conns[c]?
    match x.phase with
    | .runs u v d known chg clk =>
      let a := p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)
      let all := seen known (Tables.get d) a.looked
      if a.clock != 0 && clk.isNone then none
      else if !a.writes.isEmpty then
        if !chg && u.sec = 0 then some (s.setConn c { x with phase := .ready u.r u.l 0 true }) -- 2
        else if s.closing.isSome then none
        else some { s.setConn c { x with phase := .commits u v all (clk.getD 0) s.gaveMax } with closing := some c }
      else if s.lost v u.gen then some (s.thrown c x u chg)
      else if a.clock != 0 then
        let t := clk.getD 0
        some { s.setConn c { x with phase := .asks u v all t } with gave := s.gave.modify x.worker (max (block a.clock t)) }
      else some (s.placed rules (p.reads u.r) c x u v (s.point v u.before) none a) -- no clock, so it fits behind all that it must follow
    | .way u known clk =>
      let a := only p u.r u.l known (clk.getD 0)
      if a.clock != 0 && clk.isNone then none
      else if a.looked.any fun x => !known.any (·.1 == x) then none
      else if s.closing.isSome then none
      else some { s.setConn c { x with phase := .commits u s.last known (clk.getD 0) s.gaveMax } with closing := some c }
    | _ => none
  | .place c slow => do
    let x ← s.conns[c]?
    match x.phase with
    | .asks u v known t =>
      let a := only p u.r u.l known t
      if s.lost v u.gen then some (s.thrown c x u (!p.reads u.r))
      else if rules.closingWaits && s.closing.isSome then none
      else
        let s := if rules.gaveStays then s else { s with gave := s.gave.set x.worker 0 }
        if (v = s.last ∨ !rules.timeChecks ∨ block a.clock t ≤ s.time (v + 1)) ∧ (!rules.ownTime ∨ s.time v / a.clock ≤ t / a.clock) then
          some (s.placed rules (p.reads u.r) c x u v (max (block a.clock t) (s.point v u.before)) none a)
        else if slow ∧ u.since + 5 ≤ s.now then
          some { s.placed rules (p.reads u.r) c x u v (s.point v u.before) (some t) a with excused := (c, x.req, u.sec) :: s.excused }
        else do -- once more, on `cur`
          let newest ← s.segs[s.last]?
          some (s.setConn c { x with phase := .runs { u with gen := s.gen, since := s.now } s.last newest.d [] (!p.reads u.r) none })
    | _ => none
  | .publish c slow => do
    let x ← s.conns[c]?
    match x.phase with
    | .commits u v known clk gave =>
      let mine := s.right == some c
      let newest ← s.segs[s.last]?
      let a := only p u.r u.l known clk
      let reached := max (s.time s.last) gave
      let t := max (block a.clock clk) reached
      let fits := !rules.clockChecks || reached / a.clock ≤ clk / a.clock
      if (rules.backChanges && u.gen != s.gen) || (!mine && rules.commitChecks && a.looked.any fun x => v < s.stamp x) ||
        (!mine && rules.reservedHolds && a.writes.any fun (x, _) => s.reserved.contains x) || (!fits && !(mine && rules.wayLate) && !(slow && u.since + 5 ≤ s.now)) then
        if u.sec = 0 && !mine then some ((s.opens mine).setConn c { x with phase := .ready u.r u.l 0 true })
        else some { (s.opens mine).setConn c { x with phase := .fails u } with
          blamed := s.blamed || ((mine || (0 < u.sec && !p.reads u.r)) && u.gen == s.gen) }
      else
        let s := { s with excused := if fits then s.excused else (c, x.req, u.sec) :: s.excused }
        let late := if fits then none else some clk
        if a.writes.isEmpty then -- it gives out its time as in `over`
          some { (s.opens mine).placed rules (p.reads u.r) c x u s.last t late a with gave := s.gave.modify x.worker (max (block a.clock clk)) }
        else
          some { (s.opens mine).setConn c (x.after rules ⟨(c, x.req, u.sec), a.out, false, s.last + 1, s.gen, false⟩ u.r u.sec (p.reads u.r) a.next) with
            segs := s.segs ++ [⟨Tables.put newest.d a.writes, some ⟨(c, x.req, u.sec), u.r, u.l, t, true, a.out, a.next, u.before, late⟩, [], none⟩]
            info := s.info ++ [(a.writes.map (·.1), if rules.timeGrows then t else clk)] }
    | _ => none
  | .right c => do
    let x ← s.conns[c]?
    match x.phase with
    | .ready r l sec _ =>
      if s.right.isSome ∨ (sec > 0 ∧ rules.sentFirst ∧ !x.queue.isEmpty) ∨ (x.queue.any fun w => s.verdict w == .lost) then none else
      some { s.setConn c { x with phase := .way ⟨r, l, sec, if sec = 0 then s.last else s.dur, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩ [] none } with right := some c }
    | _ => none
  | .reserve c => do
    let x ← s.conns[c]?
    match x.phase with
    | .way u known clk =>
      if s.closing.isSome then none else -- under the lock
      if u.gen != s.gen then some ((s.opens true).setConn c { x with phase := .fails u }) else -- 14
      let a := only p u.r u.l known (clk.getD 0)
      let y ← a.looked.find? fun x => !known.any (·.1 == x)
      let g ← s.segs[if rules.reservesFirst then s.last else s.dur]?
      some { s.setConn c { x with phase := .way u (known ++ [(y, Tables.get g.d y)]) clk } with reserved := y :: s.reserved }
    | _ => none
  | .leave c => do
    let x ← s.conns[c]?
    match x.queue with
    | [] => match x.phase with
      | .fails u => some { s.setConn c { x with phase := .idle } with refused := s.refused ++ [(c, x.req, u.sec)] }
      | _ => none
    | w :: rest => match s.verdict w with
      | .yes => some { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
      | .lost => some { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
      | .notYet => none
  | .seal => if s.batch.isNone && s.dur < s.last then some { s with batch := some (s.last, .sealed) } else none
  | .write => match s.batch with
    | some (k, .sealed) => some { s with batch := some (k, .written) }
    | _ => none
  | .fsyncOk => match s.batch with
    | some (k, .written) => some { s with batch := none, synced := k, dur := k }
    | _ => none
  | .fsyncFail => match s.batch with
    | some (k, .written) => some { s with batch := some (k, .failed) }
    | _ => none
  | .back => match s.batch with
    | some (_, .failed) => if s.closing.isSome then none else some { s with
        segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none }
    | _ => none
  | .die w =>
    let mine (o : Option Nat) : Bool := match o.bind (s.conns[·]?) with | some x => x.worker == w | none => false
    some { s with
      closing := if mine s.closing then none else s.closing, right := if mine s.right then none else s.right, reserved := if mine s.right then [] else s.reserved
      conns := s.conns.map fun x => if x.worker == w then { x with phase := .idle, queue := [] } else x }
  | .kill m =>
    let (lo, hi) := match s.batch with | none => (s.dur, s.dur) | some (k, .written) => (k, k) | some (k, _) => (s.dur, k)
    let stored := rules.startWrites || !s.forgets || m ≤ s.synced -- as in `Model.lean`
    if lo ≤ m ∧ m ≤ hi then some { s.restart m with synced := if stored then m else s.synced } else none
  | .power m =>
    let hi := match s.batch with | some (k, _) => k | none => s.dur
    if s.synced ≤ m ∧ m ≤ hi then some (s.restart m) else none

def init (d : D) (workers : Nat) (todo : List (Nat × List R)) : S R D X V L O :=
  { now := 0, segs := [⟨d, none, [], none⟩], info := [([], 0)], dur := 0, gen := 0, ends := [], closing := none, right := none, reserved := []
    batch := none, synced := 0, gave := List.replicate workers 0
    conns := todo.map fun (w, t) => ⟨w, t, 0, .idle, []⟩, delivered := [], refused := [], blamed := false, excused := [] }

/-- The history, for what is promised. -/
def S.hist (s : S R D X V L O) : St R D L O :=
  { now := s.now, segs := s.segs, lock := none, cur := s.dur, dur := s.dur, gen := s.gen, ends := s.ends, batch := none, synced := s.synced
    tail := [], conns := [], delivered := s.delivered, refused := s.refused }

end Cores.Commit
