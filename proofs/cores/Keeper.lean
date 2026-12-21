import Model
/-!
# Several cores, second design: routes propose, one keeper accepts

What it models: `wt/multicore/design-2.md`, "The protocol", rules 1 to 16. The history (`Seg`, `Exec`, the order, what is
promised) is that of `Model.lean`; what differs is how a section gets into it.

A resource is a row, a value in an indexed column, a table, a global, ... ; the tables are a value for every resource.
-/
namespace Cores.Keeper
open Cores

/-- What a section does: the resources it has looked at, what it changes, what leaves, and how the route goes on. -/
structure Did (X V L O : Type) where
  looked : List X
  writes : List (X × V)
  out : O
  next : Option L
  deriving Repr, BEq, Hashable

/-- Tables of any shape. -/
class Tables (D : Type) (X V : outParam Type) where
  get : D → X → V
  put : D → List (X × V) → D

structure KProg (R X V L O : Type) where
  start : R → L
  run : R → L → (X → V) → Nat → Did X V L O
  reads : R → Bool

/-- The same program as the one-thread server runs it. -/
def KProg.toProg [Tables D X V] (p : KProg R X V L O) : Prog R D L O where
  start := p.start
  reads := p.reads
  sect r l d t :=
    let a := p.run r l (Tables.get d) t
    ⟨if a.writes.isEmpty then none else some (Tables.put d a.writes), a.out, a.next⟩

/-- `false`: a mistake, or a place where the text of the design can be read so. The number is that of the rule. -/
structure KRules where
  /-- 11: a reading run that finds `closing` set waits until the version is published before it looks at `mark` -/
  closingWaits : Bool := true
  /-- 11: a run on `cur` without a change announces and compares its clock too -/
  curReadsClock : Bool := true
  /-- 11: an announced clock is only ever replaced by a later one, not taken back when the run ends -/
  announceStays : Bool := true
  /-- 13 and 11: while a run has the right of way, `closing` is set, with its clock as mark -/
  wayCloses : Bool := true
  /-- 13 and 5: a run gets the right of way only when all packets of its worker are settled -/
  wayAlone : Bool := true
  /-- 13 and 11: the packet of the run that has the right of way is not compared with clocks that readers have announced only -/
  wayNoFloor : Bool := true
  /-- 9 and "Globals": also a change that needs no disk is answered only when `stored` has reached it -/
  globalWaits : Bool := true
  /-- 5: a run that has seen a change on its way hands over a packet even if it changes nothing -/
  seenHands : Bool := true
  /-- 7: a change that the packet took from an earlier packet must come from exactly that packet -/
  exactly : Bool := true
  /-- 15: a new keeper starts only when the journal process has settled all lines that the old one gave it -/
  journalFirst : Bool := true
  /-- 7: a worker that takes the place of a dead one goes on with its packet numbers -/
  numbersGoOn : Bool := true
  /-- 15: after stepping back every resource counts as changed -/
  backChangesAll : Bool := true
  deriving Repr, BEq

/-- 4: what a worker hands over. `looked`: with the own packet from which the value came, if it was one. -/
structure Packet (R X V L O : Type) where
  no : Nat
  id : Id
  r : R
  l : L
  base : Nat
  gen : Nat
  looked : List (X × Option Nat)
  t : Nat
  did : Did X V L O
  before : List Id
  deriving Repr, BEq, Hashable

inductive Fate | onWay | accepted (k : Nat) (gen : Nat) | refused
  deriving Repr, BEq, Hashable

inductive KPhase (R X V L O : Type)
  | idle
  | ready (r : R) (l : L) (sec : Nat) (changing : Bool)
  /-- a reading run on version `v` (1), before it has a clock -/
  | reading (r : R) (l : L) (sec : Nat) (v : Nat) (before : List Id)
  /-- it has announced the clock `t` and looks whether it may use it (11) -/
  | asked (r : R) (l : L) (sec : Nat) (v : Nat) (before : List Id) (t : Nat)
  /-- a changing run has been computed and is not handed over yet -/
  | computed (q : Packet R X V L O)
  /-- 13: it waits for the right of way, or has it and has not begun -/
  | wants (r : R) (l : L) (sec : Nat)
  | sent (no : Nat)
  deriving Repr, BEq, Hashable

structure KConn (R X V L O : Type) where
  worker : Nat
  todo : List R
  req : Nat
  phase : KPhase R X V L O
  queue : List (Wait O)
  deriving Repr, BEq, Hashable

/-- `mine`: the packets of a worker that it has handed over and whose fate it has not learned yet, in order. -/
structure Worker (R X V L O : Type) where
  mine : List (Packet R X V L O × Fate)
  sent : Nat
  announced : Option Nat
  deriving Repr, BEq, Hashable

inductive KStage | open_ | closing | checking
  deriving Repr, BEq, Hashable, DecidableEq

structure K (R D X V L O : Type) where
  now : Nat
  /-- the accepted changes, one by one; `cap` of a segment is the `mark` of its version -/
  segs : List (Seg R D L O)
  /-- which packet of which worker made it, and what it changed -/
  info : List ((Nat × Nat) × List X)
  cur : Nat
  dur : Nat
  gen : Nat
  ends : List Nat
  keeper : KStage
  floor : Nat
  /-- 13 -/
  way : Option Nat
  /-- with `wayCloses`: the clock of the run that has the right of way -/
  wayClock : Option Nat
  /-- the last change of the batch, how far the journal process is, and the generation whose lines it writes -/
  batch : Option (Nat × Stage × Nat)
  synced : Nat
  /-- a run with the right of way was refused although nothing was lost -/
  blamed : Bool
  workers : List (Worker R X V L O)
  conns : List (KConn R X V L O)
  delivered : List (Id × O)
  refused : List Id
  deriving Repr, BEq, Hashable

inductive KAct
  | tick
  | start (c : Nat)
  | read (c : Nat)       -- 1
  | ask (c : Nat)        -- 11: read the clock and announce it
  | look (c : Nat)       -- 11: compare, then run to the end
  | want (c : Nat)       -- 13: asks for the right of way and gets it
  | change (c : Nat)     -- 3: the changing run
  | hand (c : Nat)       -- 4
  | learn (w : Nat)      -- the worker learns the fate of its first packet
  | leave (c : Nat)      -- 9
  | close | announced | check (w : Nat) | publish  -- 7, 8
  | seal | write | fsyncOk | fsyncFail | rollback   -- the journal process, and 15
  | newKeeper            -- 15: the keeper has died
  | killWorker (w : Nat)
  | killAll (m : Nat) | power (m : Nat)
  deriving Repr, BEq, Hashable

variable {R D X V L O : Type} [BEq X] [Tables D X V]

def K.last (s : K R D X V L O) : Nat := s.segs.length - 1

/-- The last change of a resource up to version `k`: its number, and the packet that made it. -/
def K.lastChange (s : K R D X V L O) (x : X) (k : Nat) : Nat × Option (Nat × Nat) :=
  match ((s.info.take (k + 1)).zipIdx.filter fun (i, _) => i.2.contains x).getLast? with
  | some (i, j) => (j, some i.1)
  | none => (0, none)

/-- What a changing run of worker `w` looks at: version `v`, and over it the packets of its worker that are on their way (5). -/
def own (w : Worker R X V L O) (gen v : Nat) : List (Packet R X V L O) :=
  (w.mine.filter fun (_, f) => match f with | .accepted k g => !(g == gen && k ≤ v) | _ => true).map (·.1)

def source (ps : List (Packet R X V L O)) (x : X) : Option Nat :=
  (ps.filter fun q => q.did.writes.any (·.1 == x)).getLast?.map (·.no)

/-- 7. -/
def K.fits (rules : KRules) (s : K R D X V L O) (w : Nat) (q : Packet R X V L O) : Bool :=
  (q.gen == s.gen || !rules.backChangesAll) && (s.floor ≤ q.t || rules.wayNoFloor && s.way == some q.id.1) &&
  q.looked.all fun (x, from_) =>
    let (j, made) := s.lastChange x s.last
    match from_ with
    | none => j ≤ q.base
    | some n => if rules.exactly then made == some (w, n) else true

def KConn.after (x : KConn R X V L O) (w : Wait O) (r : R) (sec : Nat) (reads : Bool) (next : Option L) : KConn R X V L O :=
  { x with
    queue := x.queue ++ [{ w with more := next.isSome }]
    phase := match next with | some l => if reads then .ready r l (sec + 1) false else .wants r l (sec + 1) | none => .idle }

def K.setConn (s : K R D X V L O) (c : Nat) (x : KConn R X V L O) : K R D X V L O := { s with conns := s.conns.set c x }
def K.setWorker (s : K R D X V L O) (w : Nat) (x : Worker R X V L O) : K R D X V L O := { s with workers := s.workers.set w x }

/-- May a waiting answer leave? As in `Model.lean`, with all lost ranges kept (F2). -/
def K.verdict (s : K R D X V L O) (w : Wait O) : Verdict :=
  if w.free then .yes
  else if w.gen = s.gen then if w.k ≤ s.dur then .yes else .notYet
  else if w.k ≤ s.ends.getD w.gen 0 then .yes else .lost

/-- All processes start again from the file. -/
def K.restart (s : K R D X V L O) (m : Nat) : K R D X V L O :=
  { s with
    segs := modifyAt (s.segs.take (m + 1)) m ({ · with cap := none }), info := s.info.take (m + 1)
    cur := m, dur := m, gen := 0, ends := [], keeper := .open_, way := none, wayClock := none, batch := none, synced := m
    workers := s.workers.map fun _ => ⟨[], 0, none⟩
    conns := s.conns.map fun x => { x with phase := .idle, queue := [] } }

/-- A section that changes nothing stands among the others on its version by its clock. -/
def insertRead (g : Seg R D L O) (e : Exec R L O) : Seg R D L O :=
  { g with reads := g.reads.takeWhile (·.t ≤ e.t) ++ e :: g.reads.dropWhile (·.t ≤ e.t) }

/-- 15: back to the last stored version. A run that has the right of way has not been refused by anybody; its packet will be. -/
def K.back (s : K R D X V L O) : K R D X V L O :=
  { s with
    segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), info := s.info.take (s.dur + 1)
    cur := s.dur, gen := s.gen + 1, ends := s.ends ++ [s.dur], keeper := .open_, batch := none
    conns := s.conns.map fun x => match x.phase with -- a run on a version that is lost begins again
      | .reading r l sec v _ | .asked r l sec v _ _ => if v ≤ s.dur then x else { x with phase := .ready r l sec false }
      | _ => x }

def step (p : KProg R X V L O) (rules : KRules) (s : K R D X V L O) : KAct → Option (K R D X V L O)
  | .tick => some { s with now := s.now + 1 }
  | .start c => do
    let x ← s.conns[c]?
    match x.phase, x.todo, x.queue with
    | .idle, r :: rest, [] =>
      some (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 (!p.reads r) })
    | _, _, _ => none
  | .read c => do
    let x ← s.conns[c]?
    match x.phase, x.queue with
    | .ready r l sec false, [] => some (s.setConn c { x with phase := .reading r l sec s.dur (s.delivered.map (·.1)) })
    | _, _ => none
  | .ask c => do
    let x ← s.conns[c]?
    let w ← s.workers[x.worker]?
    match x.phase with
    | .reading r l sec v b =>
      some ((s.setConn c { x with phase := .asked r l sec v b s.now }).setWorker x.worker { w with announced := some s.now })
    | _ => none
  | .look c => do
    let x ← s.conns[c]?
    let w ← s.workers[x.worker]?
    match x.phase with
    | .asked r l sec v b t =>
      let g ← s.segs[v]?
      let a := p.run r l (Tables.get g.d) t
      let busy := s.keeper != .open_ || (rules.wayCloses && s.wayClock.isSome)
      let mark := match g.cap, if rules.wayCloses && v == s.last then s.wayClock else none with
        | some a, some b => some (min a b) | some a, none => some a | none, b => b
      if rules.closingWaits && s.keeper != .open_ then none else
      let s := if rules.announceStays then s else s.setWorker x.worker { w with announced := none }
      if !a.writes.isEmpty then
        if sec = 0 then some (s.setConn c { x with phase := .ready r l sec true }) else none -- 2
      else if (v = s.cur && !busy) || (match mark with | none => true | some m => t ≤ m) then
        let e : Exec R L O := ⟨(c, x.req, sec), r, l, t, false, a.out, a.next, b⟩
        some { s.setConn c (x.after ⟨e.id, a.out, v ≤ s.dur, v, s.gen, false⟩ r sec (p.reads r) a.next) with
          segs := modifyAt s.segs v (insertRead · e) }
      else if v < s.cur then some (s.setConn c { x with phase := .reading r l sec s.cur b }) -- once more, on `cur`
      else none
    | _ => none
  | .want c => do -- 13
    let x ← s.conns[c]?
    let w ← s.workers[x.worker]?
    match x.phase, x.queue, s.way with
    | .wants r l sec, [], none =>
      if (rules.wayAlone && !w.mine.isEmpty) || s.keeper != .open_ then none else
      some { s.setConn c { x with phase := .ready r l sec true } with way := some c, wayClock := some s.now }
    | _, _, _ => none
  | .change c => do
    let x ← s.conns[c]?
    let w ← s.workers[x.worker]?
    match x.phase, x.queue with
    | .ready r l sec true, [] =>
      if sec > 0 && s.way != some c then none else
      let g ← s.segs[s.cur]?
      let mine := own w s.gen s.cur
      let d := mine.foldl (fun d q => Tables.put d q.did.writes) g.d
      let t := if sec > 0 && rules.wayCloses then s.wayClock.getD s.now else s.now
      let a := p.run r l (Tables.get d) t
      let q : Packet R X V L O :=
        ⟨w.sent, (c, x.req, sec), r, l, s.cur, s.gen, a.looked.map fun x => (x, source mine x), t, a, s.delivered.map (·.1)⟩
      some (s.setConn c { x with phase := .computed q })
    | _, _ => none
  | .hand c => do
    let x ← s.conns[c]?
    let w ← s.workers[x.worker]?
    match x.phase with
    | .computed q =>
      if q.gen != s.gen && q.id.2.2 = 0 then some (s.setConn c { x with phase := .ready q.r q.l 0 true }) else
      let onlyRead := q.did.writes.isEmpty && (!rules.seenHands || q.looked.all (·.2.isNone))
      if onlyRead && s.way != some c then -- 9: no packet
        if rules.curReadsClock then
          some (s.setConn c { x with phase := .reading q.r q.l q.id.2.2 q.base q.before })
        else
          if q.gen != s.gen then none else
          let e : Exec R L O := ⟨q.id, q.r, q.l, q.t, false, q.did.out, q.did.next, q.before⟩
          some { s.setConn c (x.after ⟨e.id, q.did.out, false, q.base, s.gen, false⟩ q.r q.id.2.2 (p.reads q.r) q.did.next) with
            segs := modifyAt s.segs q.base (insertRead · e) }
      else
        let q := { q with no := w.sent }
        some ((s.setConn c { x with phase := .sent q.no }).setWorker x.worker { w with mine := w.mine ++ [(q, .onWay)], sent := w.sent + 1 })
    | _ => none
  | .learn i => do
    let w ← s.workers[i]?
    match w.mine with
    | (q, f) :: rest =>
      let c := q.id.1
      let x ← s.conns[c]?
      let s := s.setWorker i { w with mine := rest }
      let gone := q.id.2.1 != x.req
      match f with
      | .onWay => none
      | .accepted k g =>
        let stop := if s.way == some c then { s with way := none, wayClock := none } else s
        let free := !rules.globalWaits
        some (stop.setConn c (x.after ⟨q.id, q.did.out, free, k, g, false⟩ q.r q.id.2.2 (p.reads q.r) q.did.next))
      | .refused =>
        if gone then some s
        else if q.id.2.2 = 0 then some (s.setConn c { x with phase := .ready q.r q.l 0 true })
        else -- it cannot run again: 500, or the stream ends
          let stop := if s.way == some c then { s with way := none, wayClock := none } else s
          some { stop.setConn c { x with phase := .idle } with refused := s.refused ++ [q.id] }
    | [] => none
  | .leave c => do
    let x ← s.conns[c]?
    match x.queue with
    | [] => none
    | w :: rest => match s.verdict w with
      | .yes => some { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
      | .lost => some { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
      | .notYet => none
  | .close => if s.keeper == .open_ then some { s with keeper := .closing } else none
  | .announced =>
    if s.keeper == .closing then
      some { s with keeper := .checking, floor := s.workers.foldl (fun f w => max f (w.announced.getD 0)) s.floor }
    else none
  | .check i => do
    if s.keeper != .checking then none else
    let w ← s.workers[i]?
    let n := w.mine.findIdx fun (_, f) => f == .onWay
    let (q, _) ← w.mine[n]?
    let c := q.id.1
    if s.way.isSome && s.way != some c then none else -- 13
    let settle (f : Fate) := s.setWorker i { w with mine := w.mine.set n (q, f) }
    let g ← s.segs[s.last]?
    if s.fits rules i q then
      if q.did.writes.isEmpty then
        let e : Exec R L O := ⟨q.id, q.r, q.l, q.t, false, q.did.out, q.did.next, q.before⟩
        some { settle (.accepted s.last s.gen) with
          segs := modifyAt s.segs s.last (insertRead · e), floor := max s.floor q.t }
      else
        let e : Exec R L O := ⟨q.id, q.r, q.l, q.t, true, q.did.out, q.did.next, q.before⟩
        some { settle (.accepted (s.last + 1) s.gen) with
          segs := s.segs ++ [⟨Tables.put g.d q.did.writes, some e, [], none⟩]
          info := s.info ++ [((i, q.no), q.did.writes.map (·.1))]
          floor := max s.floor q.t }
    else some { settle .refused with blamed := s.blamed || (s.way == some c && q.gen == s.gen) }
  | .publish => -- the marks, then `cur`
    if s.keeper == .checking then
      let low (v : Nat) : Option Nat :=
        ((s.segs.drop (v + 1)).flatMap fun g => (g.made.toList ++ g.reads).map (·.t)).foldl (fun m t => some (match m with | none => t | some a => min a t)) none
      some { s with keeper := .open_, cur := s.last, segs := s.segs.zipIdx.map fun (g, v) => { g with cap := low v } }
    else none
  | .seal => if s.batch.isNone && s.dur < s.cur then some { s with batch := some (s.cur, .sealed, s.gen) } else none
  | .write => match s.batch with
    | some (k, .sealed, g) => some { s with batch := some (k, .written, g) }
    | _ => none
  | .fsyncOk => match s.batch with
    | some (k, .written, g) => some { s with batch := none, synced := if g = s.gen then k else s.synced, dur := min k s.last }
    | _ => none
  | .fsyncFail => match s.batch with
    | some (k, .written, g) => some { s with batch := some (k, .failed, g) }
    | _ => none
  | .rollback => match s.batch with
    | some (_, .failed, _) => if s.keeper == .open_ then some s.back else none
    | _ => none
  | .newKeeper =>
    if rules.journalFirst && s.batch.isSome then none else
    -- without `journalFirst` the journal process still stores the lines it has: `synced` moves without the new keeper
    let s' := s.back
    some { s' with batch := s.batch }
  | .killWorker i => do -- its packets still count, its connections break
    let w ← s.workers[i]?
    let mine := s.conns.zipIdx.any fun (x, c) => x.worker == i && s.way == some c
    let s := if mine then { s with way := none, wayClock := none } else s
    some { s.setWorker i { w with mine := w.mine.map fun (q, f) => ({ q with id := (q.id.1, q.id.2.1, q.id.2.2) }, f), sent := if rules.numbersGoOn then w.sent else 0 } with
      conns := s.conns.map fun x => if x.worker == i then { x with phase := .idle, queue := [] } else x }
  | .killAll m =>
    let (lo, hi) := match s.batch with | none => (s.dur, s.dur) | some (k, .sealed, _) => (s.dur, k) | some (k, _) => (k, k)
    if lo ≤ m ∧ m ≤ hi ∧ m < s.segs.length then some (s.restart m) else none
  | .power m =>
    let hi := match s.batch with | some (k, _) => k | none => s.dur
    if s.synced ≤ m ∧ m ≤ hi ∧ m < s.segs.length then some (s.restart m) else none

def init (d : D) (workers : Nat) (todo : List (Nat × List R)) : K R D X V L O :=
  { now := 0, segs := [⟨d, none, [], none⟩], info := [((0, 0), [])], cur := 0, dur := 0, gen := 0, ends := [], keeper := .open_, floor := 0
    way := none, wayClock := none, batch := none, synced := 0, blamed := false, workers := List.replicate workers ⟨[], 0, none⟩
    conns := todo.map fun (w, t) => ⟨w, t, 0, .idle, []⟩, delivered := [], refused := [] }

/-- The history of this design as a state of the first one, for what both promise. -/
def K.hist (s : K R D X V L O) : St R D L O :=
  { now := s.now, segs := s.segs, lock := none, cur := s.cur, dur := s.dur, gen := s.gen, ends := s.ends, batch := none, synced := s.synced
    tail := [], conns := [], delivered := s.delivered, refused := s.refused }

end Cores.Keeper
