import Model
import Reclaim
import Std.Data.TreeMap
/-!
# A trace of the real store, step by step in the model

`tie/sched.c` runs the C code of a runtime under a random schedule and writes a line for every step of `Model.lean`, with the
numbers and digests that the C code gave. `event` makes the same step with `step` and compares. `prog` is what the routes of
`sched.c` do, on tables that are easy to compare; its numbers (operations, digests) are those of `sched.c`.
-/
namespace Cores.Replay
open Std (TreeMap)

structure Row where
  key : Nat
  name : Nat
  tags : List Nat

/-- `ids`: the row that has a name, for the rule that names are unique. `last`: the highest id ever used. -/
structure Tab where
  rows : TreeMap Nat Row := {}
  ids : TreeMap Nat Nat := {}
  last : Nat := 0

abbrev D := Tab × Tab

/-- operation, table, id, key, name (sched.c, `Op`) -/
structure Op where
  (k t i x y : Nat)

structure Route where
  reads : Bool
  /-- how it ends (0: the route is over, 1: `fetch`, 2: `send`), and what it does -/
  secs : List (Nat × List Op)

def mix (h x : UInt64) : UInt64 := let h := (h ^^^ x) * 1099511628211; h ^^^ (h >>> 29)
def mixN (h : UInt64) (x : Nat) : UInt64 := mix h x.toUInt64
def mixRow (h : UInt64) (i : Nat) (r : Row) : UInt64 :=
  r.tags.foldl mixN (mixN (mixN (mixN (mixN h i) r.key) r.name) r.tags.length)
def Tab.mix (t : Tab) (p : Row → Bool) (h : UInt64) : UInt64 :=
  let (h, n) := t.rows.foldl (fun (h, n) i r => if p r then (mixRow h i r, n + 1) else (h, n)) (h, 0)
  mixN h n
def D.digest (d : D) : UInt64 := mixN (d.2.mix (fun _ => true) (mixN (d.1.mix (fun _ => true) 0) d.1.last)) d.2.last

/-- A section on its way. `tried`: it has begun a change, whatever became of it. -/
structure Run where
  d : D
  acc : UInt64
  changed : Bool := false
  failed : Bool := false
  tried : Bool := false

def Run.op (now : Nat) (s : Run) (o : Op) : Run :=
  let t := if o.t = 0 then s.d.1 else s.d.2
  let say (x : UInt64) : Run := { s with acc := mix s.acc x }
  let one (i : Option Nat) : Run := match i.bind fun i => (t.rows[i]?).map (i, ·) with
    | some (i, r) => { s with acc := mixRow s.acc i r }
    | none => say 0
  let put (s : Run) (t : Tab) : Run := { s with d := if o.t = 0 then (t, s.d.2) else (s.d.1, t), changed := true, tried := true }
  let add (s : Run) (key name : Nat) : Run :=
    let t := if o.t = 0 then s.d.1 else s.d.2
    let id := t.last + 1
    if s.failed then s
    else if t.ids.contains name then { s with failed := true, tried := true }
    else { put s ⟨t.rows.insert id ⟨key, name, []⟩, t.ids.insert name id, id⟩ with acc := mixN s.acc id }
  let set (r : Row) (new : Row) : Run :=
    if (t.ids[new.name]?).any (· != o.i) then { s with failed := true, tried := true, changed := true }
    else { put s { t with rows := t.rows.insert o.i new, ids := (t.ids.erase r.name).insert new.name o.i } with acc := mix s.acc 1 }
  /- `try`: a change that is refused stays without effect, but a row that was touched is written once more -/
  let caught (r : Run) : Run := if r.failed then { r with failed := false, acc := mix s.acc 409 } else r
  if s.failed then s else match o.k with
  | 0 | 1 => { s with acc := t.mix (fun _ => true) s.acc }
  | 2 => say t.rows.size.toUInt64
  | 3 => say (t.rows.foldl (fun n _ (r : Row) => if r.key = o.x then n + 1 else n) 0 : Nat).toUInt64
  | 4 => { s with acc := t.mix (·.key = o.x) s.acc }
  | 5 => one t.ids[o.y]?
  | 6 => one (some o.i)
  | 7 => { s with acc := t.mix (fun r => r.key = o.x && r.name = o.y) s.acc }
  | 8 => say now.toUInt64
  | 9 => add s o.x o.y
  | 10 => caught (add s o.x o.y)
  | 16 => (List.range o.i).foldl (fun s j => add s (j % 5) (o.y + j)) s
  | 17 => { s with failed := true }
  | k => match t.rows[o.i]? with
    | none => say 0
    | some r => match k with
      | 11 => set r { r with key := o.x, name := o.y }
      | 12 => caught (set r { r with key := o.x, name := o.y })
      | 13 => set r { r with tags := (if r.tags.length ≥ 8 then [] else r.tags) ++ [o.x] }
      | 14 => set r r
      | _ => { put s { t with rows := t.rows.erase o.i, ids := t.ids.erase r.name } with acc := mix s.acc 1 }

def Route.run (r : Route) (l : Nat × UInt64) (d : D) (now : Nat) : Run := ((r.secs.getD l.1 (0, [])).2).foldl (Run.op now) { d, acc := l.2 }

abbrev Out := UInt64 × Bool -- the digest of everything it has read, and whether it failed

def prog : Prog Route D (Nat × UInt64) Out where
  start _ := (0, 0)
  reads r := r.reads
  sect r l d now :=
    let s := r.run l d now
    if s.failed then ⟨none, (mix s.acc 666, true), none⟩
    else ⟨if s.changed then some s.d else none, (s.acc, false), if (r.secs.getD l.1 (0, [])).1 = 0 then none else some (l.1 + 1, s.acc)⟩

/-- What the prototype does (branch `mc-proto`); a failed fsync ends it, so `lossKept` and `cutSynced` do not matter. -/
def today : Rules := { clockCapped := false, effectWaits := false, cutSynced := false, openSyncs := false, lossKept := false }

/-- The model beside the trace. The C code counts changes from the last start: `base` changes were there then, and `seq0` is the
number that its journal gave the last of them. -/
structure Sim where
  s : St Route D (Nat × UInt64) Out
  base : Nat := 0
  seq0 : Nat := 0

structure Counts where
  steps : Nat := 0
  sections : Nat := 0
  changes : Nat := 0
  reruns : Nat := 0
  crashes : Nat := 0
  /-- of these, thrown away without a result (`Act.again`): it began a change of which nothing came -/
  extra : Nat := 0
  /-- known: `fetch` tells what is not on the disk yet, and does not wait as `send` does (one rule in the model, `effectWaits`) -/
  fetched : Nat := 0
  /-- known: a later section that looks at no table takes no lock, so its answer does not wait, though the route has seen more -/
  unlocked : Nat := 0
  /-- how many changes a reader was behind when it ended -/
  behind : Nat := 0
  rows : Nat := 0

def nat (s : String) : Nat := s.toNat?.getD 0
def need (o : Option α) (what : String) : Except String α := match o with | some a => .ok a | none => .error what
def want [BEq α] [ToString α] (what : String) (model code : α) : Except String Unit :=
  if model == code then .ok () else .error s!"{what}: {model} in the model, {code} in the code"

/-- `reads nsecs (then nops (k t i x y)*)*` -/
def route (ws : List Nat) : Route :=
  let rec ops : Nat → List Nat → List Op → List Op × List Nat
    | n + 1, k :: t :: i :: x :: y :: ws, os => ops n ws (os ++ [⟨k, t, i, x, y⟩])
    | _, ws, os => (os, ws)
  let rec secs : Nat → List Nat → List (Nat × List Op)
    | n + 1, e :: k :: ws => let (os, ws) := ops k ws []; (e, os) :: secs n ws
    | _, _ => []
  match ws with
  | r :: n :: ws => ⟨r = 1, secs n ws⟩
  | _ => ⟨false, []⟩

def event (m : Sim) (c : Counts) (line : String) : Except String (Sim × Counts) := do
  let (body, state) := match line.splitOn " | " with | [a, b] => (a, b.splitOn " ") | _ => (line, [])
  let what :: args := body.splitOn " " | throw "an empty line"
  let ns := args.map nat
  let c := { c with steps := c.steps + 1 }
  let i := ns.headD 0
  let act (a : Act) : Except String Sim := return { m with s := ← need (step prog today m.s a) s!"the model cannot do this ({what})" }
  let conn (m : Sim) := need (m.s.conn? i) "no such connection"
  let (m, c) ← match what, ns with
    | "route", _ :: ws => do
      let x ← conn m
      let m := { m with s := m.s.setConn i { x with todo := [route ws] } }
      pure ({ m with s := ← need (step prog today m.s (.start i)) "the model cannot start a request here" }, c)
    | "snap", [_, k] => do
      let m ← act (.snap i)
      match (← conn m).phase with
      | .snap _ _ _ k' _ => want "the snapshot" k' (m.base + k)
      | _ => throw "no snapshot"
      pure (m, c)
    | "lock", _ => pure (← act (.lock i), c)
    | "end", [_, e, w, out, failed, last] => do
      let x ← conn m
      -- known (`Counts.unlocked`): a later section that looks at nothing takes no lock, whoever has it; in the model it takes it
      let bare := x.phase matches .ready _ _ (_ + 1) _ _
      let s ← if bare then need (step prog today { m.s with lock := none } (.lock i)) "it cannot go on" else pure m.s
      let snapped ← match (← conn { m with s }).phase with
        | .snap _ _ _ k _ => pure (some k) | .locked .. => pure none | _ => throw "it does not run"
      let s ← need (step prog today s (.run i)) "the model cannot do this (end)"
      let x ← need (s.conn? i) "no such connection"
      let some q := x.queue.getLast? | throw "it starts again in the model, and is over in the code"
      if s.order.length = m.s.order.length then throw "it starts again in the model, and is over in the code"
      want "what it has read" q.out (out.toUInt64, failed = 1)
      want "the number that its answer waits for" (if snapped.isSome || bare || e = 1 then 0 else m.seq0 + q.k - m.base) w
      want "the number of changes" s.last (m.base + last)
      let s := if bare then { s.setConn i { x with queue := x.queue.dropLast ++ [{ q with free := true }] } with lock := m.s.lock } else s
      let early := if snapped.isNone && q.k > m.s.dur then 1 else 0
      pure ({ m with s }, { c with
        sections := c.sections + 1, changes := c.changes + (s.last - m.s.last), behind := max c.behind (s.last - snapped.getD s.last)
        rows := max c.rows ((s.segs[s.last]?).elim 0 (·.d.1.rows.size))
        fetched := c.fetched + (if e = 1 then early else 0), unlocked := c.unlocked + (if bare && e != 1 then early else 0) })
    | "again", _ => do
      let .snap r l _ k _ := (← conn m).phase | throw "it does not run on a snapshot"
      let c := { c with reruns := c.reruns + 1 }
      let m' ← act (.run i)
      if (← conn m').phase matches .ready _ _ _ true _ then if m'.s.order.length = m.s.order.length then return (m', c)
      let g ← need m.s.segs[k]? "no such tables"
      if !(r.run l g.d m.s.now).tried then throw "it starts again in the code, without a reason"
      pure (← act (.again i), { c with extra := c.extra + 1 })
    | "leave", _ => do
      let m' ← act (.leave i)
      if m'.s.refused.length != m.s.refused.length then throw "the answer leaves, and the model says 500"
      pure (m', c)
    | "stay", _ => do -- an event waits in the code, also where the model lets everything out (`effectWaits := false`)
      let w ← need (← conn m).queue.head? "no answer waits in the model"
      if m.s.verdict today w == .yes && !(w.free && w.more) then throw "the answer waits, and may leave in the model"
      pure (m, c)
    | "seal", [k] => do
      let m ← act .seal
      want "what is sealed" m.s.last (m.base + k)
      pure (m, c)
    | "write", _ => pure (← act .write, c)
    | "fsync", _ => pure (← act .fsyncOk, c)
    | "show1", _ => pure (← act .show1, c)
    | "show2", _ => pure (← act .show2, c)
    | "tick", _ => pure (← act .tick, c)
    | "index", _ => pure (m, c) -- a batch without lines: only an index was missing
    | "kill", _ | "power", _ => do
      let n := Int.toNat (m.base + (args.headD "").toInt?.getD 0)
      let m ← act (if what = "kill" then .kill n else .power n 0)
      return ({ m with base := m.s.last }, { c with crashes := c.crashes + 1 })
    | "open", [seq0, d, _] => do
      let g ← need m.s.segs[m.s.last]? "no tables"
      want "the tables after the start" (D.digest g.d).toNat d
      pure ({ m with seq0 }, c)
    | _, _ => throw s!"the store: {line}"
  if let [cur, dur] := state then
    want "the snapshot for readers" m.s.cur (m.base + nat cur)
    want "what counts as stored" m.s.dur (m.base + nat dur)
  return (m, c)

/-! ## The reader of `mc_begin`

For the lines `p ...` (sched.c, `stale`) the model is `Reclaim.Proto`, in which the blocks of old snapshots are used again. -/

structure Begin where
  s : Reclaim.Proto := ⟨0, 1 :: List.replicate 99 0, 2, none, none, none, false⟩
  /-- where each block of the model lies in the shared memory; 0: it was not used yet -/
  places : List Nat := List.replicate 100 0
  /-- the epoch of every snapshot that was shown, and its number in the model -/
  numbers : List (Nat × Nat) := []
  /-- the number of the snapshot that the reader has taken, when the second look was content -/
  took : Nat := 0

/-- The block of the reader is free, or holds a later snapshot (`Reclaim.broken` sees only the first). -/
def Begin.lost (b : Begin) : Bool := b.took != 0 && b.s.addr.any fun i => b.s.mem.getD i 0 != b.took

/-- Two blocks change their names, so that the free block that the model takes next is the one that the code has taken. -/
def Begin.swap (b : Begin) (i j : Nat) : Begin :=
  let f k := if k = i then j else if k = j then i else k
  let flip (l : List Nat) := l.mapIdx fun k _ => l.getD (f k) 0
  { b with places := flip b.places, s := { b.s with cur := f b.s.cur, mem := flip b.s.mem, addr := b.s.addr.map f } }

/-- `twice`: the store is repaired. -/
def Begin.event (twice : Bool) (b : Begin) (line : String) : Except String Begin := do
  let act (b : Begin) (a : Reclaim.PAct) : Except String Begin :=
    return { b with s := ← need (Reclaim.pstep twice b.s a) s!"mc_begin: the model cannot do this ({line})" }
  let place (a : Nat) := need (b.places.findIdx? (· == a)) "mc_begin: no snapshot lies there"
  match (line.splitOn " ").drop 1 with
  | ["publish", a, e] =>
    if b.numbers.isEmpty then return { b with places := b.places.set 0 (nat a), numbers := [(nat e, 1)] }
    let i ← match b.places.findIdx? (· == nat a) with | some i => pure i | none => place 0
    let j ← need (b.s.mem.findIdx? (· == 0)) "mc_begin: no free block in the model"
    let b ← act (b.swap i j) .publish
    return { b with places := b.places.set j (nat a), numbers := (nat e, b.s.next - 1) :: b.numbers }
  | ["free", a] => act b (.free (← place (nat a)))
  | ["load", a] => want "mc_begin: the block of the newest snapshot" (b.places.getD b.s.cur 0) (nat a); act b .load
  | ["number"] => act b .number
  | ["announce", v] => -- 0 in the model: what it has read is no epoch, the block was free or held something else
    want "mc_begin: the announced number" (b.s.number.getD 0) ((b.numbers.lookup (nat v)).getD 0); act b .announce
  | ["check", ok] =>
    let b ← act b .check
    want "mc_begin: the second look is content" b.s.reads (ok == "1")
    return { b with took := if b.s.reads then b.s.mem.getD b.s.cur 0 else 0 }
  | _ => throw s!"the store: {line}"

end Cores.Replay
