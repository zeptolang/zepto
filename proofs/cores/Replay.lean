import Model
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

/-- What the prototype does (wt/mc-proto); a failed fsync ends it, so `lossKept` and `cutSynced` do not matter. -/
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
  /-- reruns that the model does not have: a route on a snapshot begins a change of which nothing comes -/
  extra : Nat := 0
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
      let m := { m with s := m.s.setConn i { x with todo := [route (ws.filter fun _ => true)] } }
      pure ({ m with s := ← need (step prog today m.s (.start i)) "the model cannot start a request here" }, c)
    | "snap", [_, k] => do
      let m ← act (.snap i)
      match (← conn m).phase with
      | .snap _ _ _ k' _ => want "the snapshot" k' (m.base + k)
      | _ => throw "no snapshot"
      pure (m, c)
    | "lock", _ => pure (← act (.lock i), c)
    | "end", [_, e, w, out, failed, last] => do
      let snapped ← match (← conn m).phase with | .snap _ _ _ k _ => pure (some k) | .locked .. => pure none | _ => throw "it does not run"
      let m' ← act (.run i)
      let some q := (← conn m').queue.getLast? | throw "it starts again in the model"
      if (← conn m').req != (← conn m).req || m'.s.order.length = m.s.order.length then throw "it starts again in the model, and is over in the code"
      want "what it has read" q.out (out.toUInt64, failed = 1)
      want "the number that its answer waits for" (if snapped.isSome || e = 1 then 0 else m.seq0 + q.k - m.base) w
      want "the number of changes" m'.s.last (m.base + last)
      let g := (m'.s.segs[m'.s.last]?).map (·.d.1.rows.size)
      pure (m', { c with sections := c.sections + 1, changes := c.changes + (m'.s.last - m.s.last), rows := max c.rows (g.getD 0)
                         behind := max c.behind (m.s.last - snapped.getD m.s.last) })
    | "again", _ => do
      let x ← conn m
      let .snap r l _ k _ := x.phase | throw "it does not run on a snapshot"
      let m' ← act (.run i)
      let c := { c with reruns := c.reruns + 1 }
      if let .ready _ _ _ true _ := (← conn m').phase then if (← conn m').queue.length = x.queue.length then return (m', c)
      -- the model has no step for this: it only looks at what comes of a route
      let g ← need m.s.segs[k]? "no such tables"
      if !(r.run l g.d m.s.now).tried then throw "it starts again in the code, without a reason"
      pure ({ m with s := m.s.setConn i { x with phase := .ready r (prog.start r) 0 true none } }, { c with extra := c.extra + 1 })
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

end Cores.Replay
