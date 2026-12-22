import Model
import Std.Data.TreeMap
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Is what clients saw right?

`history.py` writes down what parallel clients of the whole server saw. Here `service` says what the routes of `service.zepto`
do, and a round is right if its sections, in the order that the server claims (X-Pos: `2 * k` for change `k`, `2 * k + 1` for those
that saw `k` changes and changed nothing), pass `Cores.serial`, leave the data that the server shows after the next start, and stand
in an order that clients could observe: what had left the service before a request was sent stands before it.

X-Pos is only told for the last section of a route. The others (`pay`, `ask`: up to `fetch`; the streams: every part) are given a place
by `search`: a change must be one that nobody claims and must give the id that the client saw; a section that only reads gets the first place
after the section before it at which it reads what was seen. That is a guess, and `serial` and `time` judge it like the rest.
-/
namespace Cores.History
open Std (TreeMap HashMap HashSet)

structure Row where
  name : String
  n : Nat
  tags : Nat := 0
  note : String := ""

structure D where
  rows : TreeMap Nat Row := {}
  ids : TreeMap String Nat := {}
  last : Nat := 0

structure Rt where
  what : String
  id : Nat
  to : Nat
  n : Nat
  name : String

abbrev L := Nat × Nat -- the number of the section, and what the route remembers
abbrev O := Nat × String -- the status (0: a request to another service), and the text if it is no error

def D.show (d : D) (i : Nat) : String := match d.rows[i]? with | some r => s!"{i} {r.name} {r.n} {r.tags} {r.note}" | none => "?"
def D.add (d : D) (name : String) (n : Nat) : Option D := -- none: the name is taken
  if d.ids.contains name then none else some ⟨d.rows.insert (d.last + 1) { name, n }, d.ids.insert name (d.last + 1), d.last + 1⟩
def D.put (d : D) (i : Nat) (r : Row) : Option D :=
  if (d.ids[r.name]?).any (· != i) then none
  else some { d with rows := d.rows.insert i r, ids := (d.ids.erase ((d.rows[i]?).elim "" (·.name))).insert r.name i }

def D.sum (d : D) : Nat := d.rows.foldl (fun h i r => (h * 31 + i * 7 + r.n + r.name.length + r.tags + r.note.length) % 1000000007) 0

/-- service.zepto -/
def service : Prog Rt D L O where
  start _ := (0, 0)
  reads r := ["get", "find", "sum", "slow", "now", "dump", "feed"].contains r.what
  sect r l d t :=
    let fail (status : Nat) : Done D L O := ⟨none, (status, ""), none⟩
    let done (d : Option D) (f : D → String) : Done D L O := match d with | some d => ⟨some d, (200, f d), none⟩ | none => fail 409
    let say (s : String) : Done D L O := ⟨none, (200, s), none⟩
    let size := d.rows.size
    match r.what, l with
    | "add", _ => done (d.add r.name r.n) fun d => d.show d.last
    | "stamp", _ => done (d.add r.name 0) fun d => s!"{t} {d.last}"
    | "many", _ =>
      let d' := (List.range 3).foldl (fun d i => d.bind (·.add s!"{r.name}.{i}" i)) (some d)
      if d'.isSome && r.n % 2 = 1 then fail 418 else done d' fun d => s!"{d.rows.size}"
    | "once", _ => match d.ids[r.name]? with
      | some i => say s!"old {i}"
      | none => done (d.add r.name 1) fun d => s!"new {d.last}"
    | "find", _ => match d.ids[r.name]? with | some i => say (d.show i) | none => fail 404
    | "sum", _ => say s!"{size} {d.sum}"
    | "slow", _ =>
      let h := d.sum
      say s!"{(List.range 60).foldl (fun x k => (x * 31 + h + ((d.ids[s!"h{k / 2 + 1}"]?).getD 0)) % 1000000007) 0}"
    | "now", _ => say s!"{t} {size}"
    | "pay", (0, _) | "ask", (0, _) => ⟨none, (0, s!"{r.name} {size}"), some (1, size)⟩
    | "pay", (_, n) => done (d.add r.name n) fun d => s!"{n} {d.last}"
    | "ask", (_, n) => say s!"{n} {size}"
    | "live", (0, _) => match d.add r.name 0 with | some d => ⟨some d, (200, s!"{d.last}"), some (1, 0)⟩ | none => fail 409
    | "live", _ => done (d.add (r.name ++ "+") 1) fun d => s!"{d.last} {d.rows.size}"
    | "feed", (0, _) => ⟨none, (200, s!"{size}"), some (1, 0)⟩
    | "feed", _ => say s!"{size}"
    | what, _ => match d.rows[r.id]? with
      | none => fail 404
      | some x => match what with
        | "get" => say (d.show r.id)
        | "set" => done (d.put r.id { x with name := r.name, n := r.n }) (·.show r.id)
        | "patch" => done (d.put r.id { x with name := r.name }) (·.show r.id)
        | "copy" => match d.rows[r.to]? with | some y => done (d.put r.id { x with note := y.name }) (·.show r.id) | none => fail 404
        | "torn" => fail (if (d.put r.id { x with name := r.name }).isSome then 400 else 409)
        | "tag" => done (d.put r.id { x with tags := x.tags + 1 }) (·.show r.id)
        | "del" => done (some { d with rows := d.rows.erase r.id, ids := d.ids.erase x.name }) fun d => s!"{d.rows.size}"
        | "move" =>
          if !d.rows.contains r.to then fail 404
          else if r.id = r.to then done (some d) fun _ => s!"{x.n} {x.n}"
          else if x.n < r.n then fail 409
          else done (((d.put r.id { x with n := x.n - r.n }).bind fun d => (d.rows[r.to]?).bind fun y => d.put r.to { y with n := y.n + r.n }))
            fun d => s!"{x.n - r.n} {((d.rows[r.to]?).elim 0 (·.n))}"
        | _ => fail 500

/-- A section of which somebody saw something, or that may have run unseen before a kill (`out = none`). -/
structure Part where
  id : Id
  r : Rt
  l : L
  out : Option O
  /-- the clock that its answer tells -/
  t : Nat := 0
  pos : Option Nat := none
  /-- what had left the service when the request was sent (of every client the last), or the section before this one -/
  before : List Id

abbrev E := Exec Rt L O

/-- One round: the sections with X-Pos by their place, the others, how many changes the file held and the rows after the new start. -/
structure Round where
  told : HashMap Nat (List Part) := {}
  free : List Part := []
  changes : Nat := 0
  final : List String := []
  killed : Bool := false

/-- Seen by a client, so it has to stand somewhere. After a kill what `fetch` told may be lost (known: it does not wait for the disk). -/
def Round.owes (w : Round) (p : Part) : Bool := p.out.isSome && !(w.killed && p.id.2.2 = 0 && (p.r.what = "pay" || p.r.what = "ask"))

/-- An order on its way: after `k` changes; `order` is backwards. -/
structure Path where
  k : Nat := 0
  d : D := {}
  order : List E := []
  placed : HashSet Id := {}
  free : List Part

def Part.run (p : Part) (d : D) : Done D L O := service.sect p.r p.l d p.t
def Part.fits (p : Part) (d : D) (change : Bool) : Bool := let a := p.run d; a.new.isSome == change && p.out.all (· == a.out)
def Path.may (s : Path) (p : Part) : Bool := p.before.all s.placed.contains
def Path.put (s : Path) (p : Part) : Path :=
  let a := p.run s.d
  { s with d := a.new.getD s.d, k := if a.new.isSome then s.k + 1 else s.k, placed := s.placed.insert p.id
           order := { id := p.id, r := p.r, l := p.l, t := p.t, changed := a.new.isSome, out := p.out.getD a.out, next := a.next
                      before := p.before, late := none } :: s.order
           free := if p.pos.isSome then s.free else s.free.filter (·.id != p.id) }

def Part.say (p : Part) (d : D) : String :=
  s!"client {p.id.1}, request {p.id.2.1}, section {p.id.2.2} ({p.r.what} {p.r.id} {p.r.to} {p.r.n} {p.r.name}) gave {p.out}, " ++
    s!"one after another it gives {(p.run d).out}"

/-- All that only reads after change `k`: the sections `told` that say so, and the free ones that find here what they saw, each when what stands
before it is there. If that is impossible, one of `told` comes too early, and `judge` says so. -/
partial def readers (told : List Part) (s : Path) : Except String Path := do
  let put (p : Part) : Except String Path := do
    if !p.fits s.d false then throw s!"ORDER at {2 * s.k + 1}: {p.say s.d}"
    readers (told.filter (·.id != p.id)) (s.put p)
  match told.find? s.may with
  | some p => put p
  | none => match s.free.find? fun p => p.out.isSome && s.may p && p.fits s.d false with
    | some p => readers told (s.put p)
    | none => match told with | p :: _ => put p | [] => return s

/-- The whole order, or the first place for which there is nothing. More than one way is tried only for changes that nobody claims: after a
kill they may be those of several requests that got no answer. -/
partial def search (w : Round) (s : Path) : Except String Path := do
  let pos := 2 * s.k + 1
  let s ← readers (w.told.getD pos []) s
  if s.k = w.changes then
    let rows := s.d.rows.keys.map s.d.show
    if rows != w.final then
      throw s!"DATA: after the start {(w.final.filter (!rows.contains ·)).take 3} instead of {(rows.filter (!w.final.contains ·)).take 3}"
    if let some p := s.free.find? w.owes then throw s!"LOST: what was seen fits nowhere: {p.say s.d}" -- or another way finds a place
    return s
  match w.told.getD (pos + 1) [] with
  | [p] => if p.fits s.d true then search w (s.put p) else throw s!"ORDER at {pos + 1}: {p.say s.d}"
  | [] =>
    let mut bad := s!"ORDER: nobody made change {s.k + 1} of {w.changes}"
    if let some p := s.free.find? fun p => p.out.isSome && p.fits s.d true then -- it could be this one
      bad := s!"{bad}; {p.say s.d}, but it stands after {p.before.filter (!s.placed.contains ·)}"
    for p in s.free do
      if s.may p && p.fits s.d true then
        match search w (s.put p) with
        | .ok s => return s
        | .error e => bad := e
    throw bad
  | p :: q :: _ => throw s!"ORDER: two changes at {pos + 1}: {p.say s.d}; {q.say s.d}"

structure Counts where
  rounds : Nat := 0
  requests : Nat := 0
  sections : Nat := 0
  changes : Nat := 0
  placed : Nat := 0
  /-- known: a route that only reads has told a later time than a change that comes after it -/
  clock : Nat := 0
  /-- known: by `fetch` another service was told what a request sent after that did not see yet, or what was gone after a kill -/
  early : Nat := 0
  /-- known: a worker was killed while it had the lock, and the journal process waits for the lock and does not see it -/
  hung : Nat := 0
  bad : Nat := 0

/-- The judge: `serial` of Model.lean, and the rules TIME, ROUTE and CLOCK of `check` in Explore.lean (there with lists, too slow here).
How often a known mistake can be seen: the clock of a change is earlier than that of a reading section before it; `fetch` came too early. -/
def judge (es : List E) (asked : HashMap Id (List Id)) : Except String (Nat × Nat) := do
  if (serial service {} es).isNone then throw "ORDER: `serial` does not accept it"
  let mut done : HashMap Id (Option L) := {}
  let mut change := 0; let mut read := 0; let mut clock := 0; let mut early := 0
  for e in es do
    if let some i := e.before.find? (!done.contains ·) then
      throw s!"TIME: {e.id} ({e.r.what}) was sent after {i} had left, and does not stand after it"
    if (asked.getD e.id []).any (!done.contains ·) then early := early + 1
    let (c, q, n) := e.id
    if n > 0 && done[(c, q, n - 1)]? != some (some e.l) then throw s!"ROUTE: {e.id} does not go on from the section before it"
    if e.t > 0 then
      if e.t < change then throw s!"CLOCK: {e.id} ({e.r.what}) tells {e.t} after a change that told {change}"
      if e.t < read then clock := clock + 1
      if e.changed then change := e.t else read := max read e.t
    done := done.insert e.id e.next
  return (clock, early)

end Cores.History
open Cores Cores.History Std

def num (s : String) : Nat := s.toNat?.getD 0
def halves (line : String) : List String × String := match line.splitOn "\t" with | [a, b] => (a.splitOn " ", b) | _ => (line.splitOn " ", "")

/-- The lines of one round (history.py): is it right? -/
def round (lines : Array String) (c : Counts) : Except String Counts := do
  let mut w : Round := {}
  let mut asked : HashMap String (Nat × Nat) := {}
  let mut events : HashMap (Nat × Nat) (Array (Nat × String)) := {}
  let mut rows : Array String := #[]
  let mut how := ""; let mut hung := 0
  for line in lines do
    match halves line with
    | (["run", _, _, h], _) => how := h
    | (["H", name, n, t], _) =>
      if asked.contains name then throw s!"TWICE: the other service was asked twice for {name}"
      asked := asked.insert name (num n, num t)
    | (["E", cl, q, t], body) => events := events.insert (num cl, num q) ((events.getD (num cl, num q) #[]).push (num t, body))
    | ("D" :: ws, _) => rows := rows.push (" ".intercalate ws)
    | (["end", n], _) => w := { w with changes := num n }
    | (["no", _], _) => throw "DATA: the server does not start again"
    | (["died"], _) => throw "DIED: the server had ended by itself"
    | (["hangs"], _) => if how = "worker" then hung := 1 else throw "HANG: the server does not end"
    | _ => pure ()
  let mut parts : Array Part := #[]
  let mut sent : HashMap (Nat × Nat) Nat := {}
  let mut gone : HashMap (Nat × Bool) (Array (Nat × Id)) := {} -- by client, and whether by `fetch`: what left the service, and when
  let mut requests := 0
  for line in lines do
    if let (["R", cl, q, t0, t1, pos, status, what, id, to, n, name], body) := halves line then
      requests := requests + 1
      let (cl, q) := (num cl, num q)
      sent := sent.insert (cl, q) (num t0)
      let fetches := what = "pay" || what = "ask"; let stream := what = "live" || what = "feed"
      let ask := asked[name]?
      if fetches && ask.isNone && num t1 > 0 then throw s!"LOST: {what} {name} has an answer, and the other service was not asked"
      for k in if fetches || stream then [0, 1] else [0] do
        let told := pos != "-1" && k = (if fetches then 1 else 0)
        let seen : Option (Nat × O) :=
          if told then some (num t1, (num status, body))
          else if fetches && k = 0 then ask.map fun (n, t) => (t, (0, s!"{name} {n}"))
          else if stream then (events.getD (cl, q) #[])[k]?.map fun (t, s) => (t, (200, s))
          else none
        if let some (t, o) := seen then gone := gone.insert (cl, o.1 = 0) ((gone.getD (cl, o.1 = 0) #[]).push (t, (cl, q, k)))
        if seen.isSome || num t1 = 0 then -- without an answer it may have run or not
          parts := parts.push { id := (cl, q, k), r := ⟨what, num id, num to, num n, name⟩
                                l := (k, if fetches && k = 1 then (ask.getD (0, 0)).1 else 0)
                                out := seen.map (·.2), pos := if told then some (num pos) else none
                                t := if told && (what = "stamp" || what = "now") then num (body.splitOn " ").head! else 0
                                before := if k > 0 then [(cl, q, k - 1)] else [] }
  let sorted := gone.toList.map fun ((_, fetch), a) => (fetch, a.qsort (·.1 < ·.1))
  let last (fetch : Bool) (t : Nat) : List Id := sorted.flatMap fun (f, a) => Id.run do -- of every client the last one before t
    if f != fetch then return []
    let mut lo := 0; let mut hi := a.size
    while lo < hi do
      let m := (lo + hi) / 2
      if (a[m]?.map (·.1)).getD 0 < t then lo := m + 1 else hi := m
    return if lo = 0 then [] else ((a[lo - 1]?).map (·.2)).toList
  let mut asks : HashMap Id (List Id) := {}
  for p in parts do
    let t := sent.getD (p.id.1, p.id.2.1) 0
    let p := if p.id.2.2 > 0 then p else { p with before := last false t }
    if p.id.2.2 = 0 then asks := asks.insert p.id (last true t)
    match p.pos with
    | some k =>
      if k > 2 * w.changes + 1 then
        throw s!"LOST: client {p.id.1}, request {p.id.2.1} ({p.r.what}) has an answer at {k}, and the file holds {w.changes} changes"
      w := { w with told := w.told.insert k (p :: w.told.getD k []) }
    | none => w := { w with free := p :: w.free }
  -- of those that say the same place, the first sent goes first
  let at' (p : Part) := sent.getD (p.id.1, p.id.2.1) 0
  let (seen, unseen) := w.free.reverse.partition (·.out.isSome) -- who saw something is tried first
  w := { w with free := seen ++ unseen, killed := how != "stop", final := rows.toList, told := w.told.map fun _ ps => (ps.toArray.qsort (at' · < at' ·)).toList }
  let s ← search w { free := w.free }
  let left := s.free.filter (·.out.isSome)
  let (clock, early) ← judge s.order.reverse asks
  return { c with rounds := c.rounds + 1, requests := c.requests + requests, sections := c.sections + s.order.length, changes := c.changes + s.k
                  placed := c.placed + (s.order.filter fun e => (w.free.any (·.id == e.id))).length, clock := c.clock + clock
                  early := c.early + early + left.length, hung := c.hung + hung }

/-- history FILE [strict]: with `strict` the known mistakes count too -/
def main (args : List String) : IO UInt32 := do
  let mut lines : Array String := #[]
  let mut c : Counts := {}
  for line in (← IO.FS.lines (args.headD "/dev/stdin")) do
    lines := lines.push line
    if line.startsWith "end " || line == "no start" then
      match round lines c with
      | .ok c' => c := c'
      | .error e => c := { c with rounds := c.rounds + 1, bad := c.bad + 1 }; IO.println s!"BAD {lines[0]?.getD ""}: {e}"
      lines := #[]
  IO.println (s!"{if c.bad = 0 && c.rounds > 0 then "ok " else "BAD"} histories of the server: {c.rounds} rounds, {c.requests} requests, "
    ++ s!"{c.sections} sections, {c.changes} changes; {c.placed} sections without a place of their own were given one; "
    ++ s!"known: {c.clock} times the clock of a reading route is ahead, {c.early} times another service knew more than a later request, "
    ++ s!"{c.hung} times the server hung after one worker was killed; {c.bad} rounds wrong")
  return if c.bad = 0 && c.rounds > 0 && (args.length < 2 || c.clock + c.early + c.hung = 0) then 0 else 1
