import Model
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# All interleavings of small cases

`explore` walks every state that `step` can reach from a small case, breadth first, so what it reports is a shortest sequence
of steps. `check` looks at each state for everything that `Theorems.lean` proves; there the number of connections and
requests is free, here it is small, but here every rule can be switched off.
-/
namespace Cores

instance : BEq Verdict := ⟨fun a b => decide (a = b)⟩

section Check
variable {R D L O : Type} [BEq R] [BEq D] [BEq L] [BEq O]

/-- What is wrong in a state, or nothing. -/
def check (p : Prog R D L O) (d₀ : D) (s : St R D L O) : Option String := Id.run do
  let es := s.order
  if let some (i, _) := s.delivered.find? fun (i, o) => !es.any fun e => e.id == i && e.out == o then
    return some s!"LOST: the answer of {i} had left, and what it had seen or changed is gone"
  if let some i := s.refused.find? fun i => es.any fun e => e.id == i && e.changed then
    return some s!"REFUSED: {i} was told that it did not happen, and its change is there"
  let ids := s.delivered.map (·.1)
  if let some i := ids.find? fun i => ids.count i > 1 then
    return some s!"TWICE: {i} left the service twice"
  match serial p d₀ es with
  | none => return some "ORDER: the sections do not give these answers one after another"
  | some d => if (s.segs.getLast?.map (·.d)) != some d then return some "ORDER: the tables are not what the sections leave"
  let mut before : List Id := []
  let mut t := 0
  for e in es do
    if let some i := e.before.find? fun i => !before.contains i then
      return some s!"TIME: {e.id} began when {i} had left (or had been computed on the same connection), but does not come after it in the order"
    let (c, q, n) := e.id
    if n > 0 && !(es.any fun e' => e'.id == (c, q, n - 1) && e'.next == some e.l && e'.r == e.r && before.contains e'.id) then
      return some s!"ROUTE: {e.id} does not go on from the section before it"
    if e.t < t then return some s!"CLOCK: {e.id} reads the clock {e.t} after a section that has read {t}"
    before := e.id :: before
    t := e.t
  return none
end Check

/-- How much of what is rare a run may hold. -/
structure Budget where
  ticks : Nat := 1
  fails : Nat := 0
  kills : Nat := 0
  powers : Nat := 0
  deriving BEq, Hashable

def Budget.take (b : Budget) : Act → Option Budget
  | .tick => if b.ticks > 0 then some { b with ticks := b.ticks - 1 } else none
  | .fsyncFail => if b.fails > 0 then some { b with fails := b.fails - 1 } else none
  | .kill _ => if b.kills > 0 then some { b with kills := b.kills - 1 } else none
  | .power _ _ => if b.powers > 0 then some { b with powers := b.powers - 1 } else none
  | _ => some b

variable {R D L O : Type} [BEq R] [BEq D] [BEq L] [BEq O] [Hashable R] [Hashable D] [Hashable L] [Hashable O]

def acts (s : St R D L O) : List Act :=
  let cs := List.range s.conns.length
  let ms := List.range (s.segs.length + 1)
  cs.flatMap (fun c => [.start c, .clock c, .snap c, .lock c, .run c, .leave c]) ++
  [.seal, .write, .fsyncOk, .fsyncFail, .rollback, .show1, .show2, .tick] ++
  ms.map .kill ++ ms.flatMap fun m => (List.range (s.tail.length + 1)).map (.power m)

instance : Inhabited (St R D L O × Budget × Nat × Act) := ⟨(⟨0, [], none, 0, 0, 0, [], none, 0, [], [], [], []⟩, {}, 0, .tick)⟩

structure Found where
  what : String
  steps : List Act

/-- The number of states, and the shortest way to a state in which `check` finds something. -/
partial def explore (p : Prog R D L O) (rules : Rules) (d₀ : D) (todo : List (List R)) (b : Budget) (max : Nat) : Nat × Option Found := Id.run do
  let s₀ : St R D L O := init d₀ todo
  let mut states : Array (St R D L O × Budget × Nat × Act) := #[(s₀, b, 0, .tick)]
  let mut known : Std.HashSet (St R D L O × Budget) := {(s₀, b)}
  let mut i := 0
  while i < states.size do
    let (s, b, _, _) := states[i]!
    if let some what := check p d₀ s then
      let mut steps := []
      let mut k := i
      while k != 0 do
        let (_, _, k', a) := states[k]!
        steps := a :: steps
        k := k'
      return (states.size, some ⟨what, steps⟩)
    if states.size < max then
      for a in acts s do
        if let some b' := b.take a then
          if let some s' := step p rules s a then
            if !known.contains (s', b') then
              known := known.insert (s', b')
              states := states.push (s', b', i, a)
    i := i + 1
  return (states.size, none)

end Cores
