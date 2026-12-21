import Model
import Walk
/-!
# All interleavings of small cases

`walk` (journal/Walk.lean) goes through every state that `step` can reach from a small case, breadth first, so what it reports is a
shortest sequence of steps. `check` looks at each state for everything that `lock_right` proves; there the number of
connections and requests is free, here it is small, but here every rule can be switched off.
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
  /-- connections that break, runs that are thrown away or given up -/
  odd : Nat := 0
  /-- also what `Fair` excludes -/
  unfair : Bool := false
  deriving BEq, Hashable

def Budget.take (b : Budget) : Act → Option Budget
  | .tick => if b.ticks > 0 then some { b with ticks := b.ticks - 1 } else none
  | .fsyncFail => if b.fails > 0 then some { b with fails := b.fails - 1 } else none
  | .kill _ => if b.kills > 0 then some { b with kills := b.kills - 1 } else none
  | .power _ _ => if b.powers > 0 then some { b with powers := b.powers - 1 } else none
  | .again _ | .refuse _ | .close _ => if b.odd > 0 then some { b with odd := b.odd - 1 } else none
  | _ => some b

variable {R D L O : Type} [BEq R] [BEq D] [BEq L] [BEq O] [Hashable R] [Hashable D] [Hashable L] [Hashable O]

def acts (s : St R D L O) : List Act :=
  let cs := List.range s.conns.length
  let ms := List.range (s.segs.length + 1)
  cs.flatMap (fun c => [.start c, .clock c, .snap c, .lock c, .run c, .leave c, .again c, .refuse c, .close c]) ++
  [.seal, .write, .fsyncOk, .fsyncFail, .rollback, .show1, .show2, .tick] ++
  ms.map .kill ++ ms.flatMap fun m => (List.range (s.tail.length + 1)).map (.power m)

instance : Inhabited Act := ⟨.tick⟩

/-- `Fair`, computed. -/
def fair (s : St R D L O) : Act → Bool
  | .kill m => !s.forgets || m ≤ s.synced
  | _ => true

def nexts (p : Prog R D L O) (rules : Rules) : St R D L O × Budget → List (Act × St R D L O × Budget) := fun (s, b) =>
  ((acts s).filter fun a => b.unfair || fair s a).filterMap fun a => match b.take a, step p rules s a with
    | some b', some s' => some (a, s', b')
    | _, _ => none

end Cores
