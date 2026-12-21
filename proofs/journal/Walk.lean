import Std.Data.HashSet
/-!
# A walk through all states, breadth first: what it reports is a shortest sequence of steps

Used for the journal (`Small.lean`) and for several cores (`proofs/cores/`).
-/
structure Found (A : Type) where
  what : String
  steps : List A

/-- From `s₀`, with `next` giving all steps of a state and `bad` what is wrong in it: the number of states, and the shortest
way to something wrong. It stops adding states at `max`. -/
partial def walk {S A : Type} [BEq S] [Hashable S] [Inhabited A] (s₀ : S) (next : S → List (A × S)) (bad : S → Option String) (max : Nat) :
    Nat × Option (Found A) := Id.run do
  let _ : Inhabited (S × Nat × A) := ⟨(s₀, 0, default)⟩
  let mut states : Array (S × Nat × A) := #[(s₀, 0, default)]
  let mut known : Std.HashSet S := {s₀}
  let mut i := 0
  while i < states.size do
    let (s, _, _) := states[i]!
    if let some what := bad s then
      let mut steps := []
      let mut k := i
      while k != 0 do
        let (_, k', a) := states[k]!
        steps := a :: steps
        k := k'
      return (states.size, some ⟨what, steps⟩)
    if states.size < max then
      for (a, s') in next s do
        if !known.contains s' then
          known := known.insert s'
          states := states.push (s', i, a)
    i := i + 1
  return (states.size, none)

/-- One line of a report; `want`: the beginning of what must be found, `""` for nothing. -/
def report {A : Type} [Repr A] (name want : String) (max : Nat) (r : Nat × Option (Found A)) : IO Bool := do
  let (n, f) := r
  let got := match f with | none => "" | some f => f.what
  let ok := if want == "" then f.isNone && n < max else got.startsWith want
  IO.println s!"{if ok then "ok " else "BAD"} {name}: {n} states{if f.isNone then if n < max then ", nothing found" else ", STOPPED at the limit" else ""}"
  if let some f := f then
    IO.println s!"      {f.what}"
    IO.println s!"      {" ; ".intercalate (f.steps.map fun a => " ".intercalate (((reprStr a).split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")))}"
  (← IO.getStdout).flush
  return ok
