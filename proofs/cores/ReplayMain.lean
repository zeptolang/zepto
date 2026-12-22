import Replay
open Cores Cores.Replay

/-- replay [fixed] < TRACE: every case of tie/sched.c in the model. `fixed`: tie/mc_store-fix.patch is in the store. -/
def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut m : Option Sim := none
  let mut b : Option Begin := none
  let mut c : Counts := {}
  let mut (cases, bad, begins, stood, other) := (0, 0, 0, 0, 0)
  let mut name := ""
  let mut lines : Array String := #[]
  let mut going := true
  while going do
    let line := ((← stdin.getLine).splitOn "\n").headD ""
    let done := line.isEmpty || line.startsWith "case "
    if done then if let some p := b then
      begins := begins + 1
      if p.lost then stood := stood + 1 else if m.isNone then other := other + 1
    if line.isEmpty then going := false
    else if done then
      let ws := line.splitOn " "
      name := ws.getD 1 ""; lines := #[]; cases := cases + 1; b := none
      m := some { s := init ({}, {}) (List.replicate (nat (ws.getD 2 "")) []) }
    else if let some m' := m then
      lines := lines.push line
      let r : Except String (Sim × Counts × Option Begin) := do
        if line.startsWith "p " then return (m', c, some (← (b.getD {}).event (args.contains "fixed") line))
        let (m', c') ← event m' c line
        return (m', c', b)
      match r with
      | .ok (m', c', b') => m := some m'; c := c'; b := b'
      | .error e =>
        bad := bad + 1; m := none
        if bad ≤ 3 then
          IO.println s!"BAD case {name}, step {lines.size}: {e}"
          for l in lines.toList.drop (lines.size - 25) do IO.println s!"      {l}"
  let ok := bad = 0 && cases > 0
  if begins > 0 then
    IO.println (s!"    mc_begin: {begins} schedules by hand, in {stood} the block that the reader stands on was given back "
      ++ s!"(Reclaim.lean, `prototype_wrong`); {other} differ without that")
  IO.println (s!"{if ok then "ok " else "BAD"} store under a schedule: {cases} cases, {c.steps} steps, {c.sections} sections, {c.changes} changes, "
    ++ s!"{c.reruns} reruns ({c.extra} without a result), {c.crashes} crashes; a reader was {c.behind} changes behind, a table had {c.rows} rows; "
    ++ s!"known: {c.fetched} times `fetch` told what was not on the disk, {c.unlocked} answers did not wait for it; {bad} differ")
  return if ok then 0 else 1
