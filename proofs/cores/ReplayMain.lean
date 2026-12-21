import Replay
open Cores Cores.Replay

/-- replay < TRACE: every case of tie/sched.c in the model. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut m : Option Sim := none
  let mut c : Counts := {}
  let mut cases := 0
  let mut bad := 0
  let mut name := ""
  let mut lines : Array String := #[]
  let mut going := true
  while going do
    let line := (← stdin.getLine)
    if line.isEmpty then going := false
    else
      let line := (line.splitOn "\n").headD ""
      match line.splitOn " " with
      | ["case", k, conns] =>
        name := k; lines := #[]; cases := cases + 1
        m := some { s := init ({}, {}) (List.replicate (nat conns) []) }
      | _ => if let some m' := m then
        lines := lines.push line
        match event m' c line with
        | .ok (m', c') => m := some m'; c := c'
        | .error e =>
          bad := bad + 1; m := none
          if bad ≤ 3 then
            IO.println s!"BAD case {name}, step {lines.size}: {e}"
            for l in lines.toList.drop (lines.size - 25) do IO.println s!"      {l}"
  IO.println s!"{if bad = 0 && cases > 0 then "ok " else "BAD"} store under a schedule: {cases} cases, {c.steps} steps, {c.sections} sections, {c.changes} changes, {c.reruns} reruns ({c.extra} for a change of which nothing came), {c.crashes} crashes; a reader was {c.behind} changes behind, a table had {c.rows} rows; {bad} differ"
  return if bad = 0 && cases > 0 then 0 else 1
