import Small
open Journal

def main (args : List String) : IO UInt32 := do
  let max := (args[0]?.bind (·.toNat?)).getD 1000000
  let fx (o c d f) : Fixes := ⟨o, c, d, f⟩
  let each : List Way := [.keep, .flush, .direct]
  let rs ← [
    ("today: start without fsync", fx false true true true, { fails := 0 }, "LOST"),
    ("today: the cut is not made last", fx true false true true, { kills := 0 }, "BACK"),
    ("today: fsync of the folder fails", fx true true false true, { compacts := 1, kills := 0 }, "LOST"),
    ("today: fetch before the fsync", fx true true true false, { fetches := 1, fails := 0, kills := 0 }, "LOST"),
    ("killed between a failed fsync and the cut", fixed, { gap := true }, "LOST"),
    ("today: killed before the fsync of the folder", { fixed with openSyncs := false }, { compacts := 1, fails := 0 }, "LOST"),
    ("today: the line that proves the disk", fx true false true true, { commits := 2, fails := 2, kills := 0, ways := [.direct] }, "BACK"),
    ("today: an fsync that fails for one line is not reported to the others", { fixed with cutSyncs := false }, { commits := 4, fails := 3, kills := 0, toldOnly := true, ways := [.direct] }, "LOST"),
    ("good: 4 changes, 3 failures, no kill", fixed, { commits := 4, fails := 3, kills := 0 }, ""),
    ("good: 3 changes, 1 failure, writes out of order", fixed, { commits := 3, ordered := false }, ""),
    ("good: 2 changes, 3 failures", fixed, { fails := 4 }, ""),
    ("good: 2 power losses", fixed, { powers := 2, kills := 2 }, ""),
    ("good: 3 changes written at once, 3 failures", fixed, { commits := 3, fails := 3, ways := [.direct] }, ""),
    ("good: 3 changes, each kept or written, 1 failure", fixed, { commits := 3, ways := each }, ""),
    ("good: 3 changes, each kept or written, 1 failure, no kill, writes out of order, rewriting", fixed, { commits := 3, kills := 0, compacts := 1, ordered := false, ways := each }, ""),
    ("good: rewriting, fetch", fixed, { compacts := 1, fetches := 1 }, "")
    ].mapM fun (n, f, b, w) => case n f b w max
  return if rs.all id then 0 else 1
