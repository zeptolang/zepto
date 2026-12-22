import CommitCases
open Cores.Commit

/-- What each rule is there for. -/
def mistakes (max : Nat) : List (IO Bool) := [
  ccase "1: a second request starts on `stored`" { ownNewest := false } 1 [(0, [.inc 0, .get])] {} "TIME" max,
  ccase "4: moving forward without looking back" { forwardChecks := false } 2 [(0, [.sum]), (1, [.inc 0])] { moves := 1 } "ORDER" max,
  ccase "6: nothing is checked" { commitChecks := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "8: answers do not wait" { waits := false } 2 [(0, [.inc 0]), (1, [.same])] { powers := 1 } "LOST" max,
  ccase "9: what is reserved is changed" { reservedHolds := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "9: an old version is looked at" { reservesFirst := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "9: a section after a wait begins like any other" { wayFirst := false } 2 [(0, [.later 0]), (1, [.inc 0])] {} "WAY" max,
  ccase "12: a commit does not look at the clock" { clockChecks := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: no waiting for `closing`" { closingWaits := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: the time given out is taken back" { gaveStays := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: the time of the next version is not looked at" { timeChecks := false } 2 [(0, [.stamp 0]), (1, [.sameNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: the right of way and times that were only announced" { wayGave := false } 2 [(0, [.laterNow]), (1, [.getNow])] { ticks := 1 } "WAY" max,
  ccase "4, 12: the clock was read before moving forward" { ownTime := false } 2 [(0, [.sameNow]), (1, [.stamp 1])] { ticks := 1, moves := 1 } "CLOCK" max,
  ccase "14: nothing counts as changed" { backChanges := false } 2 [(0, [.inc 0]), (1, [.sum])] { fails := 1 } "ORDER" max]

def goods (max : Nat) : List (IO Bool) := [
  ccase "good: moving forward with a clock" {} 2 [(0, [.sameNow]), (1, [.stamp 1, .getNow])] { ticks := 2, moves := 1, fails := 1 } "" max,
  ccase "good: two changes, a reader" {} 2 [(0, [.inc 0]), (1, [.inc 0]), (1, [.get])] { powers := 1 } "" max,
  ccase "good: moving forward" {} 2 [(0, [.sum]), (1, [.inc 0, .inc 1])] { moves := 2, fails := 1 } "" max,
  ccase "good: pipelining" {} 2 [(0, [.inc 0, .get, .inc 1]), (1, [.sum])] { fails := 1, powers := 1 } "" max,
  ccase "good: clock" {} 2 [(0, [.stamp 0]), (1, [.getNow, .sameNow])] { ticks := 2 } "" max,
  ccase "good: clock, three" {} 3 [(0, [.stamp 0]), (1, [.getNow]), (2, [.sameNow])] { ticks := 1 } "" max,
  ccase "good: two failed fsyncs" {} 2 [(0, [.inc 0, .same]), (1, [.sum])] { fails := 2, powers := 1 } "" max,
  ccase "good: right of way" {} 2 [(0, [.later 0]), (1, [.inc 0, .same])] { fails := 1, moves := 1 } "" max,
  ccase "good: right of way and clock" {} 2 [(0, [.laterNow]), (1, [.getNow, .stamp 1])] { ticks := 2 } "" max,
  ccase "good: a worker dies" {} 2 [(0, [.inc 0, .laterNow]), (1, [.inc 0, .getNow])] { dies := 1, kills := 1, ticks := 1 } "" max]

def main (args : List String) : IO UInt32 := do
  let max := (args[0]?.bind (·.toNat?)).getD 1000000
  let mut bad := 0
  for c in (if args[1]? == some "good" then [] else mistakes max) ++ (if args[1]? == some "bad" then [] else goods max) do
    unless ← c do bad := bad + 1
  return if bad == 0 then 0 else 1
