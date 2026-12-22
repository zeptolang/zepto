import KeeperCases
open Cores.Keeper

/-- Rules of `design-2.md` as they can be read, and what goes wrong then. -/
def mistakes (max : Nat) : List (IO Bool) := [
  kcase "11: mark read while closing" { closingWaits := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  kcase "11: the announcement is taken back" { announceStays := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  kcase "11: a run on cur without a change" { curReadsClock := false } 2 [(0, [.stamp 0]), (1, [.sameNow])] { ticks := 1 } "CLOCK" max,
  kcase "13: closing is not set while a run has the right of way" { wayCloses := false } 2 [(0, [.later 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  kcase "13: announced clocks against the right of way" { wayNoFloor := false } 2 [(0, [.later 0]), (1, [.getNow])] { ticks := 1 } "WAY" max,
  kcase "13: own packets on their way" { wayAlone := false } 2 [(0, [.later 0]), (0, [.inc 0]), (1, [.inc 0])] {} "WAY" max,
  kcase "globals answered before stored" { globalWaits := false } 1 [(0, [.inc 0]), (0, [.get])] {} "TIME" max,
  kcase "5: no packet for a run that saw an own change" { seenHands := false, curReadsClock := false } 1 [(0, [.inc 0]), (0, [.same])] {} "ORDER" max,
  kcase "7: some own packet instead of the same" { exactly := false } 2 [(0, [.inc 0]), (0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  kcase "7: packet numbers begin again" { numbersGoOn := false } 1 [(0, [.inc 0, .inc 0]), (0, [.sum])] { workers := 1 } "ORDER" max,
  kcase "15: the journal process goes on for the dead keeper" { journalFirst := false } 1 [(0, [.inc 0]), (0, [.inc 1])] { keepers := 1, powers := 1 } "LOST" max,
  kcase "15: nothing counts as changed" { backChangesAll := false } 1 [(0, [.inc 0]), (0, [.sum])] { fails := 1 } "ORDER" max]

def goods (max : Nat) : List (IO Bool) := [
  kcase "good: inc inc get" {} 2 [(0, [.inc 0]), (0, [.inc 0]), (1, [.get])] {} "" max,
  kcase "good: clock" {} 2 [(0, [.stamp 0]), (1, [.getNow, .sameNow])] { ticks := 2 } "" max,
  kcase "good: failed fsync" {} 2 [(0, [.inc 0]), (1, [.sum])] { fails := 1, powers := 1 } "" max,
  kcase "good: new keeper" {} 2 [(0, [.inc 0]), (1, [.sum])] { keepers := 1, kills := 1 } "" max,
  kcase "good: right of way" {} 2 [(0, [.later 0]), (1, [.getNow])] { ticks := 2 } "" max]

def main (args : List String) : IO UInt32 := do
  let max := (args[0]?.bind (·.toNat?)).getD 1000000
  let mut bad := 0
  for c in (if args[1]? == some "good" then [] else mistakes max) ++ (if args[1]? == some "bad" then [] else goods max) do
    unless ← c do bad := bad + 1
  return if bad == 0 then 0 else 1
