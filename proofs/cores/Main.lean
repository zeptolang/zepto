import Cases
import CommitCases
import Reclaim
open Cores

/-- The mistakes that the review of the first draft found (`wt/multicore/review.md`): the model has to find them. -/
def known : List Case := [
  ⟨"review 4, pipelining", [[.add, .get]], { ticks := 0 }, { nextWaits := false }, "TIME"⟩,
  ⟨"review 3, clock before the lock", [[.add], [.add]], {}, { clockLocked := false }, "CLOCK"⟩,
  ⟨"review 1, outside effects done twice", [[.paid]], { ticks := 0 }, { tryStops := false }, "TWICE"⟩]

def new : List Case := [
  ⟨"clock of a reading route", [[.add], [.getNow]], {}, { clockCapped := false }, "CLOCK"⟩,
  ⟨"fetch before the disk", [[.add], [.paid]], { ticks := 0, powers := 1 }, { effectWaits := false }, "LOST"⟩,
  ⟨"start without fsync", [[.add], [.get]], { ticks := 0, kills := 1, powers := 1 }, { openSyncs := false }, "LOST"⟩,
  ⟨"cut not made last", [[.add], []], { ticks := 0, fails := 1, powers := 1 }, { cutSynced := false }, "REFUSED"⟩,
  ⟨"two losses, a slow worker", [[.add], [.add], [.add]], { ticks := 0, fails := 2 }, { lossKept := false }, "LOST"⟩,
  ⟨"killed between a failed fsync and the cut", [[.add], [.get]], { ticks := 0, fails := 1, kills := 1, powers := 1, unfair := true }, {}, "LOST"⟩,
  ⟨"number before the snapshot", [[.add, .get]], { ticks := 0 }, { curFirst := false }, "TIME"⟩]

def good : List Case := [
  ⟨"good: add get / getNow add", [[.add, .get], [.getNow, .add]], { ticks := 2 }, {}, ""⟩,
  ⟨"good: crash and failed fsync", [[.add, .get], [.add, .getNow]], { ticks := 1, fails := 1, kills := 1, powers := 1 }, {}, ""⟩,
  ⟨"good: paid, live", [[.paid], [.live], [.get]], { ticks := 0, fails := 1, powers := 1 }, {}, ""⟩,
  ⟨"good: connections break, runs are given up", [[.add, .get], [.paid]], { ticks := 0, fails := 1, kills := 1, powers := 1, odd := 2 }, {}, ""⟩,
  ⟨"good: once, ask", [[.once], [.ask, .get], [.add]], { ticks := 0, fails := 1, kills := 1 }, {}, ""⟩]

/-- `build/small [MAX] [long]` -/
def main (args : List String) : IO UInt32 := do
  let max := (args[0]?.bind (·.toNat?)).getD 1000000
  let mut bad := 0
  for c in known ++ new ++ good do unless ← c.run max do bad := bad + 1
  let reclaim (twice : Bool) (n : Nat) := walk Reclaim.pinit (Reclaim.pnext twice n) Reclaim.broken max
  unless ← report "freeing: the number is read out of the version (mc_begin)" "FREED" max (reclaim false 6) do bad := bad + 1
  unless ← report "freeing: and compared once more" "" max (reclaim true 12) do bad := bad + 1
  for c in Commit.mistakes max ++ Commit.goods max ++ (if args.contains "long" then Commit.longs max else []) do unless ← c do bad := bad + 1
  return if bad == 0 then 0 else 1
