import Commit
import Explore
import Walk
/-!
# The design that will be built: all interleavings of small cases
-/
namespace Cores.Commit

instance : Tables (List Nat) Nat Nat where
  get d x := d.getD x 0
  put d ws := ws.foldl (fun d (x, v) => d.set x v) d

inductive Rk
  | inc (x : Nat)    -- x = x + 1; answers it
  | get              -- a reading route: x0, x1
  | getNow           -- the same, and the clock
  | stamp (x : Nat)  -- x = the clock, looks at nothing
  | sum              -- x1 = x0 + x1
  | same             -- looks at x0, answers it; may change something and does not
  | sameNow          -- the same with the clock
  | later (x : Nat)  -- looks at x, waits (fetch), then x = x + 1
  | laterNow         -- waits, then x0 = the clock
  | getSec           -- as `getNow`, but of the clock only the block of 2 (as `now()` beside `now_ms()`)
  | stampSec (x : Nat)
  | peek (x : Nat)   -- looks at x, waits; a route that is said to change nothing after its wait, and then does: x = x + 1
  deriving Repr, BEq, Hashable, DecidableEq

def demo : CProg Rk Nat Nat Nat (List Nat) where
  start _ := 0
  reads r := r matches .get | .getNow | .getSec | .peek _
  run
    | .inc x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none, 0⟩
    | .get, _, f, _ => ⟨[0, 1], [], [f 0, f 1], none, 0⟩
    | .getNow, _, f, t => ⟨[0, 1], [], [t, f 0, f 1], none, 1⟩
    | .stamp x, _, _, t => ⟨[], [(x, t)], [], none, 1⟩
    | .sum, _, f, _ => ⟨[0, 1], [(1, f 0 + f 1)], [f 0 + f 1], none, 0⟩
    | .same, _, f, _ => ⟨[0], [], [f 0], none, 0⟩
    | .sameNow, _, f, t => ⟨[0], [], [t, f 0], none, 1⟩
    | .later x, 0, f, _ => ⟨[x], [], [f x], some 1, 0⟩
    | .later x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none, 0⟩
    | .laterNow, 0, _, _ => ⟨[], [], [], some 1, 0⟩
    | .laterNow, _, _, t => ⟨[], [(0, t)], [], none, 1⟩
    | .getSec, _, f, t => ⟨[0, 1], [], [t / 2, f 0, f 1], none, 2⟩
    | .stampSec x, _, _, t => ⟨[], [(x, t / 2)], [], none, 2⟩
    | .peek x, 0, f, _ => ⟨[x], [], [f x], some 1, 0⟩
    | .peek x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none, 0⟩

abbrev St := S Rk (List Nat) Nat Nat Nat (List Nat)

structure B where
  ticks : Nat := 0
  fails : Nat := 0
  dies : Nat := 0
  kills : Nat := 0
  powers : Nat := 0
  /-- moving forward, and asking for the right of way without need -/
  moves : Nat := 0
  /-- runs of more than 5 ms -/
  slow : Nat := 0
  deriving BEq, Hashable

def B.take (b : B) : CAct → Option B
  | .tick => if b.ticks > 0 then some { b with ticks := b.ticks - 1 } else none
  | .fsyncFail => if b.fails > 0 then some { b with fails := b.fails - 1 } else none
  | .die _ => if b.dies > 0 then some { b with dies := b.dies - 1 } else none
  | .kill _ => if b.kills > 0 then some { b with kills := b.kills - 1 } else none
  | .power _ => if b.powers > 0 then some { b with powers := b.powers - 1 } else none
  | .forward _ _ => if b.moves > 0 then some { b with moves := b.moves - 1 } else none
  | .place _ true | .publish _ true => if b.slow > 0 then some { b with slow := b.slow - 1 } else none
  | _ => some b

instance : Inhabited CAct := ⟨.tick⟩

def nexts (rules : CRules) : St × B → List (CAct × St × B) := fun (s, b) =>
  let cs : List CAct := (List.range s.conns.length).flatMap fun c =>
    [.start c, .begin c, .clock c, .over c, .place c false, .publish c false, .place c true, .publish c true, .reserve c, .leave c, .right c] ++ (List.range 3).map (.forward c)
  let ws : List CAct := (List.range s.gave.length).map .die
  let ms : List CAct := (List.range s.segs.length).flatMap fun m => [.kill m, .power m]
  let ks : List CAct := [.seal, .write, .fsyncOk, .fsyncFail, .back, .tick]
  ((cs ++ ws ++ ks ++ ms).filter (fair s)).filterMap fun a =>
    match b.take a, step demo rules s a with
    | some b, some s => some (a, s, b)
    | _, _ => none

def wrong : St × B → Option String := fun (s, _) =>
  if s.blamed then some "WAY: a run with the right of way or a section after a wait was refused, although nothing was lost"
  else if s.hist.order.any fun e => e.late.isSome && !s.excused.contains e.id then some "E1: a clock that does not fit, without an excuse" else check demo.toProg [0, 0] s.hist

def ccase (name : String) (rules : CRules) (workers : Nat) (todo : List (Nat × List Rk)) (b : B) (want : String) (max : Nat) : IO Bool :=
  report name want max (walk ((init [0, 0] workers todo : St), b) (nexts rules) wrong max)

/-- What each rule is there for. -/
def mistakes (max : Nat) : List (IO Bool) := [
  ccase "1: a second request starts on `stored`" { ownNewest := false } 1 [(0, [.inc 0, .get])] {} "TIME" max,
  ccase "4: moving forward without looking back" { forwardChecks := false } 2 [(0, [.sum]), (1, [.inc 0])] { moves := 1 } "ORDER" max,
  ccase "6: nothing is checked" { commitChecks := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "8: answers do not wait" { waits := false } 2 [(0, [.inc 0]), (1, [.same])] { powers := 1 } "LOST" max,
  ccase "9: what is reserved is changed" { reservedHolds := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "9: an old version is looked at" { reservesFirst := false } 2 [(0, [.inc 0]), (1, [.inc 0])] {} "ORDER" max,
  ccase "9: a section after a wait begins like any other" { wayFirst := false } 2 [(0, [.later 0]), (1, [.inc 0])] {} "WAY" max,
  ccase "12: a commit does not look at the clock" { clockChecks := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "ORDER" max,
  ccase "12: no waiting for `closing`" { closingWaits := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: the time given out is taken back" { gaveStays := false } 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 1 } "CLOCK" max,
  ccase "12: the time of the next version is not looked at" { timeChecks := false } 2 [(0, [.stamp 0]), (1, [.sameNow])] { ticks := 1 } "CLOCK" max,
  ccase "9, E1: the right of way does not help against the clock" { wayLate := false } 2 [(0, [.laterNow]), (1, [.getNow])] { ticks := 1 } "WAY" max,
  ccase "12: the time of a version goes down" { timeGrows := false } 3 [(0, [.laterNow]), (1, [.stamp 1]), (2, [.stamp 1])] { ticks := 1 } "CLOCK" max,
  ccase "4, 12: the clock was read before moving forward" { ownTime := false } 2 [(0, [.sameNow]), (1, [.stamp 1])] { ticks := 1, moves := 1 } "ORDER" max,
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
  ccase "good: two clocks" {} 2 [(0, [.stampSec 0]), (1, [.stamp 1, .getSec])] { ticks := 2 } "" max,
  ccase "good: slow runs" {} 2 [(0, [.stamp 0]), (1, [.getNow])] { ticks := 2, slow := 2 } "" max,
  ccase "good: a worker dies" {} 2 [(0, [.inc 0]), (1, [.inc 0, .getNow])] { dies := 1, kills := 1, ticks := 1 } "" max,
  ccase "good: a change that nobody expected after a wait" {} 2 [(0, [.peek 0]), (1, [.inc 0, .get])] { fails := 1, powers := 1 } "" max]

/-- These take a minute together. -/
def longs (max : Nat) : List (IO Bool) := [
  ccase "good: a worker dies" {} 2 [(0, [.inc 0, .laterNow]), (1, [.inc 0, .getNow])] { dies := 1, kills := 1, ticks := 1 } "" max,
  ccase "good: two clocks, one coarse" {} 2 [(0, [.getSec, .stampSec 0]), (1, [.getNow, .stamp 1])] { ticks := 2 } "" max,
  ccase "good: slow runs" {} 2 [(0, [.stamp 0, .getSec]), (1, [.getNow, .stamp 1])] { ticks := 2, slow := 2, moves := 1 } "" max]

end Cores.Commit
