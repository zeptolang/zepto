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
  deriving Repr, BEq, Hashable, DecidableEq

def demo : CProg Rk Nat Nat Nat (List Nat) where
  start _ := 0
  reads r := r == .get || r == .getNow
  run
    | .inc x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none, false⟩
    | .get, _, f, _ => ⟨[0, 1], [], [f 0, f 1], none, false⟩
    | .getNow, _, f, t => ⟨[0, 1], [], [t, f 0, f 1], none, true⟩
    | .stamp x, _, _, t => ⟨[], [(x, t)], [], none, true⟩
    | .sum, _, f, _ => ⟨[0, 1], [(1, f 0 + f 1)], [f 0 + f 1], none, false⟩
    | .same, _, f, _ => ⟨[0], [], [f 0], none, false⟩
    | .sameNow, _, f, t => ⟨[0], [], [t, f 0], none, true⟩
    | .later x, 0, f, _ => ⟨[x], [], [f x], some 1, false⟩
    | .later x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none, false⟩
    | .laterNow, 0, _, _ => ⟨[], [], [], some 1, false⟩
    | .laterNow, _, _, t => ⟨[], [(0, t)], [], none, true⟩

abbrev St := S Rk (List Nat) Nat Nat Nat (List Nat)

structure B where
  ticks : Nat := 0
  fails : Nat := 0
  dies : Nat := 0
  kills : Nat := 0
  powers : Nat := 0
  /-- moving forward, and asking for the right of way without need -/
  moves : Nat := 0
  deriving BEq, Hashable

def B.take (b : B) : CAct → Option B
  | .tick => if b.ticks > 0 then some { b with ticks := b.ticks - 1 } else none
  | .fsyncFail => if b.fails > 0 then some { b with fails := b.fails - 1 } else none
  | .die _ => if b.dies > 0 then some { b with dies := b.dies - 1 } else none
  | .kill _ => if b.kills > 0 then some { b with kills := b.kills - 1 } else none
  | .power _ => if b.powers > 0 then some { b with powers := b.powers - 1 } else none
  | .forward _ _ => if b.moves > 0 then some { b with moves := b.moves - 1 } else none
  | _ => some b

instance : Inhabited CAct := ⟨.tick⟩

def nexts (rules : CRules) : St × B → List (CAct × St × B) := fun (s, b) =>
  let cs : List CAct := (List.range s.conns.length).flatMap fun c =>
    [.start c, .begin c, .clock c, .over c, .place c, .publish c, .reserve c, .leave c, .right c] ++ (List.range 3).map (.forward c)
  let ws : List CAct := (List.range s.gave.length).map .die
  let ms : List CAct := (List.range s.segs.length).flatMap fun m => [.kill m, .power m]
  let ks : List CAct := [.seal, .write, .fsyncOk, .fsyncFail, .back, .tick]
  ((cs ++ ws ++ ks ++ ms).filter (fair s)).filterMap fun a =>
    match b.take a, step demo rules s a with
    | some b, some s => some (a, s, b)
    | _, _ => none

def wrong : St × B → Option String := fun (s, _) =>
  if s.blamed then some "WAY: a run with the right of way or a section after a wait was refused, although nothing was lost" else check demo.toProg [0, 0] s.hist

def ccase (name : String) (rules : CRules) (workers : Nat) (todo : List (Nat × List Rk)) (b : B) (want : String) (max : Nat) : IO Bool :=
  report name want max (walk ((init [0, 0] workers todo : St), b) (nexts rules) wrong max)

end Cores.Commit
