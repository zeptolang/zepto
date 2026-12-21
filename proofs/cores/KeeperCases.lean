import Keeper
import Explore
import Walk
/-!
# The second design: all interleavings of small cases
-/
namespace Cores.Keeper

instance : Tables (List Nat) Nat Nat where
  get d x := d.getD x 0
  put d ws := ws.foldl (fun d (x, v) => d.set x v) d

inductive Rk
  | inc (x : Nat)    -- x = x + 1; answers it
  | get              -- a reading route: x0, x1
  | getNow           -- the same, and the clock
  | stamp (x : Nat)  -- x = the clock, looks at nothing
  | sum              -- x1 = x0 + x1
  | same             -- looks at x0, answers it, may change something and does not
  | sameNow          -- the same with the clock
  | later (x : Nat)  -- looks at x, waits (fetch), then x = x + the clock
  deriving Repr, BEq, Hashable, DecidableEq

def demo : KProg Rk Nat Nat Nat (List Nat) where
  start _ := 0
  reads r := r == .get || r == .getNow
  run
    | .inc x, _, f, _ => ⟨[x], [(x, f x + 1)], [f x + 1], none⟩
    | .get, _, f, _ => ⟨[0, 1], [], [f 0, f 1], none⟩
    | .getNow, _, f, t => ⟨[0, 1], [], [t, f 0, f 1], none⟩
    | .stamp x, _, _, t => ⟨[], [(x, t)], [], none⟩
    | .sum, _, f, _ => ⟨[0, 1], [(1, f 0 + f 1)], [f 0 + f 1], none⟩
    | .same, _, f, _ => ⟨[0], [], [f 0], none⟩
    | .sameNow, _, f, t => ⟨[0], [], [t, f 0], none⟩
    | .later x, 0, f, _ => ⟨[x], [], [f x], some 1⟩
    | .later x, _, f, t => ⟨[x], [(x, f x + t)], [], none⟩

abbrev S := K Rk (List Nat) Nat Nat Nat (List Nat)

structure B where
  ticks : Nat := 0
  fails : Nat := 0
  keepers : Nat := 0
  workers : Nat := 0
  kills : Nat := 0
  powers : Nat := 0
  deriving BEq, Hashable

def B.take (b : B) : KAct → Option B
  | .tick => if b.ticks > 0 then some { b with ticks := b.ticks - 1 } else none
  | .fsyncFail => if b.fails > 0 then some { b with fails := b.fails - 1 } else none
  | .newKeeper => if b.keepers > 0 then some { b with keepers := b.keepers - 1 } else none
  | .killWorker _ => if b.workers > 0 then some { b with workers := b.workers - 1 } else none
  | .killAll _ => if b.kills > 0 then some { b with kills := b.kills - 1 } else none
  | .power _ => if b.powers > 0 then some { b with powers := b.powers - 1 } else none
  | _ => some b

instance : Inhabited KAct := ⟨.tick⟩

def nexts (rules : KRules) : S × B → List (KAct × S × B) := fun (s, b) =>
  let cs : List KAct := (List.range s.conns.length).flatMap fun c => [.start c, .read c, .ask c, .look c, .want c, .change c, .hand c, .leave c]
  let ws : List KAct := (List.range s.workers.length).flatMap fun w => [.learn w, .check w, .killWorker w]
  let ms : List KAct := (List.range s.segs.length).flatMap fun m => [.killAll m, .power m]
  let ks : List KAct := [.close, .announced, .publish, .seal, .write, .fsyncOk, .fsyncFail, .rollback, .newKeeper, .tick]
  (cs ++ ws ++ ks ++ ms).filterMap fun a =>
    match b.take a, step demo rules s a with
    | some b, some s => some (a, s, b)
    | _, _ => none

def wrong : S × B → Option String := fun (s, _) =>
  if s.blamed then some "WAY: a run with the right of way was refused, although nothing was lost" else check demo.toProg [0, 0] s.hist

def kcase (name : String) (rules : KRules) (workers : Nat) (todo : List (Nat × List Rk)) (b : B) (want : String) (max : Nat) : IO Bool :=
  report name want max (walk ((init [0, 0] workers todo : S), b) (nexts rules) wrong max)

end Cores.Keeper
