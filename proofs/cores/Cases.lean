import Explore
/-!
# The small cases

A tiny service: a table whose rows hold the time at which they were added. Its routes are the shapes that matter.
-/
namespace Cores

inductive Rt
  | add      -- T.add(at=now()); answers its id
  | get      -- a reading route: [r.at for r in T]
  | getNow   -- a reading route that also reads the clock
  | once     -- if len(T) == 0 { T.add(at=0) }; may change something and seldom does
  | paid     -- let n = len(T); fetch(n); T.add(at=0)
  | ask      -- let n = len(T); fetch("x"); answers n; it is not marked as reading
  | live     -- an event stream: T.add; send(len(T)); T.add
  deriving Repr, BEq, Hashable, DecidableEq

def demo : Prog Rt (List Nat) Nat (List Nat) where
  start _ := 0
  reads r := r == .get || r == .getNow
  sect
    | .add, _, d, t => ⟨some (d ++ [t]), [d.length + 1], none⟩
    | .get, _, d, _ => ⟨none, d, none⟩
    | .getNow, _, d, t => ⟨none, t :: d, none⟩
    | .once, _, d, _ => if d.isEmpty then ⟨some [0], [1], none⟩ else ⟨none, [d.length], none⟩
    | .paid, 0, d, _ => ⟨none, [d.length], some 1⟩
    | .paid, _, d, _ => ⟨some (d ++ [0]), [d.length + 1], none⟩
    | .ask, 0, d, _ => ⟨none, [], some (d.length + 1)⟩
    | .ask, n, _, _ => ⟨none, [n - 1], none⟩
    | .live, 0, d, _ => ⟨some (d ++ [0]), [d.length + 1], some 1⟩
    | .live, _, d, _ => ⟨some (d ++ [0]), [], none⟩

structure Case where
  name : String
  todo : List (List Rt)
  b : Budget := {}
  rules : Rules := {}
  /-- what must be found; `""`: nothing -/
  want : String := ""

def Case.run (c : Case) (max : Nat) : IO Bool :=
  report c.name c.want max (walk ((init [] c.todo : St Rt (List Nat) Nat (List Nat)), c.b) (nexts demo c.rules) (fun s => check demo [] s.1) max)

end Cores
