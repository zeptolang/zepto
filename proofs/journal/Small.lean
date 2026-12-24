import Model
import Walk
/-!
# All small runs of the journal

Every call of the system succeeds or fails, the program is killed after each of them, the power fails with every choice
of what is lost. What `Theorems.lean` proves for all runs is looked for here in all small ones, also with today's code.
-/
namespace Journal

deriving instance Hashable for Cell, FOp, File, Disk, J, Wait, Way, S
instance : Inhabited (Act T) := ⟨.kill⟩

/-- All results that the calls of a piece of code can have, also those that end before it does (a kill). -/
def Code.all : Code T α → List (List Res)
  | .ret _ => [[]]
  | .sys (.write _) k => [] :: ((k true).all.map (.ok :: ·) ++ (k false).all.flatMap fun r => [.no false :: r, .no true :: r])
  | .sys _ k => [] :: ((k true).all.map (.ok :: ·) ++ (k false).all.map (.no false :: ·))


def fates : Nat → List (List Fate)
  | 0 => [[]]
  | n + 1 => [] :: (fates n).flatMap fun f => [.done :: f, .torn :: f, .bad :: f]

/-- What a walk may hold: changes, results that are not `ok`, kills, power losses, rewritings; and whether writes keep
their order, and whether the program may be killed between a failed fsync and the cut. -/
structure Bounds where
  commits : Nat := 2
  fails : Nat := 1
  kills : Nat := 1
  powers : Nat := 1
  compacts : Nat := 0
  fetches : Nat := 0
  ordered : Bool := true
  gap : Bool := false
  /-- how lines are written -/
  ways : List Way := [.keep]
  /-- look only for answers that told too much -/
  toldOnly : Bool := false
  deriving BEq, Hashable

def Bounds.use (b : Bounds) (rs : List Res) (done : Bool) : Option Bounds :=
  let n := (rs.filter (· != .ok)).length
  if n ≤ b.fails && (done || b.kills > 0) then some { b with fails := b.fails - n, kills := if done then b.kills else b.kills - 1 } else none

def next (fx : Fixes) : S Nat × Bounds → List (Act Nat × S Nat × Bounds) := fun (s, b) =>
  let go (a : Act Nat) (b : Option Bounds) := match b, step fx s a with | some b, some s => [(a, s, b)] | _, _ => []
  let coded {α} (c : Code Nat α) (a : List Res → Act Nat) (b : Bounds) := c.all.flatMap fun rs => go (a rs) (b.use rs (c.run s.disk rs).2.isSome)
  match s.mem with
  | none =>
    (match read s.disk.main.cells with
      | some l => coded (dataOpen (T := Nat) fx l.length) .start b ++ (if b.compacts > 0 then coded (dataOpenNew fx (s.disk.main.start ++ l)) .startNew { b with compacts := b.compacts - 1 } else [])
      | none => []) ++
    (if b.powers > 0 then powers s b go else [])
  | some h =>
    (if b.commits > 0 then b.ways.flatMap fun way => coded (journalWrite fx s.j b.commits way) (.commit b.commits way) { b with commits := b.commits - 1 } else []) ++
    coded (dataSync fx s.j) .sync b ++
    (if b.compacts > 0 then coded (compact fx s.j h) .compact { b with compacts := b.compacts - 1 } else []) ++
    (if s.waiting.isEmpty && !s.told.contains h then go .read (some b) else []) ++
    (if b.fetches > 0 then go .fetch (some { b with fetches := b.fetches - 1 }) else []) ++
    (if b.kills > 0 then go .kill (some { b with kills := b.kills - 1 }) else []) ++
    (if b.powers > 0 then powers s b go else [])
where
  powers (s : S Nat) (b : Bounds) (go : Act Nat → Option Bounds → List (Act Nat × S Nat × Bounds)) :=
    (s.disk.main :: s.disk.old).zipIdx.flatMap fun (file, name) => (fates file.pend.length).flatMap fun f =>
      if b.ordered && !inOrder f then [] else go (.power f name) (some { b with powers := b.powers - 1 })

def bad (b₀ : Bounds) : S Nat × Bounds → Option String := fun (s, _) =>
  match s.mem with
  | none => if b₀.ordered && (read s.disk.main.cells).isNone then some "REFUSES: the program does not start again" else none
  | some m =>
    if let some t := s.told.find? fun t => !t.isPrefixOf m then some s!"LOST: an answer has told of the changes {t}, the tables hold {m}"
    else if let some t := if b₀.toldOnly then none else s.refused.find? m.contains then some s!"BACK: the request of change {t} was told that it did not happen, the tables hold {m}"
    else if !s.was.any m.isPrefixOf then some s!"NEW: the service never had the tables {m}" else none

/-- The first start, in an empty folder. -/
def begun (fx : Fixes) : S Nat := (step fx init (.startNew (List.replicate (if fx.openSyncs then 8 else 6) .ok))).getD init

def case (name : String) (fx : Fixes) (b : Bounds) (want : String) (max : Nat) : IO Bool :=
  report name want max (walk (begun fx, b) (fun s => (next fx s).filter fun (_, s', _) => b.gap || s'.mem.isSome || !s'.disk.main.lies) (bad b) max)

end Journal
