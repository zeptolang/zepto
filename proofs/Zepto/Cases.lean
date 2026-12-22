import Zepto.Check
import Zepto.Machine
/-! Small programs that show that the theorems speak about something: right pairs that are accepted, and for each rule of the checker a
wrong pair that only this rule refuses: `tests/rules.py` switches the rules off one by one, and each time a line of this file must fail.
`bad` also runs the pair and demands that the two differ. -/
namespace Zepto.Cases
open Std

abbrev r := Term.reg
abbrev n (v : Nat) : Term := .cst (BitVec.ofNat 64 v)
def frame (o : Int) : Term := .sym frameSym o
def is (c : Cond) (a b : Term) : Term := .op2 (.cmp c) a b
def mem (a : Nat) : Term := .load 0 8 (n a)
def call (f : String) (args : List Term := []) (d : Option Nat := none) (line : Nat := 0) : Op := .call (some f) args d (line, 0)
def log (t : Term) (d : Option Nat := none) : Op := call "log" [t] d
def leave_ (o : Int) : Op := call "rt_try_leave" [frame o]
def enter_ (o : Int) (t h : Nat) (line : Nat := 0) : Exit := .enter (frame o) (line, 0) t h

/-- Functions to call: `log v` writes v and gives how much was written, `grow` changes the memory at 0x1000 and the header there, `bad`
fails with message 9 + its line. Entering a try changes the memory, too, and fails in line 7 with the address of the frame. In the map 0x3000 a key k ≥ 8 stands at k. -/
def env : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun m k => if m = 0x3000 ∧ k.toNat ≥ 8 then k else 0)
  fun w f args (line, _) => match f, args with
  | some "log", v :: _ => let out := w.out.push v.toInt; .ret (BitVec.ofNat 64 out.size) { w with out }
  | some "grow", _ => .ret 0 { w.store 8 0x1000 77 with heads := w.heads.insert 0x1000 88 }
  | some "bad", _ => .thrown (BitVec.ofNat 64 (9 + line)) w
  | some "overflow", args | some "badIndex", args => .thrown (BitVec.ofNat 64 (100 + line) + args.headD 0) w
  | some "rt_try_enter", a => if line = 7 then .thrown (a.headD 0) w else .ret 0 { w.store 8 0x1000 78 with heads := w.heads.insert 0x1000 89 }
  | _, _ => .ret 0 w

/-- What a program writes and gives back, begun at its last block with 1, 2, 3 ... in the registers. -/
def result (P : Prog) (x : Nat := 1) : Option (String × List Int × Array Int) :=
  let s : State env := ⟨fun r => BitVec.ofNat 64 (r + x), {}, []⟩
  match run P 1000 P.blocks.back!.ops P.blocks.back!.exit s with
  | some (.ret vs w) => some ("ret", vs.map BitVec.toInt, Mem.out w)
  | some (.thrown v w) => some ("thrown", [v.toInt], Mem.out w)
  | some (.trap w) => some ("trap", [], Mem.out w)
  | some (.stopped w) => some ("stopped", [], Mem.out w)
  | some .wrong => some ("wrong", [], #[])
  | none => none

def prog (bs : List (List Op × Exit)) (killed : List Nat := []) : Prog := ⟨(bs.map fun (o, x) => ⟨o, x⟩).toArray, killed⟩
abbrev Claims := List (Nat × Cut)

def ok (S T : Prog) (cs : Claims) (start : List (Nat × Nat) := []) : Bool :=
  let all : Cuts := cs.foldl (fun a (j, c) => a.set! j (some c)) (Array.replicate T.blocks.size none)
  match accept S T all (T.blocks.size - 1) start all.stay with | .ok _ => true | .error _ => false

/-- The pair is accepted, and both do the same. -/
def good (S T : Prog) (cs : Claims) : Bool := ok S T cs && result S == result T && (result S).isSome
/-- The pair is refused, and the two differ. -/
def bad (S T : Prog) (cs : Claims) (x : Nat := 1) : Bool := !ok S T cs && result S x != result T x

def same (l : List Nat) : List (Nat × Term) := l.map fun x => (x, r x)
/-- The claim that source and target stand at the beginning of block j, with the same registers `l`. -/
def at_ (j : Nat) (l : List Nat := []) (facts : List (Nat × Term) := []) (catches := false) (tries : List (Int × Nat) := []) : Nat × Cut :=
  (j, { at_ := (j, 0), rel := same l, facts, catches, tries })

/-! ## Right pairs -/

-- a loop that counts down from 3 and writes; the target keeps the counter in 7 and computes the product once
def loopS := prog [([log (.op2 .mul (r 1) (n 6)), .set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], .ret [r 0]), ([.set 0 (n 3)], .jmp 0)]
def loopT (k : Nat) := prog [([log (r 8), .set 7 (.op2 .sub (r 7) (n 1))], .br (is .le (r 7) (n 0)) 1 0), ([], .ret [r 7]),
  ([.set 7 (n 3), .set 8 (.op2 .mul (r 1) (n k))], .jmp 0)]
def loopCuts : Claims :=
  [at_ 2 [1], (0, { at_ := (0, 0), rel := [(7, r 0), (8, .op2 .mul (r 1) (n 6))] }), (1, { at_ := (1, 0), rel := [(7, r 0)] })]
#guard good loopS (loopT 6) loopCuts
#guard result loopS == some ("ret", [0], #[12, 12, 12])

-- an error inside a try is caught in both, with its message
def tryS := prog [([call "bad"], .trap), ([log (r excLoc)], .ret [r 3]), ([.set 3 (frame 0)], .enter (r 3) (0, 0) 0 1)]
def tryT (o : Int) (line := 0) := prog [([call "bad"], .trap), ([log (r excLoc)], .ret [frame o]), ([], enter_ o 0 1 line)]
def tryCuts : Claims := [at_ 2, at_ 1 [excLoc] [(3, frame 0)] true]
#guard good tryS (tryT 0) tryCuts
#guard result tryS == some ("ret", [0x9000], #[9])

-- a map: get and set of one key become one search
def mapS (v : Nat) := prog [([call "map_getOr" [n 0x3000, r 0, n 5] (some 1), call "map_set" [n 0x3000, r 0, n v]], .ret [r 1, mem 8]), ([], .jmp 0)]
def mapT (t : Term → Term) (hit : List Op) (size := 8) := prog [([.set 5 (.find 0 (n 0x3000) (r 0))], .br (t (is .eq (r 5) (n 0))) 1 2),
  ([.set 6 (n 5), call "map_set" [n 0x3000, r 0, n 4]], .jmp 3), ([.set 6 (.load 0 8 (r 5)), .store size (r 5) (n 4)] ++ hit, .jmp 3),
  ([], .ret [r 6, mem 8]), ([], .jmp 0)]
def mapCuts : Claims := [(4, { at_ := (1, 0), rel := same [0] }), at_ 0 [0]]
#guard good (mapS 4) (mapT id []) mapCuts
#guard ok (mapS 4) (mapT id []) mapCuts && result (mapS 4) 8 == result (mapT id []) 8 && result (mapS 4) 8 == some ("ret", [0, 4], #[])

/-! ## Wrong pairs -/

/-- One block each, with the same registers 0 to 3 at the beginning. -/
def one (S T : List Op × Exit) (killed : List Nat := []) (x : Nat := 1) : Bool :=
  bad (prog [S]) (prog [T] killed) [at_ 0 [0, 1, 2, 3]] x

-- results; arguments, functions, places and order of calls
#guard one ([], .ret [r 0]) ([], .ret [r 1])
#guard one ([log (r 0)], .ret []) ([log (r 1)], .ret [])
#guard one ([call "log" [r 0]], .ret []) ([call "bad" [r 0]], .ret [])
#guard one ([call "bad" [] none 1], .ret []) ([call "bad" [] none 2], .ret [])
#guard one ([log (r 0), log (r 1)], .ret []) ([log (r 1), log (r 0)], .ret [])
#guard one ([log (r 0)], .ret []) ([], .ret [])
#guard one ([], .ret []) ([], .trap)
-- the results of two calls are two values
#guard one ([log (r 0) (some 4), log (r 0) (some 5)], .ret [r 4]) ([log (r 0) (some 4), log (r 0) (some 5)], .ret [r 5])
-- size, address and value of a store
#guard one ([.store 8 (n 64) (n 300)], .ret [mem 64]) ([.store 1 (n 64) (n 300)], .ret [mem 64])
#guard one ([.store 8 (n 64) (n 3)], .ret [mem 64]) ([.store 8 (n 72) (n 3)], .ret [mem 64])
#guard one ([.store 8 (n 64) (n 3)], .ret [mem 64]) ([.store 8 (n 64) (n 4)], .ret [mem 64])
-- a load goes over a store, a call, the entry of a try; a header goes over a call (`hoist` once did that) and the entry of a try
#guard one ([.set 4 (mem 64), .store 8 (n 64) (n 3)], .ret [r 4]) ([.store 8 (n 64) (n 3), .set 4 (mem 64)], .ret [r 4])
#guard one ([call "grow", .set 4 (mem 0x1000)], .ret [r 4]) ([.set 4 (mem 0x1000), call "grow"], .ret [r 4])
#guard one ([call "grow", .set 4 (.hdr 0 (n 0x1000))], .ret [r 4]) ([.set 4 (.hdr 0 (n 0x1000)), call "grow"], .ret [r 4])
def early (t : Term) (S : Bool) := prog [([.set 4 t], .jmp 2) , ([], .ret []), ([leave_ 0], .ret [r 4]), ([.set 4 t], enter_ 0 (if S then 0 else 2) 1)]
#guard bad (early (mem 0x1000) true) (early (mem 0x1000) false) [at_ 3, at_ 1 (catches := true)]
#guard bad (early (.hdr 0 (n 0x1000)) true) (early (.hdr 0 (n 0x1000)) false) [at_ 3, at_ 1 (catches := true)]
-- a register that calls do not keep: behind a call, behind the entry of a try, where an error is caught
#guard one ([.set 4 (n 7), log (r 0)], .ret [r 4]) ([.set 4 (n 7), log (r 0)], .ret [r 4]) [4]
def keeps (killed : List Nat) := prog [([log (r 4), leave_ 0], .ret []), ([], .ret []), ([.set 4 (n 7)], enter_ 0 0 1)] killed
#guard bad (keeps []) (keeps [4]) [at_ 2, at_ 1 (catches := true)]
def caught (S : Bool) (killed : List Nat) := prog [(if S then [.set 4 (n 7), call "bad"] else [call "bad"], .trap), ([], .ret [r 4]), ([.set 4 (n 6)], enter_ 0 0 1)] killed
#guard bad (caught true []) (caught false []) [at_ 2, at_ 1 [4] (catches := true)]
def lost (killed : List Nat) := prog [([.set 4 (n 7), call "bad"], .trap), ([], .ret [r 4]), ([.set 4 (n 6)], enter_ 0 0 1)] killed
#guard bad (lost []) (lost [4]) [at_ 2, at_ 1 [4] (catches := true)]
-- a register that nothing was written to
#guard one ([.set 4 (n 7)], .ret [r 4]) ([], .ret [r 4])

-- a check: its condition, function, place, arguments; that it is there; that it is not there twice
def check (c : Nat) (sym := "overflow") (line := 0) (args : List Term := []) : Op := .guard (is .uge (r 0) (n c)) sym args (line, 0)
#guard one ([check 1], .ret []) ([check 2], .ret [])
#guard one ([check 1], .ret []) ([check 1 "log"], .ret [])
#guard one ([check 1 (line := 1)], .ret []) ([check 1 (line := 2)], .ret [])
#guard one ([check 1 (args := [r 0])], .ret []) ([check 1 (args := [r 1])], .ret [])
#guard one ([check 1], .ret []) ([], .ret [])
#guard one ([], .ret []) ([check 1], .ret [])
#guard ok (prog [([check 5, check 5], .ret [])]) (prog [([check 5], .ret [])]) [at_ 0 [0]]
#guard ok (prog [([check 5], .ret [])]) (prog [([check 5, check 5], .ret [])]) [at_ 0 [0]]
-- a check that fails ends only if its function does not return
def fails (sym : String) := prog [([.guard (n 1) sym [] (0, 0), log (r 0)], .ret [])]
#guard ok (fails "overflow") (prog [([call "overflow"], .trap)]) [at_ 0 [0]]
#guard !ok (fails "log") (prog [([call "log"], .trap)]) [at_ 0 [0]]
#guard !ok (prog [([call "log"], .trap)]) (fails "log") [at_ 0 [0]]
#guard ok (prog [([call "overflow"], .ret [n 1])]) (prog [([call "overflow"], .ret [n 2])]) [at_ 0]
#guard one ([log (r 0)], .ret [n 1]) ([log (r 0)], .ret [n 2])

-- a branch the other way round, on another question
def branch (c : Term) (a b : Nat) := prog [([], .br c 1 2), ([], .ret [n a]), ([], .ret [n b]), ([], .jmp 0)]
def branchCuts : Claims := [at_ 3 [0, 1], at_ 0 [0, 1], at_ 1, at_ 2]
#guard good (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .eq (r 0) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .ne (r 0) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .eq (r 1) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (prog [([], .ret [n 20]), ([], .jmp 0)]) [at_ 1 [0]]
#guard bad (branch (is .eq (r 0) (n 2)) 10 20) (prog [([], .ret [n 10]), ([], .jmp 0)]) [at_ 1 [0]]

-- the map: a hit or a miss that is not known, another slot, another value, another size
#guard bad (mapS 4) (mapT (fun t => .op2 .xor t (n 1)) []) mapCuts
#guard bad (mapS 4) (mapT (fun t => .op2 .xor t (n 1)) []) mapCuts 8
def setS := prog [([call "map_set" [n 0x3000, r 0, n 300]], .ret [mem 0, mem 8, mem 16])]
def setT (known : Bool) (a v : Term) (size := 8) (search := r 0) := prog [([.store size a v], .ret [mem 0, mem 8, mem 16]), ([call "map_set" [n 0x3000, r 0, n 300]], .ret [mem 0, mem 8, mem 16]),
  ([.set 5 (.find 0 (n 0x3000) search)], if known then .br (is .eq (r 5) (n 0)) 1 0 else .jmp 0)]
#guard ok setS (setT true (r 5) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })]
#guard bad setS (setT false (r 5) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })]
#guard bad setS (setT true (n 16) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard bad setS (setT true (r 5) (n 4)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard bad setS (setT true (r 5) (n 300) (size := 1)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard one ([call "map_at" [n 0x3000, r 0] (some 4)], .ret [r 4]) ([.set 4 (.load 0 8 (.find 0 (n 0x3000) (r 0)))], .ret [r 4])
#guard one ([call "map_getOr" [n 0x3000, r 0, n 5] (some 4)], .ret [r 4]) ([.set 4 (.load 0 8 (.find 0 (n 0x3000) (r 0)))], .ret [r 4])
#guard one ([call "map_getOr" [n 0x3000, r 0, n 5] (some 4)], .ret [r 4]) ([.set 4 (n 5)], .ret [r 4]) [] 8
-- behind the store of a fused update a load finds the new value
#guard bad (prog [([.set 4 (mem 8), call "map_set" [n 0x3000, r 0, n 300]], .ret [r 4])])
  (prog [([.store 8 (r 5) (n 300), .set 4 (mem 8)], .ret [r 4]), ([.set 4 (mem 8), call "map_set" [n 0x3000, r 0, n 300]], .ret [r 4]),
    ([.set 5 (.find 0 (n 0x3000) (r 0))], .br (is .eq (r 5) (n 0)) 1 0)]) [(2, { at_ := (0, 0), rel := same [0] })] 8

-- claims that are not so when a block is reached: about a location of the target, about a register of the source, about a try, about a
-- place that the source is not at; a block that is no cut point is walked through, so a circle without one is refused
#guard bad loopS (loopT 5) loopCuts
def countS := prog [([.set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], .ret [r 0]), ([.set 0 (n 3)], .jmp 0)]
def countT := prog [([.set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], .ret [n 3]), ([.set 0 (n 3)], .jmp 0)]
#guard bad countS countT [at_ 2, at_ 0 [0], at_ 1 [0] [(0, n 3)]]
#guard bad (prog [([log (r 0)], .jmp 1), ([], .ret []), ([], .jmp 0)]) (prog [([], .jmp 1), ([], .ret []), ([], .jmp 0)]) [at_ 2 [0], at_ 0 [0], at_ 1]
#guard bad (prog [([log (r 0)], .ret []), ([], .jmp 0)]) (prog [([], .jmp 0), ([], .jmp 0)]) [at_ 1 [0], at_ 0 [0]]
def turn := prog [([], .jmp 0), ([], .jmp 0)]
#guard ok turn turn [at_ 1, at_ 0]
#guard !ok turn turn [at_ 1]

-- tries: another frame, another place, another block that catches, a try that was not left, one that is not active, twice the same frame
def enters (o : Int) (line : Nat) := prog [([call "bad"], .trap), ([], .ret []), ([], enter_ o 0 1 line)]
#guard good (enters 0 7) (enters 0 7) [at_ 2, at_ 1 (catches := true)]
#guard bad (enters 0 7) (enters 8 7) [at_ 2, at_ 1 (catches := true)]
#guard bad (enters 0 7) (enters 0 8) [at_ 2, at_ 1 (catches := true)]
def second (h : Nat) := prog [([call "bad"], .trap), ([], .ret [n 1]), ([], .ret [n 2]), ([], enter_ 0 0 h)]
#guard bad (second 1) (second 2) [at_ 3, at_ 1 (catches := true), at_ 2 (catches := true)]
def leaves (o : Int) (x : Exit) (o' : Int := 0) := prog [([leave_ o], x), ([], .ret [n 4]), ([], enter_ o' 0 1)]
#guard good (leaves 0 (.ret [n 3])) (leaves 0 (.ret [n 3])) [at_ 2, at_ 1 (catches := true)]
#guard result (leaves 8 (.ret [n 3])) == some ("wrong", [], #[]) && !ok (leaves 8 (.ret [n 3])) (leaves 8 (.ret [n 3])) [at_ 2, at_ 1 (catches := true)]
def stays := prog [([], .ret [n 3]), ([], .ret [n 4]), ([], enter_ 0 0 1)]
#guard result stays == some ("wrong", [], #[]) && !ok stays stays [at_ 2, at_ 1 (catches := true)]
def nested (o : Int) := prog [([call "bad"], .trap), ([leave_ 0], .ret []), ([], .ret []), ([], enter_ o 0 1), ([], enter_ 0 3 2)]
#guard ok (nested 64) (nested 64) [at_ 4, at_ 2 (catches := true), (1, { at_ := (1, 0), catches := true, tries := [(0, 2)] })]
#guard !ok (nested 0) (nested 0) [at_ 4, at_ 2 (catches := true), (1, { at_ := (1, 0), catches := true, tries := [(0, 2)] })]
-- an error behind the try is not caught there
def after (S : Bool) := prog [([leave_ 0, call "bad"], .ret [n 1]), ([], .ret [n 2]), ([], enter_ 0 0 1), ([], if S then .jmp 2 else .ret [n 2])]
#guard bad (after true) (after false) [at_ 3]
-- block 1 is reached with the try and claims to be without it: the error there would leave the function
def outside (S : Bool) := prog [([leave_ 0, call "bad"], .ret []), ([], .ret [n 4]), ([], if S then .jmp 3 else .jmp 3), ([call "bad"], .trap), ([], enter_ 0 2 1)]
#guard !ok (outside true) (outside false) [at_ 4, at_ 1 (catches := true), at_ 3]
-- a message is never null, but only where an error was caught
def message (S : Bool) := prog [([], .br (is .eq (r excLoc) (n 0)) 1 2), ([], .ret [n (if S then 10 else 11)]), ([], .ret [n 20]), ([.set excLoc (n 0)], .jmp 0)]
#guard bad (message true) (message false) [at_ 3, at_ 0 [excLoc] (catches := true), at_ 2]
#guard ok (prog [([call "bad"], .trap), ([], .br (is .eq (r excLoc) (n 0)) 2 3), ([], .ret [n 1]), ([], .ret [n 2]), ([], enter_ 0 0 1)])
  (prog [([call "bad"], .trap), ([], .ret [n 2]), ([], enter_ 0 0 1)]) [(2, { at_ := (4, 0) }), at_ 1 [excLoc] (catches := true)]
-- a store throws nothing, everything else may
def throws (o : Op) := !ok (prog [([o, .set 9 (n 6), leave_ 0], .ret []), ([], .ret [r 9]), ([.set 9 (n 5)], enter_ 0 0 1)])
  (prog [([o, leave_ 0], .ret []), ([], .ret [n 6]), ([], enter_ 0 0 1)]) [at_ 2, at_ 1 [] [(9, n 6)] true]
#guard throws (log (n 0)) && throws (check 1) && !throws (.store 8 (n 64) (n 0))

/-! ## The claims at the start -/

-- a parameter that is not where the convention puts it; two names for one register; a value that a register need not have; another
-- place than the beginning; an active try; a message; a source whose registers calls change
#guard !ok (prog [([], .ret [r 0])]) (prog [([], .ret [r 1])]) [(0, { at_ := (0, 0), rel := [(1, r 0)] })] [(0, 0)]
#guard bad (prog [([], .ret [r 0])]) (prog [([], .ret [r 1])]) [(0, { at_ := (0, 0), rel := [(0, r 0), (1, r 0)] })]
#guard bad (prog [([], .ret [r 0])]) (prog [([], .ret [n 5])]) [at_ 0 [0] [(0, n 5)]]
#guard bad (prog [([], .ret [n 5])]) (prog [([], .ret [r 0])]) [(0, { at_ := (0, 0), rel := [(0, n 5)] })]
#guard bad (prog [([], .ret [n 1]), ([], .ret [n 2])]) (prog [([], .ret [n 1])]) [at_ 0]
#guard bad (prog [([], .br (is .eq (r excLoc) (n 0)) 1 2), ([], .ret [n 1]), ([], .ret [n 2]), ([], .jmp 0)]) (prog [([], .ret [n 2])])
  [(0, { at_ := (3, 0), catches := true })] (2 ^ 64 - excLoc)
def inTry := prog [([], .ret [n 4]), ([leave_ 0], .ret [])]
#guard result inTry == some ("wrong", [], #[]) && !ok inTry inTry [at_ 1 (tries := [(0, 0)]), at_ 0 (catches := true)]
#guard bad (prog [([.set 4 (n 7), log (r 0)], .ret [r 4])] [4]) (prog [([.set 4 (n 7), log (r 0)], .ret [r 4])]) [at_ 0 [0]]

/-! ## The two readings of the instructions: `bridge` -/

def plain (o : List Op) (x : Exit) (killed : List Nat := []) := prog [(o, x)] killed
#guard bridge (plain [.set 3 (.hdr 0 (r 1)), .set 4 (.find 0 (r 1) (r 2))] (.ret [r 3]))
  (plain [.set 3 (.load 0 8 (r 1)), call "map_find" [r 1, r 2] (some 4)] (.ret [r 3, r 50])) [50]
/-- Refused, and the target gives back something else than the source and the kept register 50. -/
def apart (P Q : Prog) (kept : List Nat := [50]) : Bool :=
  let more (l : List Int) := l ++ kept.map fun k => Int.ofNat (k + 1)
  !bridge P Q kept && (result P).map (fun (s, vs, o) => (s, if s == "ret" then more vs else vs, o)) != result Q
#guard apart (plain [.set 50 (n 1)] (.ret [])) (plain [.set 50 (n 1)] (.ret [r 50]))
#guard apart (plain [.set 3 (n 1)] (.ret [r 3])) (plain [.set 3 (n 2)] (.ret [r 3, r 50]))
#guard apart (plain [.set 3 (.hdr 0 (n 64)), .store 8 (n 64) (n 9)] (.ret [r 3])) (plain [.store 8 (n 64) (n 9), .set 3 (mem 64)] (.ret [r 3, r 50]))
#guard apart (plain [.set 3 (.hdr 0 (n 64))] (.ret [r 3])) (plain [.set 4 (.load 0 8 (n 64))] (.ret [r 3, r 50]))
#guard !bridge (plain [.set 3 (.hdr 0 (r 1))] (.ret [r 3])) (plain [.set 3 (.load 0 8 (r 2))] (.ret [r 3, r 50])) [50]
#guard apart (plain [.set 3 (.find 0 (n 0x3000) (n 8))] (.ret [r 3])) (plain [call "map_find" [n 0x3000, n 8] (some 4)] (.ret [r 3, r 50]))
#guard apart (plain [.set 3 (.find 0 (n 0x3000) (n 8))] (.ret [r 3])) (plain [call "map_find" [n 0x3000, n 9] (some 3)] (.ret [r 3, r 50]))
#guard apart (plain [.set 3 (.find 0 (n 0x3000) (n 8))] (.ret [r 3])) (plain [call "map_find" [n 0x3008, n 8] (some 3)] (.ret [r 3, r 50]))
#guard apart (plain [log (r 0)] (.ret [])) (plain [] (.ret [r 50]))
#guard apart (plain [] (.ret [r 3])) (plain [] (.ret [r 4, r 50]))
#guard apart (plain [] (.ret [r 3])) (plain [] (.ret [r 3]))
def goes (t : Nat) (kept : List Term) := prog [([], .ret (n 1 :: kept)), ([], .ret (n 2 :: kept)), ([], .jmp t)]
#guard bridge (goes 0 []) (goes 0 [r 50]) [50] && apart (goes 0 []) (goes 1 [r 50])
#guard apart (plain [log (r 3)] (.ret [r 3])) (plain [log (r 3)] (.ret [r 3, r 50]) [3])
#guard apart (plain [log (r 3)] (.ret [r 3]) [3]) (plain [log (r 3)] (.ret [r 3, r 50]))
#guard apart (prog [([], .ret []), ([], .ret [])]) (prog [([], .ret [r 50]), ([], .ret [r 50]), ([], .ret [])])
#guard !bridge (plain [] (.ret [])) (plain [] (.ret [r excLoc])) [excLoc]

/-! ## Headers that could be read through null (`basesOk`, a test) -/

/-- Reads a length through register 1, a copy of the parameter 0, before `optimize` in block 1 or 0, and after it in block 0 through `by_`. -/
def lengthOf (marked : Bool) (early : Bool) (by_ : Nat) : Fn :=
  let i : Ins := { op := "", dst := none, a := none, b := none, c := none, imm := 0, cond := .eq, size := 0, hdr := false, pos := (1, 0), sym := "", t := 0, e := 0, args := [] }
  let copy := { i with op := "mov", dst := some 1, a := some 0, hdr := marked }
  let len (r : Nat) := { i with op := "load", dst := some 2, a := some r, size := 8, hdr := true }
  let go := { i with op := "jmp", t := 1 }
  let out := { i with op := "ret", a := some 2 }
  { params := [0]
    before := { blocks := if early then #[#[copy, len 1, go], #[out]] else #[#[copy, go], #[len 1, out]] }
    after := { blocks := #[#[copy, len by_, go], #[out]] } }

#guard basesOk (lengthOf false true 0) && basesOk (lengthOf false false 0) && basesOk (lengthOf true false 1)
#guard !basesOk (lengthOf true false 0)  -- the copy is marked: 0 may be none
#guard !basesOk (lengthOf false false 5)
#guard (match checkFn (lengthOf true false 0) with | .error m => m == "a header is read through a register that may be null" | .ok _ => false)

/-! ## Writes beside the frame (`framesOk`, a test) -/

/-- Enters a try at word k of a frame of n words, or stores at `imm` bytes behind word k. -/
def framed (n : Nat) (k imm : Int) (enter : Bool) : Fn :=
  let i : Ins := { op := "", dst := none, a := none, b := none, c := none, imm := 0, cond := .eq, size := 0, hdr := false, pos := (1, 0), sym := "", t := 0, e := 0, args := [] }
  let use := if enter then { i with op := "call", dst := some 1, sym := "rt_try_enter", args := [0] } else { i with op := "store", a := some 0, c := some 0, imm, size := 8 }
  { frameWords := n, before := { blocks := #[#[{ i with op := "frame", dst := some 0, imm := k }, use, { i with op := "ret" }]] } }

#guard framesOk (framed 22 0 0 true) && framesOk (framed 25 3 0 true) && framesOk (framed 4 1 16 false)
#guard !framesOk (framed 21 0 0 true)
#guard !framesOk (framed 4 1 24 false)
#guard !framesOk (framed 4 1 (-16) false)

end Zepto.Cases
