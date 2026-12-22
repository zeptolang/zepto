import Zepto.CheckX86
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
def ret (vs : List Term) : Exit := .ret none vs
/-- `float`: whether the result is one. -/
def call (f : String) (args : List Term := []) (d : Option Nat := none) (line : Nat := 0) (float := false) : Op :=
  .call (some f) args d { line, args := args.map fun _ => false, dst := d.map fun _ => float } []
/-- The same with floats only. -/
def fcall (f : String) (args : List Term) (d : Option Nat) : Op :=
  .call (some f) args d { args := args.map fun _ => true, dst := d.map fun _ => true } []
/-- What the word at address a is, in register 9. -/
def look (a : Nat) (d := 9) : Op := .set d (mem a)
def log (t : Term) (d : Option Nat := none) : Op := call "log" [t] d
def leave_ (o : Int) : Op := call "rt_try_leave" [frame o]
def enter_ (o : Int) (t h : Nat) (line : Nat := 0) : Exit := .enter (frame o) { line } t h

/-- Functions to call: `log v` writes v and gives how much was written, 1000 more as a float, `grow` changes the memory at 0x1000 and the
header there, `shrink` leaves no header there, `bad` fails with message 9 + its line, `kinds` writes how many floats it is called with, `collect`
and `badIndex` what the collector finds.
Entering a try changes the memory, too, takes the header at 0x2000 away, and fails in line 7 with the address of the frame. In the map 0x3000
a key k ≥ 8 stands at k. -/
def env : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun m k => if m = 0x3000 ∧ k.toNat ≥ 8 then k else 0)
  (float := (· + 1000)) fun w f args { line, args := floats, .. } finds => match f, args with
  | some "log", v :: _ => let out := w.out.push v.toInt; .ret (BitVec.ofNat 64 out.size) { w with out }
  | some "grow", _ => .ret 0 { w.store 8 0x1000 77 with heads := w.heads.insert 0x1000 88 }
  | some "shrink", _ => .ret 0 { w with heads := w.heads.erase 0x1000 }
  | some "kinds", _ => .ret 0 { w with out := w.out.push (floats.count true) }
  | some "collect", _ => .ret 0 { w with out := w.out ++ finds.map BitVec.toInt }
  | some "bad", _ => .thrown (BitVec.ofNat 64 (9 + line)) w
  | some "overflow", args => .thrown (BitVec.ofNat 64 (100 + line) + args.headD 0) w
  | some "badIndex", args => .thrown (BitVec.ofNat 64 (100 + line) + args.headD 0) { w with out := w.out ++ finds.map BitVec.toInt }
  | some "rt_try_enter", a => if line = 7 then .thrown (a.headD 0) w else .ret 0 { w.store 8 0x1000 78 with heads := (w.heads.insert 0x1000 89).erase 0x2000 }
  | _, _ => .ret 0 w

/-- What a program writes and gives back, begun at its last block with 1, 2, 3 ... in the registers; the words at 0x2000 and 0x1000 are headers. -/
def result (P : Prog) (x : Nat := 1) : Option (String × List Int × Array Int) :=
  let s : State env := ⟨fun r => BitVec.ofNat 64 (r + x), { heads := HashMap.ofList [(0x2000, 5), (0x1000, 6)] }, [], 0⟩
  match run P 1000 (begin_ P s) with
  | some (.ret _ vs w) => some ("ret", vs.map BitVec.toInt, Mem.out w)
  | some (.thrown v w) => some ("thrown", [v.toInt], Mem.out w)
  | some (.trap w) => some ("trap", [], Mem.out w)
  | some (.stopped w) => some ("stopped", [], Mem.out w)
  | some .fault => some ("fault", [], #[])
  | some .wrong => some ("wrong", [], #[])
  | none => none

def prog (bs : List (List Op × Exit)) (killed : List Nat := []) : Prog := { blocks := (bs.map fun (o, x) => ⟨o, x⟩).toArray, killed }
abbrev Claims := List (Nat × Cut)

def ok (S T : Prog) (cs : Claims) (start : List (Nat × Nat) := []) (heads : Option Heads := none) (pure := false) : Bool :=
  let all : Cuts := cs.foldl (fun a (j, c) => a.set! j (some c)) (Array.replicate T.blocks.size none)
  match accept S T all (T.blocks.size - 1) start heads pure true with | .ok _ => true | .error _ => false

/-- The pair is accepted, and both do the same. -/
def good (S T : Prog) (cs : Claims) : Bool := ok S T cs && result S == result T && (result S).isSome
/-- The pair is refused, and the two differ, although the source has no fault. -/
def bad (S T : Prog) (cs : Claims) (x : Nat := 1) (heads : Option Heads := none) (pure := false) : Bool :=
  !ok S T cs [] heads pure && result S x != result T x && (result S x).any (·.1 != "fault")

def same (l : List Nat) : List (Nat × Term) := l.map fun x => (x, r x)
/-- The claim that source and target stand at the beginning of block j, with the same registers `l`. -/
def at_ (j : Nat) (l : List Nat := []) (facts : List (Nat × Term) := []) (catches := false) (tries : List (Int × Nat) := []) : Nat × Cut :=
  (j, { at_ := (j, 0), rel := same l, facts, catches, tries })

/-! ## Right pairs -/

-- a loop that counts down from 3 and writes; the target keeps the counter in 7 and computes the product once
def loopS := prog [([log (.op2 .mul (r 1) (n 6)), .set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], ret [r 0]), ([.set 0 (n 3)], .jmp 0)]
def loopT (k : Nat) := prog [([log (r 8), .set 7 (.op2 .sub (r 7) (n 1))], .br (is .le (r 7) (n 0)) 1 0), ([], ret [r 7]),
  ([.set 7 (n 3), .set 8 (.op2 .mul (r 1) (n k))], .jmp 0)]
def loopCuts : Claims :=
  [at_ 2 [1], (0, { at_ := (0, 0), rel := [(7, r 0), (8, .op2 .mul (r 1) (n 6))] }), (1, { at_ := (1, 0), rel := [(7, r 0)] })]
#guard good loopS (loopT 6) loopCuts
#guard result loopS == some ("ret", [0], #[12, 12, 12])

-- an error inside a try is caught in both, with its message
def tryS := prog [([call "bad"], .trap), ([log (r excLoc)], ret [r 3]), ([.set 3 (frame 0)], .enter (r 3) {} 0 1)]
def tryT (o : Int) (line := 0) := prog [([call "bad"], .trap), ([log (r excLoc)], ret [frame o]), ([], enter_ o 0 1 line)]
def tryCuts : Claims := [at_ 2, at_ 1 [excLoc] [(3, frame 0)] true]
#guard good tryS (tryT 0) tryCuts
#guard result tryS == some ("ret", [0x9000], #[9])

-- a map: get and set of one key become one search
def mapS (v : Nat) := prog [([call "map_getOr" [n 0x3000, r 0, n 5] (some 1), call "map_set" [n 0x3000, r 0, n v], look 8], ret [r 1, r 9]), ([], .jmp 0)]
def mapT (t : Term → Term) (hit : List Op) (size := 8) := prog [([.set 5 (.find 0 (n 0x3000) (r 0))], .br (t (is .eq (r 5) (n 0))) 1 2),
  ([.set 6 (n 5), call "map_set" [n 0x3000, r 0, n 4]], .jmp 3), ([.set 6 (.load 0 8 (r 5)), .store size (r 5) (n 4)] ++ hit, .jmp 3),
  ([look 8], ret [r 6, r 9]), ([], .jmp 0)]
def mapCuts : Claims := [(4, { at_ := (1, 0), rel := same [0] }), at_ 0 [0]]
#guard good (mapS 4) (mapT id []) mapCuts
#guard ok (mapS 4) (mapT id []) mapCuts && result (mapS 4) 8 == result (mapT id []) 8 && result (mapS 4) 8 == some ("ret", [0, 4], #[])

-- the program asks the same question twice, the code once: on both ways the answer is known
def asked := is .lt (r 0) (n 5)
def twiceS := prog [([], ret [n 1]), ([], ret [n 2]), ([], .br asked 0 1), ([], .br asked 2 2)]
def onceT := prog [([], ret [n 1]), ([], ret [n 2]), ([], .trap), ([], .br asked 0 1)]
#guard good twiceS onceT [at_ 3 [0]] && result twiceS 9 == result onceT 9 && result twiceS != result twiceS 9

/-! ## Wrong pairs -/

/-- One block each, with the same registers 0 to 3 at the beginning. -/
def one (S T : List Op × Exit) (killed : List Nat := []) (x : Nat := 1) : Bool :=
  bad (prog [S]) (prog [T] killed) [at_ 0 [0, 1, 2, 3]] x

-- results; arguments, functions, places and order of calls
#guard one ([], ret [r 0]) ([], ret [r 1])
#guard one ([log (r 0)], ret []) ([log (r 1)], ret [])
#guard one ([call "log" [r 0]], ret []) ([call "bad" [r 0]], ret [])
#guard one ([call "bad" [] none 1], ret []) ([call "bad" [] none 2], ret [])
#guard one ([log (r 0), log (r 1)], ret []) ([log (r 1), log (r 0)], ret [])
#guard one ([log (r 0)], ret []) ([], ret [])
#guard one ([], ret []) ([], .trap)
-- the results of two calls are two values
#guard one ([log (r 0) (some 4), log (r 0) (some 5)], ret [r 4]) ([log (r 0) (some 4), log (r 0) (some 5)], ret [r 5])
-- size, address and value of a store
#guard one ([.store 8 (n 64) (n 300), look 64], ret [r 9]) ([.store 1 (n 64) (n 300), look 64], ret [r 9])
#guard one ([.store 8 (n 64) (n 3), look 64], ret [r 9]) ([.store 8 (n 72) (n 3), look 64], ret [r 9])
#guard one ([.store 8 (n 64) (n 3), look 64], ret [r 9]) ([.store 8 (n 64) (n 4), look 64], ret [r 9])
-- a load goes over a store, a call, the entry of a try; a header goes over a call (`hoist` once did that) and the entry of a try. (The source
-- reads the same before, too: that the target may not read there is another rule.)
#guard one ([.set 4 (mem 64), .store 8 (n 64) (n 3)], ret [r 4]) ([.store 8 (n 64) (n 3), .set 4 (mem 64)], ret [r 4])
def over (t : Term) := one ([.set 5 t, call "grow", .set 4 t], ret [r 4]) ([.set 4 t, call "grow"], ret [r 4])
#guard over (mem 0x1000) && over (.hdr 0 (n 0x1000))
def early (t : Term) (S : Bool) := prog [([.set 4 t], .jmp 2) , ([], ret []), ([leave_ 0], ret [r 4]), ([.set 4 t], enter_ 0 (if S then 0 else 2) 1)]
#guard bad (early (mem 0x1000) true) (early (mem 0x1000) false) [at_ 3, at_ 1 (catches := true)]
#guard bad (early (.hdr 0 (n 0x1000)) true) (early (.hdr 0 (n 0x1000)) false) [at_ 3, at_ 1 (catches := true)]
-- a register that calls do not keep: behind a call, behind the entry of a try, where an error is caught
#guard one ([.set 4 (n 7), log (r 0)], ret [r 4]) ([.set 4 (n 7), log (r 0)], ret [r 4]) [4]
def keeps (killed : List Nat) := prog [([log (r 4), leave_ 0], ret []), ([], ret []), ([.set 4 (n 7)], enter_ 0 0 1)] killed
#guard bad (keeps []) (keeps [4]) [at_ 2, at_ 1 (catches := true)]
def caught (S : Bool) (killed : List Nat) := prog [(if S then [.set 4 (n 7), call "bad"] else [call "bad"], .trap), ([], ret [r 4]), ([.set 4 (n 6)], enter_ 0 0 1)] killed
#guard bad (caught true []) (caught false []) [at_ 2, at_ 1 [4] (catches := true)]
def lost (killed : List Nat) := prog [([.set 4 (n 7), call "bad"], .trap), ([], ret [r 4]), ([.set 4 (n 6)], enter_ 0 0 1)] killed
#guard bad (lost []) (lost [4]) [at_ 2, at_ 1 [4] (catches := true)]
-- a register that nothing was written to
#guard one ([.set 4 (n 7)], ret [r 4]) ([], ret [r 4])

-- a check: its condition, function, place, arguments; that it is there; that it is not there twice
def check (c : Nat) (sym := "overflow") (line := 0) (args : List Term := []) : Op := .guard (is .uge (r 0) (n c)) sym args { line }
#guard one ([check 1], ret []) ([check 2], ret [])
#guard one ([check 1], ret []) ([check 1 "log"], ret [])
#guard one ([check 1 (line := 1)], ret []) ([check 1 (line := 2)], ret [])
#guard one ([check 1 (args := [r 0])], ret []) ([check 1 (args := [r 1])], ret [])
#guard one ([check 1], ret []) ([], ret [])
#guard one ([], ret []) ([check 1], ret [])
#guard ok (prog [([check 5, check 5], ret [])]) (prog [([check 5], ret [])]) [at_ 0 [0]]
#guard ok (prog [([check 5], ret [])]) (prog [([check 5, check 5], ret [])]) [at_ 0 [0]]
-- a check that fails ends only if its function does not return
def fails (sym : String) := prog [([.guard (n 1) sym [] {}, log (r 0)], ret [])]
#guard ok (fails "overflow") (prog [([call "overflow"], .trap)]) [at_ 0 [0]]
#guard !ok (fails "log") (prog [([call "log"], .trap)]) [at_ 0 [0]]
#guard !ok (prog [([call "log"], .trap)]) (fails "log") [at_ 0 [0]]
#guard ok (prog [([call "overflow"], ret [n 1])]) (prog [([call "overflow"], ret [n 2])]) [at_ 0]
#guard one ([log (r 0)], ret [n 1]) ([log (r 0)], ret [n 2])

-- a branch the other way round, on another question
def branch (c : Term) (a b : Nat) := prog [([], .br c 1 2), ([], ret [n a]), ([], ret [n b]), ([], .jmp 0)]
def branchCuts : Claims := [at_ 3 [0, 1], at_ 0 [0, 1], at_ 1, at_ 2]
#guard good (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .eq (r 0) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .ne (r 0) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (branch (is .eq (r 1) (n 1)) 10 20) branchCuts
#guard bad (branch (is .eq (r 0) (n 1)) 10 20) (prog [([], ret [n 20]), ([], .jmp 0)]) [at_ 1 [0]]
#guard bad (branch (is .eq (r 0) (n 2)) 10 20) (prog [([], ret [n 10]), ([], .jmp 0)]) [at_ 1 [0]]

-- the map: a hit or a miss that is not known, another slot, another value, another size
#guard bad (mapS 4) (mapT (fun t => .op2 .xor t (n 1)) []) mapCuts
#guard bad (mapS 4) (mapT (fun t => .op2 .xor t (n 1)) []) mapCuts 8
def setS := prog [([call "map_set" [n 0x3000, r 0, n 300], look 8 9, look 16 10], ret [r 9, r 10])]
def setT (known : Bool) (a v : Term) (size := 8) (search := r 0) := prog [([.store size a v, look 8 9, look 16 10], ret [r 9, r 10]), ([call "map_set" [n 0x3000, r 0, n 300], look 8 9, look 16 10], ret [r 9, r 10]),
  ([.set 5 (.find 0 (n 0x3000) search)], if known then .br (is .eq (r 5) (n 0)) 1 0 else .jmp 0)]
#guard ok setS (setT true (r 5) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })]
#guard bad setS (setT false (r 5) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })]
#guard bad setS (setT true (n 16) (n 300)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard bad setS (setT true (r 5) (n 4)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard bad setS (setT true (r 5) (n 300) (size := 1)) [(2, { at_ := (0, 0), rel := same [0] })] 8
#guard one ([call "map_at" [n 0x3000, r 0] (some 4)], ret [r 4]) ([.set 4 (.load 0 8 (.find 0 (n 0x3000) (r 0)))], ret [r 4])
#guard one ([call "map_getOr" [n 0x3000, r 0, n 5] (some 4)], ret [r 4]) ([.set 4 (.load 0 8 (.find 0 (n 0x3000) (r 0)))], ret [r 4])
#guard one ([call "map_getOr" [n 0x3000, r 0, n 5] (some 4)], ret [r 4]) ([.set 4 (n 5)], ret [r 4]) [] 8
-- behind the store of a fused update a load finds the new value
#guard bad (prog [([.set 4 (mem 8), call "map_set" [n 0x3000, r 0, n 300]], ret [r 4])])
  (prog [([.store 8 (r 5) (n 300), .set 4 (mem 8)], ret [r 4]), ([.set 4 (mem 8), call "map_set" [n 0x3000, r 0, n 300]], ret [r 4]),
    ([.set 5 (.find 0 (n 0x3000) (r 0))], .br (is .eq (r 5) (n 0)) 1 0)]) [(2, { at_ := (0, 0), rel := same [0] })] 8

-- the functions of the maps are meant only if they are called with words, not with floats
def searched (miss hit : List Op × Exit) := prog [miss, hit, ([.set 5 (.find 0 (n 0x3000) (r 0))], .br (is .eq (r 5) (n 0)) 0 1)]
def searchCuts : Claims := [(2, { at_ := (0, 0), rel := same [0] })]
def getOr (c : String → List Term → Option Nat → Op) := c "map_getOr" [n 0x3000, r 0, n 5] (some 4)
def mapAt (c : String → List Term → Option Nat → Op) := c "map_at" [n 0x3000, r 0] (some 4)
def ints (f : String) (args : List Term) (d : Option Nat) : Op := call f args d
#guard [1, 8].all fun x => ok (prog [([getOr ints], ret [r 4])]) (searched ([], ret [n 5]) ([], ret [.load 0 8 (r 5)])) searchCuts &&
  bad (prog [([getOr fcall], ret [r 4])]) (searched ([], ret [n 5]) ([], ret [.load 0 8 (r 5)])) searchCuts x
#guard ok (prog [([mapAt ints], ret [r 4])]) (searched ([mapAt ints], ret [r 4]) ([], ret [.load 0 8 (r 5)])) searchCuts
#guard bad (prog [([mapAt fcall], ret [r 4])]) (searched ([mapAt fcall], ret [r 4]) ([], ret [.load 0 8 (r 5)])) searchCuts 8
def setF := prog [([fcall "map_set" [n 0x3000, r 0, n 300] none, look 8 9], ret [r 9])]
#guard bad setF (searched ([fcall "map_set" [n 0x3000, r 0, n 300] none, look 8 9], ret [r 9]) ([.store 8 (r 5) (n 300), look 8 9], ret [r 9])) searchCuts 8
-- `map_at` without the key does not come back
#guard ok (prog [([mapAt ints], ret [n 1])]) (searched ([mapAt ints], ret [n 2]) ([], ret [n 1])) searchCuts
#guard bad (prog [([mapAt ints], ret [n 1])]) (searched ([mapAt ints], ret [n 2]) ([mapAt ints], ret [n 2])) searchCuts 8
#guard one ([mapAt ints], ret [n 1]) ([mapAt ints], ret [n 2]) [] 8
#guard bad (prog [([mapAt fcall], ret [n 1])]) (searched ([mapAt fcall], ret [n 2]) ([mapAt fcall], ret [n 1])) searchCuts

-- claims that are not so when a block is reached: about a location of the target, about a register of the source, about a try, about a
-- place that the source is not at; a block that is no cut point is walked through, so a circle without one is refused
#guard bad loopS (loopT 5) loopCuts
def countS := prog [([.set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], ret [r 0]), ([.set 0 (n 3)], .jmp 0)]
def countT := prog [([.set 0 (.op2 .sub (r 0) (n 1))], .br (is .gt (r 0) (n 0)) 0 1), ([], ret [n 3]), ([.set 0 (n 3)], .jmp 0)]
#guard bad countS countT [at_ 2, at_ 0 [0], at_ 1 [0] [(0, n 3)]]
#guard bad (prog [([log (r 0)], .jmp 1), ([], ret []), ([], .jmp 0)]) (prog [([], .jmp 1), ([], ret []), ([], .jmp 0)]) [at_ 2 [0], at_ 0 [0], at_ 1]
#guard bad (prog [([log (r 0)], ret []), ([], .jmp 0)]) (prog [([], .jmp 0), ([], .jmp 0)]) [at_ 1 [0], at_ 0 [0]]
def turn := prog [([], .jmp 0), ([], .jmp 0)]
#guard ok turn turn [at_ 1, at_ 0]
#guard !ok turn turn [at_ 1]

-- tries: another frame, another place, another block that catches, a try that was not left, one that is not active, twice the same frame
def enters (o : Int) (line : Nat) := prog [([call "bad"], .trap), ([], ret []), ([], enter_ o 0 1 line)]
#guard good (enters 0 7) (enters 0 7) [at_ 2, at_ 1 (catches := true)]
#guard bad (enters 0 7) (enters 8 7) [at_ 2, at_ 1 (catches := true)]
#guard bad (enters 0 7) (enters 0 8) [at_ 2, at_ 1 (catches := true)]
def second (h : Nat) := prog [([call "bad"], .trap), ([], ret [n 1]), ([], ret [n 2]), ([], enter_ 0 0 h)]
#guard bad (second 1) (second 2) [at_ 3, at_ 1 (catches := true), at_ 2 (catches := true)]
def leaves (o : Int) (x : Exit) (o' : Int := 0) := prog [([leave_ o], x), ([], ret [n 4]), ([], enter_ o' 0 1)]
#guard good (leaves 0 (ret [n 3])) (leaves 0 (ret [n 3])) [at_ 2, at_ 1 (catches := true)]
#guard result (leaves 8 (ret [n 3])) == some ("wrong", [], #[]) && !ok (leaves 8 (ret [n 3])) (leaves 8 (ret [n 3])) [at_ 2, at_ 1 (catches := true)]
def stays := prog [([], ret [n 3]), ([], ret [n 4]), ([], enter_ 0 0 1)]
#guard result stays == some ("wrong", [], #[]) && !ok stays stays [at_ 2, at_ 1 (catches := true)]
def nested (o : Int) := prog [([call "bad"], .trap), ([leave_ 0], ret []), ([], ret []), ([], enter_ o 0 1), ([], enter_ 0 3 2)]
#guard ok (nested 64) (nested 64) [at_ 4, at_ 2 (catches := true), (1, { at_ := (1, 0), catches := true, tries := [(0, 2)] })]
#guard !ok (nested 0) (nested 0) [at_ 4, at_ 2 (catches := true), (1, { at_ := (1, 0), catches := true, tries := [(0, 2)] })]
-- a try that is active is not entered again, and no two that are active have one block that catches
#guard result (nested 0) == some ("wrong", [], #[])
def sameCatch := prog [([leave_ 64, leave_ 0], ret []), ([], ret []), ([], enter_ 64 0 1), ([], enter_ 0 2 1)]
#guard result sameCatch == some ("wrong", [], #[]) && !ok sameCatch sameCatch [at_ 3, (1, { at_ := (1, 0), catches := true })]
def sameCatch' := prog [([], .trap), ([], ret []), ([], enter_ 64 0 1), ([], enter_ 0 2 1)]
#guard result sameCatch' == some ("wrong", [], #[]) && !ok sameCatch' sameCatch' [at_ 3, (1, { at_ := (1, 0), catches := true })]
-- two blocks of the target that catch for one of the source
#guard !ok sameCatch (prog [([leave_ 64, leave_ 0], ret []), ([], ret []), ([], enter_ 64 0 3), ([], ret []), ([], enter_ 0 2 1)])
  [(4, { at_ := (3, 0) }), at_ 1 (catches := true), (3, { at_ := (1, 0), catches := true })]
-- an error behind the try is not caught there
def after (S : Bool) := prog [([leave_ 0, call "bad"], ret [n 1]), ([], ret [n 2]), ([], enter_ 0 0 1), ([], if S then .jmp 2 else ret [n 2])]
#guard bad (after true) (after false) [at_ 3]
-- block 1 is reached with the try and claims to be without it: the error there would leave the function
def outside (S : Bool) := prog [([leave_ 0, call "bad"], ret []), ([], ret [n 4]), ([], if S then .jmp 3 else .jmp 3), ([call "bad"], .trap), ([], enter_ 0 2 1)]
#guard !ok (outside true) (outside false) [at_ 4, at_ 1 (catches := true), at_ 3]
-- a message is never null, but only where an error was caught
def message (S : Bool) := prog [([], .br (is .eq (r excLoc) (n 0)) 1 2), ([], ret [n (if S then 10 else 11)]), ([], ret [n 20]), ([.set excLoc (n 0)], .jmp 0)]
#guard bad (message true) (message false) [at_ 3, at_ 0 [excLoc] (catches := true), at_ 2]
#guard ok (prog [([call "bad"], .trap), ([], .br (is .eq (r excLoc) (n 0)) 2 3), ([], ret [n 1]), ([], ret [n 2]), ([], enter_ 0 0 1)])
  (prog [([call "bad"], .trap), ([], ret [n 2]), ([], enter_ 0 0 1)]) [(2, { at_ := (4, 0) }), at_ 1 [excLoc] (catches := true)]
-- a store throws nothing, everything else may
def throws (o : Op) := !ok (prog [([o, .set 9 (n 6), leave_ 0], ret []), ([], ret [r 9]), ([.set 9 (n 5)], enter_ 0 0 1)])
  (prog [([o, leave_ 0], ret []), ([], ret [n 6]), ([], enter_ 0 0 1)]) [at_ 2, at_ 1 [] [(9, n 6)] true]
#guard throws (log (n 0)) && throws (check 1) && !throws (.store 8 (n 64) (n 0))

/-! ## What the target reads -/

-- it reads at null, or through what is no header, and the source does not; the source read it, but before a call that changed what is there
#guard one ([], ret []) ([look 0], ret [])
#guard one ([look 64], ret []) ([look 0], ret [])
#guard one ([.set 9 (.hdr 0 (n 0x1000))], ret []) ([.set 9 (.hdr 0 (n 0x1008))], ret [])
#guard one ([.set 9 (mem 0x1008)], ret []) ([.set 9 (.hdr 0 (n 0x1008))], ret [])
def twice (between : List Op) := prog [([.set 4 (.hdr 0 (n 0x1000))] ++ between, ret [r 4])]
def again (between : List Op) := prog [([.set 4 (.hdr 0 (n 0x1000))] ++ between ++ [.set 5 (.hdr 0 (n 0x1000))], ret [r 4])]
#guard good (twice [.store 8 (n 64) (n 1)]) (again [.store 8 (n 64) (n 1)]) [at_ 0]
#guard bad (twice [call "shrink"]) (again [call "shrink"]) [at_ 0]
def tried (S : Bool) := prog [((if S then [] else [.set 5 (.hdr 0 (n 0x2000))]) ++ [leave_ 0], ret []), ([], ret []), ([.set 4 (.hdr 0 (n 0x2000))], enter_ 0 0 1)]
#guard bad (tried true) (tried false) [at_ 2, at_ 1 (catches := true)]
-- the value of a key that was found
#guard one ([.set 4 (.find 0 (n 0x3000) (r 0))], ret []) ([.set 4 (.find 0 (n 0x3000) (r 0)), .set 5 (.load 0 8 (r 4))], ret [])

/-- A loop that reads the header at register `by_` as often as register 1 says, first by a copy; the target reads it before the loop. -/
def lengths (copy : List Op) (by_ : Nat) := prog [([], .br (is .gt (r 1) (n 0)) 1 2), (copy ++ [.set 4 (.hdr 0 (r by_)), .set 3 (.op2 .add (r 3) (r 4)), .set 1 (.op2 .sub (r 1) (n 1))], .jmp 0),
  ([], ret [r 3]), ([], .jmp 0)]
def once := prog [([], .br (is .gt (r 1) (n 0)) 1 2), ([.set 3 (.op2 .add (r 3) (r 5)), .set 1 (.op2 .sub (r 1) (n 1))], .jmp 0), ([], ret [r 3]), ([.set 5 (.hdr 0 (r 0))], .jmp 0)]
def lengthCuts : Claims := [at_ 3 [0, 1, 3], (0, { at_ := (0, 0), rel := same [0, 1, 3] ++ [(5, .hdr 0 (r 0))] })]
/-- With what the search for headers finds, or with `heads`. -/
def early_ (copy : List Op) (by_ : Nat := 0) (heads : Prog → Heads := headsOf) : Bool :=
  ok (lengths copy by_) once lengthCuts [] (some (heads (lengths copy by_)))
#guard early_ [] && early_ [.set 2 (r 0)] 2
#guard !early_ [.set 2 (.op1 .known (r 0))] 2                 -- the translator says that it is a list only from here on
#guard !early_ [.set 0 (n 0x1000)] && !early_ [] 7
#guard !ok (lengths [] 0) once lengthCuts                     -- a step that may not read headers earlier
-- where a header is, a load of another size is no load of the header
def once1 := { once with blocks := once.blocks.set! 3 ⟨[.set 5 (.hdr 0 (r 0)), .set 6 (.load 0 1 (r 0))], .jmp 0⟩ }
#guard !ok (lengths [] 0) once1 lengthCuts [] (some (headsOf (lengths [] 0)))
-- the target reads headers before the loop, and nobody uses them: the one that the source reads in the loop, another one, one by a register that
-- gets its value in the loop
def early1 (copy : List Op) (by_ : Nat) : Bool :=
  let S := lengths copy 0
  ok S { S with blocks := S.blocks.set! 3 ⟨[.set 5 (.hdr 0 (r by_))], .jmp 0⟩ } [at_ 3 [0, 1, 3], at_ 0 [0, 1, 3]] [] (some (headsOf S))
#guard early1 [] 0 && !early1 [] 1 && !early1 [.set 0 (n 0x1000)] 0
-- not behind a branch that asks whether there is a list at all
def optional (by_ : Nat) (S : Bool) := prog [([], .br (is .ne (r by_) (n 0)) 1 2), (if S then [.set 5 (.hdr 0 (r 0))] else [], ret [r 5]), ([], ret [n 0]),
  (if S then [] else [.set 5 (.hdr 0 (r 0))], .jmp 0)]
def optionalOk (by_ : Nat) (test : Prog → Prog → Claims → Nat → Option Heads → Bool) : Bool :=
  test (optional by_ true) (optional by_ false) [at_ 3 [0, 1], (0, { at_ := (0, 0), rel := same [0, 1] ++ [(5, .hdr 0 (r 0))] })] 0 (some (headsOf (optional by_ true)))
#guard optionalOk 1 fun S T cs _ heads => ok S T cs [] heads
#guard optionalOk 0 fun S T cs x heads => bad S T cs x heads
-- nor behind a branch to which the text knows the answer, nor where only an error leads: the program does not need the list there, so the collector
-- may have freed it
def known_ (v : Term) (S : Bool) := let r5 := Op.set 5 (.hdr 0 (r 0))
  prog [(if S then [r5] else [], ret [r 5]), ([], ret [n 0]), (if S then [.set 2 v] else [.set 2 v, r5], .br (is .ne (r 2) (n 0)) 0 1)]
def knownOk (v : Term) : Bool :=
  ok (known_ v true) (known_ v false) [at_ 2 [0, 1]] [] (some #[[(r 0, 0)], [], [(r 0, 1)]])
#guard knownOk (r 1) && !knownOk (n 0)
def onError (S : Bool) := let r5 := Op.set 5 (.hdr 0 (r 0))
  prog [([leave_ 0], ret []), (if S then [r5] else [], ret []), (if S then [] else [r5], enter_ 0 0 1)]
#guard !ok (onError true) (onError false) [at_ 2 [0], at_ 1 (catches := true)] [] (some #[[], [(r 0, 0)], [(r 0, 1)]])
-- claims that are not so: nothing is read, another register is; a circle that never comes to the load
#guard !early_ [] 0 fun _ => #[[(r 7, 9)], [(r 0, 0)], [], [(r 0, 10)]]
#guard early_ [] 0 fun _ => #[[(r 0, 1)], [(r 0, 0)], [], [(r 0, 2)]]
#guard !early_ [.set 4 (n 1)] 7 fun _ => #[[(r 0, 1)], [(r 0, 0)], [], [(r 0, 2)]]
def circle := prog [([], .jmp 0), ([], .jmp 0)]
#guard !ok circle (prog [([], .jmp 0), ([.set 5 (.hdr 0 (r 0))], .jmp 0)]) [at_ 1 [0], at_ 0] [] (some #[[(r 0, 0)], [(r 0, 1)]])
#guard !ok circle (prog [([], .jmp 0), ([.set 5 (.hdr 0 (r 0))], .jmp 0)]) [at_ 1 [0], at_ 0] [] (some #[[(r 0, 1)], [(r 0, 2)]])
#guard result circle == none && result (prog [([], .jmp 0), ([.set 5 (.hdr 0 (r 0))], .jmp 0)]) == some ("fault", [], #[])

/-! ## Floats and ints, places that hold anything, the end of the code -/

-- a result in the register for floats; an argument there; what a call left there
#guard !ok (prog [([], .ret (some true) [r 0])]) (prog [([], .ret (some false) [r 0])]) [at_ 0 [0]]
def kinds (float : Bool) : Op := .call (some "kinds") [r 0] none { args := [float] } []
#guard one ([kinds true], ret []) ([kinds false], ret [])
#guard one ([log (r 0) (some 4)], ret [r 4]) ([call "log" [r 0] (some 4) (float := true)], ret [r 4])
-- a result that the target does not take; one that it takes from a call that says nothing of it
#guard ok (prog [([log (r 0) (some 4)], ret [])]) (prog [([log (r 0)], ret [])]) [at_ 0 [0]]
#guard !ok (prog [([call "log" [r 0] (some 4) (float := true)], ret [r 4])]) (prog [([.call (some "log") [r 0] (some 4) { args := [false] } []], ret [r 4])]) [at_ 0 [0]]
#guard one ([.set 4 (n 7)], ret [r 4]) ([.set 4 (n 7), .any 4], ret [r 4])
#guard result (prog [([], .nowhere)]) == some ("wrong", [], #[]) && !ok (prog [([], .nowhere)]) (prog [([], .nowhere)]) [at_ 0]
#guard one ([], ret []) ([], .nowhere)

/-! ## What the collector finds -/

def collect (seen : List Nat) : Op := .call (some "collect") [] none {} seen
#guard good (prog [([collect [0]], ret [])]) (prog [([.set 7 (r 0), collect [7]], ret [])]) [at_ 0 [0]]
#guard one ([collect [0]], ret []) ([collect [1]], ret [])
#guard one ([collect [0]], ret []) ([collect []], ret [])
-- the value is there, but not as it is
#guard one ([.set 4 (.op2 .add (r 0) (n 8)), collect [4]], ret []) ([collect [0]], ret [])
-- what the block that catches needs, too: at a call and at the entry of the try
def caughtBy (l : List Nat) : Prog := { prog [([collect [], leave_ 0], ret []), ([], ret [r 0]), ([], enter_ 0 0 1)] with wanted := #[[], l, []] }
#guard good (caughtBy [0]) (caughtBy [0]) [at_ 2 [0, 1], at_ 1 [0] (catches := true)]
#guard result (caughtBy [0]) == some ("ret", [], #[1])
#guard bad (caughtBy [0]) (caughtBy [1]) [at_ 2 [0, 1], at_ 1 [0] (catches := true)]
#guard bad (caughtBy [0]) (caughtBy []) [at_ 2 [0, 1], at_ 1 [0] (catches := true)]
def checkedIn (l : List Nat) : Prog := { prog [([check 1 "badIndex"], .trap), ([], ret [r 0]), ([], enter_ 0 0 1)] with wanted := #[[], l, []] }
#guard good (checkedIn [0]) (checkedIn [0]) [at_ 2 [0, 1], at_ 1 [0] (catches := true)]
#guard bad (checkedIn [0]) (checkedIn [1]) [at_ 2 [0, 1], at_ 1 [0] (catches := true)]

-- `Shown`: every register that is needed behind a call is named there: one that the block still reads, one of the exit, one of a block that follows,
-- one that is read in the next round of a loop, one of a block that catches
def names (P : Prog) (params : List Nat := []) (float : Nat → Bool := fun _ => false) (callers : List Nat := []) : Bool :=
  let (needs, caught) := needsOf P
  shownOk P params float callers needs caught (constantsOf P params)
def use (r : Nat) : Op := .store 8 (n 64) (.reg r)
def before (l : List Nat) (x : Exit) : List Op × Exit := ([collect l, use 3, look 8 4, use 4], x)
#guard names (prog [before [3, 5] (ret [r 5])]) && !names (prog [before [5] (ret [r 5])]) && !names (prog [before [3] (ret [r 5])])
#guard names (prog [([collect [6, 7], collect [6]], ret [r 6])]) && !names (prog [([collect [7], collect [6]], ret [r 6])]) && !names (prog [([collect [6], collect [7]], ret [r 6])])
#guard names (prog [before [5] (ret [r 5])]) (float := (· == 3)) && !names (prog [before [5] (ret [r 5])]) (float := (· == 5))
#guard names (prog [([], ret [r 6]), before [3, 6] (.jmp 0)]) && !names (prog [([], ret [r 6]), before [3] (.jmp 0)])
#guard names (prog [([use 7, collect [7, 1]], .br (r 1) 0 1), ([], ret [])]) && !names (prog [([use 7, collect [1]], .br (r 1) 0 1), ([], ret [])])
#guard names (caughtBy [0]) && !names (caughtBy [1]) && names (caughtBy [1]) (float := (· == 0))
-- one that goes into another value which is needed, also over two steps; not one whose value nothing needs; but always the address of a load
def into (l : List Nat) (e : Term) (x : Exit) := prog [([collect l, .set 4 e, .set 5 (r 4)], x)]
#guard names (into [0] (.op2 .add (r 0) (n 8)) (ret [r 5])) && !names (into [] (.op2 .add (r 0) (n 8)) (ret [r 5])) && names (into [] (.op2 .add (r 0) (n 8)) (ret []))
#guard names (into [0] (.load 0 8 (r 0)) (ret [])) && !names (into [] (.load 0 8 (r 0)) (ret []))
-- one that goes into a value which only a block needs that catches errors
def saves (l : List Nat) : Prog := { prog [([collect l, .set 4 (r 0), log (n 1), leave_ 0], ret []), ([], ret [r 4]), ([], enter_ 0 0 1)] with wanted := #[[], [4], []] }
#guard names (saves [0]) && !names (saves [])
-- not what a branch leaves out whose question the text answers
def answered (l : List Nat) (o : List Op) (c : Cond) := prog [([], ret [r 6]), ([], ret []), ([collect l], .jmp 3), (o, .br (is c (r 8) (n 0)) 0 1), ([], .jmp 2)]
#guard names (answered [] [.set 7 (n 0), .set 8 (r 7)] .ne) && !names (answered [] [.set 7 (n 0), .set 8 (r 7)] .eq) && names (answered [6] [.set 7 (n 0), .set 8 (r 7)] .eq)
#guard !names (answered [] [.set 8 (n 0), log (n 1) (some 8)] .ne) && !names (answered [] [.set 7 (n 0), .set 8 (r 7), .set 8 (mem 8)] .ne)
#guard !names (answered [] [.set 7 (n 0), .set 8 (r 7)] .le) && names (answered [] [.set 8 (r excLoc)] .eq) && !names (answered [] [.set 8 (r excLoc)] .ne) && !names (answered [] [.set 8 (r excLoc)] .lt)
-- not a constant, or a copy of one: but nothing that also gets something else, or that the caller gives
def constants (o : List Op) : Prog := prog [(o ++ [collect [], use 7], ret [])]
#guard names (constants [.set 7 (n 5)]) && names (constants [.set 7 (.sym "d" 0)]) && names (constants [.set 6 (n 5), .set 7 (r 6)])
#guard !names (constants [.set 7 (n 5)]) (params := [7]) && !names (constants [.set 7 (r 6)]) && !names (constants [.set 7 (n 5), .set 7 (mem 8)])
#guard !names (constants [.set 7 (n 5), .any 7]) && !names (constants [.set 7 (n 5), log (n 1) (some 7)]) && !names (constants [.set 7 (.op2 .add (n 5) (n 6))])
#guard !names (constants [.set 6 (mem 8), .set 7 (r 6)])
-- what is claimed to be one is looked at
def claimed (o : List Op) (params : List Nat := []) (c : List Nat := [7]) : Bool :=
  let (needs, caught) := needsOf (constants o)
  shownOk (constants o) params (fun _ => false) [] needs caught (HashSet.ofList c)
#guard claimed [.set 7 (n 5)] && !claimed [.set 7 (n 5)] (params := [7]) && !claimed [.set 7 (n 5)] (c := [7, keptReg 19])
#guard claimed [.set 6 (n 5), .set 7 (r 6)] (c := [6, 7]) && !claimed [.set 6 (mem 8), .set 7 (r 6)] && !claimed [.set 7 (mem 8)] && !claimed [.any 7]
-- always what the caller has in the registers where the collector looks, at a call and where errors arrive
#guard names (prog [([collect [keptReg 19]], ret [])]) (callers := [keptReg 19]) && !names (prog [([collect []], ret [])]) (callers := [keptReg 19])
def caughtBy' (l l' : List Nat) : Prog := { prog [([collect l], ret []), ([], ret []), ([], enter_ 0 0 1)] with wanted := #[[], l', []] }
#guard names (caughtBy' [keptReg 19] [keptReg 19]) (callers := [keptReg 19]) && !names (caughtBy' [keptReg 19] []) (callers := [keptReg 19])
-- a result is no value that the call must find; behind `map_at` nothing is needed, for keys and values of one word
#guard names (prog [([call "log" [r 0] (some 4)], ret [r 4])]) && names (prog [([call "map_at" [n 0x3000, r 0] (some 4)], ret [r 5])])
#guard !names (prog [([fcall "map_at" [n 0x3000, r 0] (some 4)], ret [r 5])]) && !names (prog [([call "log" [n 0x3000, r 0] (some 4)], ret [r 5])])
-- the claims about the beginnings of the blocks are no way round the test
#guard !shownOk (prog [([], ret [r 6]), ([collect []], .jmp 0)]) [] (fun _ => false) [] (Array.replicate 2 {}) {} {}
#guard !shownOk (saves []) [] (fun _ => false) [] #[{}, HashSet.ofList [4], HashSet.ofList [4]] {} {}
-- where a new program keeps the message of an error is no place to look before there is one
#guard names { caughtBy' [] [] with blocks := #[⟨[collect [], leave_ 0], ret []⟩, ⟨[.set 5 (r excLoc)], ret [r 5]⟩, ⟨[], enter_ 0 0 1⟩] }

-- `Rooted`: the lists of the machine code name words of the frame and registers that calls keep; where errors arrive, words of the frame only, and what
-- the `rt_try_enter` before which the block stands has kept of these registers in it
def roots (l w : List Nat) (sets : List Op := [.set (snapLoc 2 19) (r 19)]) (killed : List Nat := []) : Bool :=
  Rooted { prog [([collect l], ret []), ([], ret []), (sets, enter_ 0 0 1)] killed with wanted := #[[], w, []] } armRoots
#guard roots [19, 28, slotLoc 0, slotLoc 500] [slotLoc 3, snapLoc 2 19] && !roots [] [20]
#guard !roots [0] [] && !roots [29] [] && !roots [40] [] && !roots [inLoc 0] [] && !roots [snapLoc 2 19] [] && !roots [excLoc] []
#guard !roots [] [0] && !roots [] [inLoc 0] && !roots [] [snapLoc 3 19] && !roots [] [excLoc]
#guard !roots [] [snapLoc 2 19] [.set (snapLoc 2 19) (r 40)] && !roots [] [snapLoc 2 19] [.any (snapLoc 2 19)] && !roots [] [5] [.set 5 (r 19)]
-- not the words for the arguments of calls, which belong to the function that is called
#guard !roots [slotLoc 0] [] (killed := [slotLoc 0]) && !roots [] [slotLoc 0] (killed := [slotLoc 0]) && roots [slotLoc 1] [slotLoc 1] (killed := [slotLoc 0])

/-! ## The claims at the start -/

-- a parameter that is not where the convention puts it; two names for one register; a name and a value; a value that a register need not have; another
-- place than the beginning; an active try; a message; a source whose registers calls change
#guard !ok (prog [([], ret [r 0])]) (prog [([], ret [r 1])]) [(0, { at_ := (0, 0), rel := [(1, r 0)] })] [(0, 0)]
#guard bad (prog [([], ret [r 0])]) (prog [([], ret [r 1])]) [(0, { at_ := (0, 0), rel := [(0, r 0), (1, r 0)] })]
#guard bad (prog [([], ret [r 0])]) (prog [([], ret [r 1])]) [at_ 0 [0, 1] [(0, r 1)]]
#guard bad (prog [([], ret [r 0])]) (prog [([], ret [n 5])]) [at_ 0 [0] [(0, n 5)]]
#guard bad (prog [([], ret [n 5])]) (prog [([], ret [r 0])]) [(0, { at_ := (0, 0), rel := [(0, n 5)] })]
#guard bad (prog [([], ret [n 1]), ([], ret [n 2])]) (prog [([], ret [n 1])]) [at_ 0]
#guard bad (prog [([], .br (is .eq (r excLoc) (n 0)) 1 2), ([], ret [n 1]), ([], ret [n 2]), ([], .jmp 0)]) (prog [([], ret [n 2])])
  [(0, { at_ := (3, 0), catches := true })] (2 ^ 64 - excLoc)
def inTry := prog [([], ret [n 4]), ([leave_ 0], ret [])]
#guard result inTry == some ("wrong", [], #[]) && !ok inTry inTry [at_ 1 (tries := [(0, 0)]), at_ 0 (catches := true)]
#guard bad (prog [([.set 4 (n 7), log (r 0)], ret [r 4])] [4]) (prog [([.set 4 (n 7), log (r 0)], ret [r 4])]) [at_ 0 [0]]

-- a register that is read before it is written: it has the value of one place; what a place does not hold is no value for it
#guard ok (prog [([], ret [r 0, r 7])]) (prog [([], ret [r 0, r 0])]) [at_ 0 [0] [(7, r 0)]] [(0, 0)]
#guard !ok (prog [([], ret [r 0, r 7])]) (prog [([], ret [r 0, .op2 .add (r 0) (n 1)])]) [at_ 0 [0] [(7, .op2 .add (r 0) (n 1))]] [(0, 0)]

/-! ## Calls that only compute -/

def finds := prog [([call "map_find" [n 0x3000, r 0] (some 4), fcall "fma" [r 4, r 1, r 2] (some 5)], ret [r 5])]
#guard ok finds finds.pure [at_ 0 [0, 1, 2]] (pure := true) && !ok finds finds.pure [at_ 0 [0, 1, 2]] && result finds == result finds.pure
-- with other kinds of arguments they are other functions
#guard bad (prog [([fcall "map_find" [n 0x3000, r 0] (some 4)], ret [r 4])]) (prog [([.set 4 (.find 0 (n 0x3000) (r 0))], ret [r 4])]) [at_ 0 [0]] (pure := true)
#guard bad (prog [([call "fma" [r 0, r 1, r 2] (some 5)], ret [r 5])]) (prog [([.set 5 (.op3 .fmadd (r 0) (r 1) (r 2))], ret [r 5])]) [at_ 0 [0, 1, 2]] (pure := true)
def step (S T : Prog) (rel := same [0, 1, 2]) : Bool := (checkStep S {} T (fun _ => false) none fun w => .ok #[some { at_ := (w.S.blocks.size - 1, 0), rel }]).toBool
#guard step finds finds
#guard !step finds { finds with killed := [1] }
#guard !step (prog [([], ret [r 0])]) (prog [([], ret [r 3])]) && !step (prog [([], ret [r 0])]) (prog [([], ret [r 3])]) [(3, r 0)]

-- the lists of the target name the same values as those of the source, in registers that have them there
def finds' (T : List Op) (float : Nat → Bool := fun _ => false) : Option (List (List Nat)) :=
  match checkStep (prog [([collect [], use 3], ret [])]) { calls := #[[[3]]] } (prog [(T, ret [])]) float none fun w => .ok #[some { at_ := (w.S.blocks.size - 1, 0), rel := same [3] }] with
  | .ok l => l.calls[0]?
  | .error _ => none
#guard finds' [collect [], use 3] == some [[3]] && finds' [.set 7 (r 3), collect [], use 7] == some [[7]]
#guard finds' [.set 7 (.op2 .add (r 3) (n 8)), collect [], .store 8 (n 64) (.op2 .sub (r 7) (n 8))] == none
#guard finds' [.set 7 (r 3), collect [], use 7] (· == 7) == none

/-! ## The two readings of the instructions: `bridge` -/

def plain (o : List Op) (x : Exit) (killed : List Nat := []) := prog [(o, x)] killed
#guard bridge (plain [.set 3 (.hdr 0 (r 1)), .set 4 (.op1 .known (r 1))] (ret [r 3]))
  (plain [.set 3 (.load 0 8 (r 1)), .set 4 (r 1)] (ret [r 3, r 50])) [50]
/-- Refused, and the target gives back something else than the source and the kept register 50. -/
def differ (P Q : Prog) (kept : List Nat := [50]) : Bool :=
  let more (l : List Int) := l ++ kept.map fun k => Int.ofNat (k + 1)
  !bridge P Q kept && (result P).map (fun (s, vs, o) => (s, if s == "ret" then more vs else vs, o)) != result Q
#guard differ (plain [.set 50 (n 1)] (ret [])) (plain [.set 50 (n 1)] (ret [r 50]))
#guard differ (plain [.set 3 (n 1)] (ret [r 3])) (plain [.set 3 (n 2)] (ret [r 3, r 50]))
#guard differ (plain [.set 3 (.hdr 0 (n 0x2000)), .store 8 (n 64) (n 9)] (ret [r 3])) (plain [.store 8 (n 64) (n 9), .set 3 (mem 64)] (ret [r 3, r 50]))
#guard differ (plain [.set 3 (.hdr 0 (n 0x2000))] (ret [r 3])) (plain [.set 4 (.load 0 8 (n 64))] (ret [r 3, r 50]))
#guard !bridge (plain [.set 3 (.hdr 0 (r 1))] (ret [r 3])) (plain [.set 3 (.load 0 8 (r 2))] (ret [r 3, r 50])) [50]
#guard !bridge (plain [.set 3 (.hdr 0 (r 1))] (ret [r 3])) (plain [.set 4 (.load 0 8 (r 1))] (ret [r 3, r 50])) [50]
#guard differ (plain [.set 3 (.op1 .known (r 1))] (ret [r 3])) (plain [.set 3 (r 2)] (ret [r 3, r 50]))
#guard differ (plain [.set 3 (.op1 .known (r 1))] (ret [r 3])) (plain [.set 4 (r 1)] (ret [r 3, r 50]))
#guard differ (plain [] (.ret (some true) [r 3])) (plain [] (ret [r 3, r 50])) || !bridge (plain [] (.ret (some true) [r 3])) (plain [] (ret [r 3, r 50])) [50]
#guard differ (plain [log (r 0)] (ret [])) (plain [] (ret [r 50]))
#guard !bridge (plain [collect [1]] (ret [])) (plain [collect [2]] (ret [r 50])) [50] && bridge (plain [collect [1]] (ret [])) (plain [collect [1]] (ret [r 50])) [50]
#guard !bridge { plain [collect [1]] (ret []) with wanted := #[[1]] } { plain [collect [1]] (ret [r 50]) with wanted := #[[2]] } [50]
#guard bridge (plain [log (r 0) (some 4)] (ret [r 4])) (plain [log (r 0) (some 4)] (ret [r 4, r 50])) [50]
#guard differ (plain [log (r 0)] (ret [])) (plain [call "bad" [r 0]] (ret [r 50]))
#guard differ (plain [log (r 0)] (ret [])) (plain [log (r 1)] (ret [r 50]))
#guard differ (plain [log (r 0) (some 4)] (ret [r 4])) (plain [log (r 0) (some 5)] (ret [r 4, r 50]))
#guard differ (plain [call "bad" [] none 1] (ret [])) (plain [call "bad" [] none 2] (ret [r 50]))
#guard differ (plain [] (ret [r 3])) (plain [] (ret [r 4, r 50]))
#guard differ (plain [] (ret [r 3])) (plain [] (ret [r 3]))
def goes (t : Nat) (kept : List Term) := prog [([], ret (n 1 :: kept)), ([], ret (n 2 :: kept)), ([], .jmp t)]
#guard bridge (goes 0 []) (goes 0 [r 50]) [50] && differ (goes 0 []) (goes 1 [r 50])
#guard differ (plain [log (r 3)] (ret [r 3])) (plain [log (r 3)] (ret [r 3, r 50]) [3])
#guard differ (plain [log (r 3)] (ret [r 3]) [3]) (plain [log (r 3)] (ret [r 3, r 50]))
#guard differ (prog [([], ret []), ([], ret [])]) (prog [([], ret [r 50]), ([], ret [r 50]), ([], ret [])])
#guard !bridge (plain [] (ret [])) (plain [] (ret [r excLoc])) [excLoc]

/-! ## Writes beside the frame (`framesOk`, a test) -/

def ins_ (op : String) : Ins :=
  { op, dst := none, a := none, b := none, c := none, imm := 0, cond := .eq, size := 0, hdr := false, pos := (1, 0), sym := "", t := 0, e := 0, args := [] }
/-- A frame of n words, register k holds the address of word `at_[k]`. -/
def words (n : Nat) (at_ : List Int) (l : List Ins) : Fn :=
  { frameWords := n, before := { blocks := #[(at_.zipIdx.map fun (imm, k) => { ins_ "frame" with dst := some k, imm }).toArray ++ l.toArray ++ #[ins_ "ret"]] } }
def tryAt (k : Nat) : Ins := { ins_ "call" with dst := some 9, sym := "rt_try_enter", args := [k] }
def storeAt (k : Nat) (imm : Int) : Ins := { ins_ "store" with a := some k, c := some k, imm, size := 8 }
def storeBy (k : Nat) : Ins := { ins_ "store" with a := some k, b := some 8, c := some k, size := 8 }
def pass (k : Nat) : Ins := { ins_ "call" with sym := "g", args := [k] }
/-- Enters a try at word k of a frame of n words, or stores at `imm` bytes behind word k. -/
def framed (n : Nat) (k imm : Int) (enter : Bool) : Fn := words n [k] [if enter then tryAt 0 else storeAt 0 imm]

#guard framesOk (framed 22 0 0 true) && framesOk (framed 25 3 0 true) && framesOk (framed 4 1 16 false)
#guard !framesOk (framed 21 0 0 true)
#guard !framesOk (framed 4 1 24 false)
#guard !framesOk (framed 4 1 (-16) false)
-- two tries share no word (one may be entered again), and nothing else writes what they keep, nor another function
#guard framesOk (words 44 [0, 22] [tryAt 0, tryAt 1]) && framesOk (words 22 [0, 0] [tryAt 0, tryAt 1]) && !framesOk (words 44 [0, 21] [tryAt 0, tryAt 1])
#guard framesOk (words 44 [0, 22] [tryAt 0, storeAt 1 0]) && !framesOk (words 44 [0, 21] [tryAt 0, storeAt 1 0])
#guard framesOk (words 4 [0] [storeBy 0]) && !framesOk (words 44 [0, 22] [tryAt 0, storeBy 1])
#guard framesOk (words 44 [0, 22] [tryAt 0, pass 1]) && !framesOk (words 44 [0, 21] [tryAt 0, pass 1])

end Zepto.Cases
