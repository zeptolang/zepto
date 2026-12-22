import Zepto.CheckX86
import Zepto.Machine
/-! The main theorems are not empty: a function as the compiler made it (`tests/example/main.zepto`, `work`: a loop, checks of index and
overflow, calls, a try, an error that is caught and one that is not) is accepted for both processors, and here are runs of it in a world that
fulfils all laws of `Env`. In all of them `HeadersOk` holds, something happens, and the IR and the machine code end with the same result. -/
namespace Zepto.Example
open Std

def fnOf (dump : String) : Fn := match parseDump dump with | .ok fs => fs[0]! | .error _ => default
def arm := fnOf (include_str "../tests/example/arm64.dump")
def x86 := fnOf (include_str "../tests/example/amd64.dump")

#guard (checkFn arm).toBool && (checkX86 x86).toBool

/-- `tell(n)` writes n and gives n + 1; a wrong index fails with its line; the first `tell` in a world where 6 was written fails, too. -/
def env : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun _ _ => 0)
  fun w f args (line, _) => match f, args with
  | some "f_tell", [v] => if v == 6 then .thrown 99 w else .ret (v + 1) { w with out := w.out.push v.toInt }
  | some "badIndex", _ | some "overflow", _ => .thrown (BitVec.ofNat 64 line) w
  | _, _ => .ret 0 w

/-- The list 5, 6, 7 at 0x1000: its length, and at 16 the address of its elements. -/
def world : Mem :=
  let words : List (W × W) := [(0x1000, 3), (0x1010, 0x2000), (0x2000, 5), (0x2008, 6), (0x2010, 7)]
  let m : Mem := words.foldl (fun m (a, v) => Mem.store m 8 a v) {}
  { m with heads := HashMap.ofList [(0x1000, 3), (0x1010, 0x2000)] }

/-- `run`, and whether every load marked as one of a header read a header (`HeadersOk`, for this one run), and how many there were. -/
def watch (P : Prog) : Nat → Nat → List Op → Exit → State env → Option (Result env) × Nat
  | 0, k, _, _, _ => (none, k)
  | n + 1, k, op :: ops, x, s =>
    let (fine, k) := match op with | .set _ (.hdr _ a) => (env.hdr s.world (s.val a) == env.load s.world 8 (s.val a), k + 1) | _ => (true, k)
    if !fine then (none, k) else match stepOp P op s with
      | .done r => (some r, k) | .go s' => watch P n k ops x s' | .catch_ h s' => watch P n k P.blocks[h]!.ops P.blocks[h]!.exit s'
  | n + 1, k, [], x, s => match x with
    | .jmp t => watch P n k P.blocks[t]!.ops P.blocks[t]!.exit s
    | .br c t e => let j := if s.val c ≠ 0 then t else e; watch P n k P.blocks[j]!.ops P.blocks[j]!.exit s
    | .enter a pos t h => match env.call s.world (some "rt_try_enter") [s.val a] pos with
      | .ret _ w => watch P n k P.blocks[t]!.ops P.blocks[t]!.exit ⟨killLocs w P.killed s.loc, w, (s.val a, h) :: s.tries⟩
      | _ => (none, k)
    | _ => (run P 1 [] x s, k)

/-- How it ended, the first of the values given back (or the message), what was written, and the number of headers read. -/
def show_ : Option (Result env) × Nat → String × Int × Array Int × Nat
  | (some (.ret vs w), k) => ("ret", (vs.headD 0).toInt, Mem.out w, k)
  | (some (.thrown v w), k) => ("thrown", v.toInt, Mem.out w, k)
  | (_, k) => ("?", 0, #[], k)

/-- `work([5, 6, 7], k)`: the IR before `optimize`, the IR for which `HeadersOk` is assumed, and the machine code. -/
def runs (f : Fn) (assumed : Code) (code : Except String (Prog × Nat × List (Nat × Nat))) (start : List (Nat × Nat)) (kept : List Nat) (k : W) :
    Option (List (String × Int × Array Int × Nat)) := do
  let S ← (f.before.prog false []).toOption
  let P ← (assumed.prog false []).toOption
  let (T, entry, _) ← code.toOption
  let given := HashMap.ofList ((start.map (·.1)).zip [0x1000, k])
  let m : State env := ⟨fun l => given.getD l (BitVec.ofNat 64 (7000 + l)), world, []⟩
  let back := HashMap.ofList (start.map fun (l, r) => (r, m.loc l))
  let s : State env := ⟨fun r => back.getD r 0, world, []⟩
  let end_ := watch T 1000 0 T.blocks[entry]!.ops T.blocks[entry]!.exit m
  if let (some (.ret vs _), _) := end_ then guard (vs.drop 1 == kept.map m.loc)
  return [show_ (watch S 1000 0 S.blocks.back!.ops S.blocks.back!.exit s), show_ (watch P 1000 0 P.blocks.back!.ops P.blocks.back!.exit s), show_ end_]

/-- For k: the result of all three, and how many headers the first two read. -/
def expect (k : W) (how : String) (v : Int) (out : Array Int) (h h' : Nat) : Bool :=
  let want := some [(how, v, out, h), (how, v, out, h'), (how, v, out, 0)]
  runs arm arm.after (armProg arm) (armStart arm) keptLocs k == want && runs x86 x86.tidy (x86Prog x86) (x86Start x86) xKept k == want

#guard expect 2 "ret" (36 + 8 + 6) #[7] 11 6            -- tell(7) gives 8
#guard expect 1 "ret" (18 - 1000 + 5) #[] 11 6          -- tell(6) fails, the error is caught
#guard expect 3 "ret" (54 - 1000 + 7) #[] 10 5          -- xs[3] fails inside the try
#guard expect 0 "thrown" 8 #[5] 10 5                    -- xs[-1] in line 8 fails outside of it
#guard expect (2 ^ 62) "thrown" 6 #[] 3 2               -- 5 * 2^62 overflows in line 6

/-! ## What `armProg` and `x86Prog` refuse to read: each of these is `work` with one place changed -/

/-- The words from i on are l instead. -/
def put (f : Fn) (i : Nat) (l : List Nat) : Fn := { f with code := l.zipIdx.foldl (fun c (w, k) => c.set! (i + k) w) f.code }
def readsArm (f : Fn) : Bool := (armProg f).toBool
def readsX86 (f : Fn) : Bool := (x86Prog f).toBool

#guard readsArm (put arm 36 [0x18000000 + 19 - 36])       -- the jump at word 36 as it is: back to the head of the loop
#guard !readsArm (put arm 36 [0x14000000 + 103 - 36])     -- behind the last word
#guard !readsArm (put arm 36 [0x18000000 + 2 - 36])       -- into the prologue
#guard !readsArm (put arm 36 [0x14000000 + 89 - 36])      -- into the epilogue, between its three words
#guard !readsArm (put arm 5 [0x54000003 + 32 * (92 - 5)]) -- the check of the stack leads to another error
#guard readsX86 (put x86 13 [270 - 17, 0]) && !readsX86 (put x86 13 [(275 - 17) % 256, (275 - 17) / 256])
/-- What the check of the stack leads to is not the call, but a word that stops. -/
def lost (f : Fn) : Fn := { f with rels := f.rels.filter (·.sym != "rt_stack_overflow") }
#guard !readsArm (put (lost arm) 91 [0xD4200020])
#guard !readsX86 (put (lost x86) 270 [0x0f, 0x0b, 0x48, 0x89, 0xc0])
-- an overflow that leads to the message about the stack: words that can be read, and code that is wrong
#guard readsArm (put arm 29 [0x540007C1]) && !(checkFn (put arm 29 [0x540007C1])).toBool
#guard readsX86 (put x86 75 [270 - 79]) && !(checkX86 (put x86 75 [270 - 79])).toBool
-- a call into the middle of a function, a stack limit from another place
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.sym == "f_tell" then { r with add := 4 } else r }
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.at_ == 2 then { r with add := 4096 } else r }
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.at_ == 3 then { r with add := 8 } else r }

/-- `work` without its check of the stack, everything else right. -/
def unchecked : Fn := { arm with
  code := (arm.code.extract 0 2 ++ arm.code.extract 6 arm.code.size).set! 87 0xD4200020, at_ := arm.at_.map (· - 4)
  rels := (arm.rels.filter fun r => r.sym != "rt_stack_limit" && r.sym != "rt_stack_overflow").map fun r => { r with at_ := r.at_ - 4 }
  lines := arm.lines.map fun (w, p) => (w - 4, p) }
#guard match armProg unchecked with | .error m => m == "no check of the stack" | .ok _ => false

/-- The IR of `work` with another jump at the end of its first block. -/
def jumps (t : Nat) : Except String Prog := { arm.before with blocks := arm.before.blocks.modify 0 fun b => b.modify (b.size - 1) ({ · with t }) }.prog false []
#guard (jumps 1).toBool && !(jumps 8).toBool && !(jumps nowhere).toBool

end Zepto.Example
