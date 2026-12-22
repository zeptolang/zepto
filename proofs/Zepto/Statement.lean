import Zepto.X86
/-! What the main theorems of `CheckProof.lean` say, `checkFn_sound` and `checkX86_sound`: `Runs` and `Machine`. What they do not say stands at the
end. To know what they claim, read this file and what it speaks of: `Term.lean` (values, operations, `Env`: the world outside and what is assumed of it), `Core.lean` (programs and their runs),
`IR.lean` (`Code.prog`: what the instructions of the compiler mean), `Arm.lean` and `X86.lean` (`armProg`, `x86Prog`: what the machine code
means). The rest, checker and proofs, need not be read: Lean has checked it. -/
namespace Zepto

variable {E : Env}

/-- The beginning of a program whose last block is the entry. -/
def begin_ (P : Prog) (s : State E) : Conf E := at_ P (P.blocks.size - 1) s

/-- The program ends with r. -/
def EndsWith (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ n, run P n c = some r

/-- The places that a run comes to. -/
inductive Reach (P : Prog) (c0 : Conf E) : Conf E → Prop
  | start : Reach P c0 c0
  | step {c c'} : Reach P c0 c → step P c = .ok c' → Reach P c0 c'

/-- In the text of the program a marked load at the address that is a now may follow: `a` follows the copies `d := q`, no register of it gets
another value before the load, and no branch looks at one: it may ask whether there is a list at all. -/
inductive Ahead (P : Prog) : Term → List Op → Exit → Prop
  | here {a op ops x} : .header a ∈ op.reads → Ahead P a (op :: ops) x
  | over {a op ops x} : (∀ r ∈ a.regs, op.dst? ≠ some r) → Ahead P a ops x → Ahead P a (op :: ops) x
  | copy {a d q ops x} : Ahead P a ops x → Ahead P (a.put d q) (.set d (.reg q) :: ops) x
  | into {a x t} : t ∈ x.ahead → (∀ r ∈ a.regs, r ∉ x.uses) → Ahead P a P.blocks[t]!.ops P.blocks[t]!.exit → Ahead P a [] x

/-- The assumption on what the translator marks: wherever the program comes, a register through which a marked load may follow holds a list, a
string or a map already. -/
def HeadersOk (P : Prog) (c0 : Conf E) : Prop :=
  ∀ a c, Reach P c0 c → Ahead P a c.1 c.2.1 → E.canRead c.2.2.world (.header (c.2.2.val a)) = true

/-- The result with the registers that a function gives back besides. -/
def Result.with_ (l : List W) : Result E → Result E
  | .ret k vs w => .ret k (vs ++ l) w
  | r => r

/-! ## The two calling conventions -/

/-- Where the calling convention puts the parameters, and the registers that the function must leave as they were: location of the machine,
register of the source. -/
def armStart (f : Fn) : List (Nat × Nat) :=
  (argLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ keptLocs.map fun l => (l, keptReg l)

/-- The same for x86-64. -/
def x86Start (f : Fn) : List (Nat × Nat) :=
  (xArgLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ xKept.map fun l => (l, keptReg l)

/-! ## The claim -/

/-- The machine code T, entered at its block `entry`, does what S does.

`place` says for every register of the source which location of the machine holds its value at the start: for the parameters the one of the
calling convention (`start`). Other registers matter only where the source reads one before it sets it; it finds then what lies in that place.
Then for every environment (one of `worlds`) and every state of the machine at the entry, if the marks are right and S does not read or write
where nothing is: S does not end `wrong`, T ends with a result if and only if S does, with the same one, and it gives back the registers `kept`
as it found them. So T does not read or write where nothing is either, nor does it run on where no instruction is (`fault` and `wrong` are
results, too).

A program that runs forever has no result, but the claim speaks of it, too: `E` may be a world that writes down all calls and ends the process
at any one of them (`Env.watch` in `Env.lean` makes one of every other), and up to there T did what S did. -/
def Runs (worlds : Env → Prop) (S T : Prog) (entry : Nat) (start : List (Nat × Nat)) (kept : List Nat) : Prop :=
  ∃ place : Nat → Nat, (∀ l r, (l, r) ∈ start → place r = l) ∧
    ∀ (E : Env) (m : State E), worlds E → m.tries = [] →
      let s : State E := { m with loc := fun r => m.loc (place r) }
      HeadersOk S (begin_ S s) → ¬ EndsWith S (begin_ S s) .fault →
        ¬ EndsWith S (begin_ S s) .wrong ∧
        ∀ r, EndsWith T (at_ T entry m) r ↔ ∃ r', EndsWith S (begin_ S s) r' ∧ r = r'.with_ (kept.map m.loc)

/-! ## What the collector finds

It frees what it finds no address of, in the words of the stack or in the registers that calls keep. So whatever a program still needs must stand
there at every call, as it is. The theorems say so about P, the instructions that the machine code was made of, and T: with lists for their calls
(`Prog.show`) such that P's name everything that P still needs (`Shown`), T's nothing but words of the frame and those registers (`Rooted`), and
P and T run the same in every environment. Environments look at the values that the lists name (`State.finds`): were one of them different at one
call, one that ends the process there and shows it would tell the two apart. -/

/-- Where a block goes on. The two blocks behind an `rt_try_enter` test its result, which is known there: 0, or the message, which is not null. -/
def Block.next (b : Block) : List Nat :=
  let known (v : W) (d : Nat) : List Nat := match b.exit with
    | .br (.op2 (.cmp c) (.reg r) (.cst 0)) t e => if r = d ∧ (c = .eq ∨ c = .ne) then [if c.eval v 0 then t else e] else [t, e]
    | x => x.next
  match b.ops with
  | [.set d (.cst v)] => known v d
  | [.set d (.reg r)] => if r = excLoc then known 1 d else b.exit.next
  | _ => b.exit.next

/-- In the text of the program, `ops` being what is left of block b, register r may be read before it gets another value. -/
inductive Wants (P : Prog) (r : Nat) : Block → List Op → Prop
  | here {b op ops} : r ∈ op.uses → Wants P r b (op :: ops)
  | over {b op ops} : op.dst? ≠ some r → Wants P r b ops → Wants P r b (op :: ops)
  | exit {b} : r ∈ b.exit.uses → Wants P r b []
  | into {b t} : t ∈ b.next → Wants P r P.blocks[t]! P.blocks[t]!.ops → Wants P r b []

/-- The calls of P name what is wanted behind them, and `P.wanted` what is wanted where errors arrive, except for the registers `apart`. -/
structure Shown (P : Prog) (apart : Nat → Bool) : Prop where
  calls : ∀ (i : Nat) before f args dst pos seen after, P.blocks[i]!.ops = before ++ .call f args dst pos seen :: after →
    ∀ r, Wants P r P.blocks[i]! after → dst ≠ some r → apart r = false → r ∈ seen
  catches : ∀ (i : Nat) a pos t h, P.blocks[i]!.exit = .enter a pos t h →
    ∀ r, Wants P r P.blocks[h]! P.blocks[h]!.ops → apart r = false → r ∈ P.wanted[h]?.getD []

/-- What holds no address of something that the collector could free: floats, also those of the caller in registers that must be kept, and the
message of an error, which is not there yet. -/
def apart (float : Nat → Bool) (r : Nat) : Bool := if r < hidden then float r else r - hidden ≥ 32

/-- The lists of T name words of the frame and the registers `regs`, those for errors also what `rt_try_enter` kept of these registers in the
frame. -/
def Rooted (T : Prog) (regs : List Nat) : Bool :=
  let ok (l : Nat) : Bool := regs.contains l || slotLoc 0 ≤ l && l < inLoc 0
  T.blocks.all (fun b => b.ops.all fun | .call _ _ _ _ seen => seen.all ok | _ => true) &&
  T.wanted.all (·.all fun l => ok l || snapLoc 0 0 ≤ l && regs.contains (l % 100))

/-- The registers that calls keep and the collector looks at: x19-x28. For x86-64 `xKept`: rbx, r12-r15. -/
def armRoots : List Nat := (List.range 10).map (· + 19)

/-- Lists for the calls of a program, block by block in their order, and for the blocks that catch errors. -/
structure Lists where
  calls : Array (List (List Nat)) := #[]
  wanted : Array (List Nat) := #[]

def showOps : List Op → List (List Nat) → List Op
  | .call f args dst pos _ :: r, ls => .call f args dst pos (ls.headD []) :: showOps r ls.tail
  | op :: r, ls => op :: showOps r ls
  | [], _ => []

/-- The program with these lists, and nothing else changed. -/
def Prog.show (P : Prog) (l : Lists) : Prog :=
  { P with blocks := P.blocks.mapIdx fun i b => { b with ops := showOps b.ops (l.calls[i]?.getD []) }, wanted := l.wanted }

/-- What the last step proves: of P, the instructions that the machine code was made of, and T, the code, both with lists for the collector. -/
structure Machine (P T : Prog) (float : Nat → Bool) (entry : Nat) (start : List (Nat × Nat)) (regs : List Nat) : Prop where
  runs : Runs (fun _ => True) P T entry start []
  shown : Shown P (apart float)
  rooted : Rooted T regs = true

/-! ## What the theorems do not say

* They speak of one function at a time. The others are `E.call`: that all functions together do what the module says is not put together here, and
  that a function of the runtime is called with the arguments that its C code expects is not compared.
* They speak of the text that `irdump` wrote, not of the executable (`tests/meaning.py` compares the words of both).
* A program that turns forever without a call: T has no result either, nothing more. How long something takes, and how much stack: nothing. The
  check of the stack at the start of a function is read and left out, as if there were always enough.
* `E` is a world in which nobody else changes memory between two calls: one thread.
* What a call leaves in the register of its result is the value of that call. For the functions in `low8`, a list in the dump, `x86Prog` takes
  only the lowest 8 bits; that no other function leaves some bits open is an assumption, for ARM64 of all.
* In the laws of `Env` stand the assumptions on the runtime. Two are simpler than the world: the store of a program never changes a length or data
  pointer (one that does has no meaning here), and `a + b` is `b + a` also for the bits of a NaN.
* The words that `frame` gives addresses of, and what `rt_try_enter` keeps, are memory; the places of registers in the frame are not. That no
  store and no function of the runtime writes from the ones into the others is only tested, for direct uses of such an address (`framesOk`).
* The collector: that it looks where `Rooted` says, and keeps what an address inside of an object leads to, is an assumption on `gc.c`; that a value
  in a register of floats is no address is tested (`rootsOk`). That P itself, after `optimize`, holds addresses as they are, is not said.

`COVERAGE.md` has the place in our code for each assumption, and the test that fails when it no longer holds. -/

end Zepto
