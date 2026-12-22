# proofs/: does the machine code do what the program says?

The language has no proofs, and nobody who uses Zepto needs Lean. This folder is for one part of our own compiler: the optimizer
(`selfnative/opt.zepto`), register allocation (`regalloc.zepto`) and the generators for ARM64 (`arm64.zepto`) and x86-64 (`selfx86/`).

**How.** The compiler is not proven, each result of it is checked. `irdump` is the compiler's own code plus one line that writes down, for
every function, the instructions (IR) before `optimize`, after it, and the machine code. `zcheck` compares them and accepts or refuses. That
what it accepts is right is a theorem, for every function, every input and every state of memory:

> **`checkFn_sound`** (ARM64), **`checkX86_sound`** (x86-64): if `zcheck` accepts a function, its machine code ends with a result exactly when
> the IR before `optimize` does, with the same result: returned value, error and its line, memory, calls in the same order with the same
> arguments. It puts back every register that a caller relies on, and no function ends inside a `try`.

Both rest on Lean's three axioms only (`propext`, `Classical.choice`, `Quot.sound`). `Zepto/Statement.lean` is the claim in Lean and says what
else to read to understand it; no proof has to be read.

**Run it:** `LAKE=/path/to/lake proofs/run.sh` (Lean 4.37.1, no other packages; about a minute). It proves the theorems again, builds `irdump`
from this checkout, and checks all tests, examples, the compiler itself, 300 random programs, IR aimed at the optimizer, and every number at
which a generator chooses another instruction. If the compiler changes and something no longer fits, a line says `FAILED`.

| Part | What it tells |
|---|---|
| `theorems` | the proofs hold, and rest on nothing else |
| `programs`, `numbers`, `programs86`, `numbers86` | `zcheck` accepts what this compiler makes (proven for exactly these functions) |
| `meaning` | the meaning that Lean gives to IR and ARM64 code is that of the processor: 154,000 results, every pattern that the decoder knows |
| `meaning86` | the same for x86-64, by Rosetta: every form of an instruction that the decoder accepts (by hand also in the Linux container) |
| `laws` | what is assumed about the runtime (below) |
| by hand: `tests/rules.py` | every rule of the checker is needed: without it a wrong pair in `Zepto/Cases.lean` or `CasesX86.lean` is accepted |
| by hand: `tests/planted.py`, `tests/planted_x86.py` | mistakes planted in the compiler (`tests/planted/`) and in the generator for x86-64 are found |

**Assumed** (`COVERAGE.md` has each with its place in our code and the test that fails when it no longer holds): the laws of `Env` in
`Zepto/Term.lean` (only a call changes the length or data pointer of a list; `map_find`, `map_getOr`, `map_at`, `map_set` mean the same slot;
`overflow` and `badIndex` do not return; no program sees the bits of a NaN); loads marked `hdr` read headers; `rt_try_enter` and `rt_unwind`
keep the registers they should; the stack suffices (its check is read and left out); generated code writes through a pointer only to objects.

**Trusted:** Lean's kernel and compiler (`zcheck` runs compiled), the decoders `Zepto/Arm.lean` and `Zepto/X86.lean`, the meaning of the IR
(`Zepto/IR.lean`), and `irdump` with the parser of its output (`meaning` also compares the words with those in the executable).

**Not covered:** the front end (is the IR what the program says?), the linker, the runtime in C, the LLVM back end, a load through a null
pointer (tested by shape, `basesOk`, not proven), other threads. A program that was never put through `zcheck` is not proven, only likely.

**When the compiler changes.** A new instruction of the IR: its meaning in `Ins.ops` (`IR.lean`), its row in `irgen.py`. A new machine
instruction: a line in the decoder, and `meaning` says if no test reaches it. A new optimization that is right but refused: the message shows
the block and the two values; mostly the finder of claims (`Gen.lean`, `Check.lean`: not trusted, no proof to repair) lacks a hint, sometimes
`Simp.lean` lacks a rule (one lemma in `SimpProof.lean`).

**CI (proposed, not set up):** a job of its own that runs `proofs/run.sh` only if `selfnative/`, `selfx86/`, `selfgen/`, `native/rt/` or `proofs/`
change, on an ARM64 runner, with the toolchain (690 MB) in the cache under its version. Without the cache the download takes longer than
the check.
