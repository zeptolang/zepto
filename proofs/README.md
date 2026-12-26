# proofs/: does our code do what we say?

The language has no proofs, and nobody who uses Zepto needs Lean. This folder is about parts of our own code:

| Part | Question | Read |
|---|---|---|
| this folder | Does the machine code of a function do what its instructions said before the optimizer? (`compiler/native/`: optimizer, registers, ARM64; `compiler/x86/`: x86-64) | this page |
| `journal/` | Is what a client was told still there after a crash? (`native/rt/journal.c`) | `journal/README.md` |
| `cores/` | The same, and the order of requests, with several cores (a design) | `cores/README.md` |

**Check everything:** `sh proofs/check.sh` (Lean 4.37.1, no other packages; `LEAN_BIN` says where; about a minute; `compiler`, `journal` or `cores`
as argument: only that). If our code changes and something no longer fits, a line says `FAILED`, and the exit status is 1. The minute is with
several parts at a time on a Mac with 15 cores; one after the other they take four.

## The compiler

The compiler is not proven, each result of it is checked. `irdump` is built from the compiler's own files, with one line added (x86-64: two), and writes
down, for every function, the instructions (IR) before `optimize`, after it, and the machine code. `zcheck` compares them and accepts or refuses.
The executable that `zc` makes of a program holds this machine code and no other; what is left to the linker are the addresses it fills in, and
of those `tests/words.py` compares the ones between functions of the program. That what `zcheck` accepts is right is a theorem,
for every function, every input and every state of memory:

> **`checkFn_sound`** (ARM64), **`checkX86_sound`** (x86-64): if `zcheck` accepts a function, its machine code ends with a result exactly when
> the IR before `optimize` does, with the same one: returned value, error and its line, memory, calls in the same order with the same
> arguments. It reads and writes nowhere that the program may not, does not run on behind its end, and puts back every register that a
> caller relies on. A program that runs forever does the same calls. And at every call each value that the program still needs stands, as it
> is, where the collector looks: in the frame, or in a register that calls keep.

What "still needs" leaves out can make no difference (`needs_all`), and it holds every list whose length may be read early (`Ahead.needs`). All four
rest on Lean's three axioms only (`propext`, `Classical.choice`, `Quot.sound`). `Zepto/Statement.lean` is the claim in Lean and says what else to read
to understand it; no proof has to be read.

| `check.sh` says | which means |
|---|---|
| `theorems` | the proofs hold, and rest on nothing else |
| `refuses` | the program `zcheck` that the other parts run says no to wrong code |
| `programs`, `numbers`, `programs86`, `numbers86` | `zcheck` accepts what this compiler makes of all tests, examples, itself, random programs, and every number at which a generator chooses another instruction. The executables of the programs hold the code that it looked at. Proven for exactly these functions |
| `meaning`, `meaning86` | the meaning that Lean gives to IR and machine code is that of the processor: 158,000 results. Every form that the decoders know occurs there, but not every result of each: `COVERAGE.md` (x86-64 by Rosetta; `--on linux` in the container) |
| `dump`, `dump86` | `irdump` was built, for ARM64 and for x86-64: the added lines still find their places |
| `known` | `zcheck` refuses what comes out of mistakes of the compiler that are known and not repaired (`tests/known/`; none today) |
| `laws`, `laws86` | what is assumed about the runtime (each processor has its own file of it) and the marks of the generator holds in the programs of the test; and that a loop without checks (`compiler/ir/loops.zepto`, which no theorem speaks of) does there what the loop does |

By hand, after a change of the checker or its tests: `tests/rules.py` (without each rule of the checker a wrong pair in `Zepto/Cases.lean`,
`CasesX86.lean` or `Example.lean` is accepted), `tests/planted.py`, `tests/planted_x86.py` (mistakes planted in the compiler are found),
`tests/flips.py` (machine code with one changed bit is refused, or does the same). Each takes 4 to 12 minutes. Nobody runs them by himself: run
them when `proofs/Zepto/` or `proofs/tests/` change.

**Assumed.** `COVERAGE.md` has every assumption with its place in our code and the test that fails when it no longer holds. The main ones: only
a call changes the length or data pointer of a list; loads marked `hdr` read those; the map functions mean the same slot; `overflow` and
`badIndex` do not return; functions of the runtime keep the registers they should; one thread; the program itself does not read through null.

**Trusted.** Lean's kernel, and its compiler (`zcheck` runs compiled); the decoders `Zepto/Arm.lean`, `Zepto/X86.lean` and the meaning of the IR
(`Zepto/IR.lean`), which `meaning` tests; `irdump` and the parser of its output (`programs` and `meaning` compare the code with that in the executables).

**Not covered.** The front end (is the IR what the program says?), the linker (addresses of the runtime, of data, and of functions in data; the first instructions of the program), the runtime in C, the back end through LLVM; that the functions of a
module fit together (the theorems speak of one at a time); what a runtime function does with an address in the frame; the bits of a NaN; time and
memory used. `framesOk` (writes beside the words of the frame) is a test, not a proof. The end of `Statement.lean` says it in full. A program that was
never put through `zcheck` is not proven, only likely.

**When the compiler changes.** A new instruction of the IR: its meaning in `Ins.ops` (`IR.lean`), its row in `irgen.py`. A new machine
instruction: a line in the decoder; `meaning` says if no test reaches it. A function that is right but refused: `COVERAGE.md` has the known cases; else
the message shows the block and the two values; mostly the finder of claims (`Gen.lean`, `Check.lean`: not trusted, no proof to repair) lacks a hint, sometimes
`Simp.lean` lacks a rule (one lemma in `SimpProof.lean`). `zcheck gave no answer`: mostly a branch that leads somewhere else than the IR says; run
it on one program after the other to see which.

A new test that the front end must refuse: put it in a folder named `errors`, or name it in `REFUSED` in `tests/check.py`; any other that is refused makes the parts `programs` fail.

A new step of the compiler (behind `optimize`, say): the parts `programs` fail with "other code than the dump" until `dump/main.zepto` or `dump/x86.zepto` takes
it too; between which two dumps it stands decides which comparison looks at it. The same message comes from a `build/zc` that is older than the sources.
`laws` counts the places that write memory or read a header (`known` in `tests/laws.py`): if a number is wrong, read the new places, and change the
number only if none writes a length or a data pointer, and none reads anything else as a header; else the assumption is wrong. If the format of the dump
changes: `tests/example/make.sh`.

**CI (proposed, not set up):** a job of its own that runs `proofs/check.sh` only if `compiler/native/`, `compiler/x86/`, `compiler/ir/`, `native/rt/` or
`proofs/` change, on an ARM64 Mac, with the toolchain (690 MB) in the cache under its version. Without the cache the download takes longer
than the check.
