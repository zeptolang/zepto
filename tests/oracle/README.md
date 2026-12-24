# A second reading of the language

An interpreter for Zepto in OCaml, for tests only. It is not part of the package, and nobody needs it to use or build Zepto.

**Why.** The ordinary build and `--release` share one parser, one type checker and one set of rules. A fault there gives the same wrong answer in both, and comparing them shows nothing. This interpreter was written from [SPEC.md](../../SPEC.md) alone, without a look at the compiler, its tests or its answers. The first commit of this folder is the state before it was compared with Zepto for the first time. It walks the tree; clear and slow is right.

**What it does.** The language outside of services. Tables, routes, `every`, `fetch` and recordings are not supported: exit code 77. Other exit codes: 0 fine, 1 failed while running, 2 refused, 70 a fault of the interpreter itself, else `exit(code)`. The words of run-time errors are its own.

| | |
|---|---|
| [FOUND.md](FOUND.md) | what the comparison found: faults of Zepto, of the interpreter, unclear sentences |
| [UNCLEAR.md](UNCLEAR.md) | places where SPEC.md does not settle what happens |
| [CHANGES.md](CHANGES.md) | changes after the first comparison; where the interpreter took over a reading of Zepto, agreement proves nothing |

**Use.** It needs OCaml 5 with its own library and `unix`, nothing else:

    tests/oracle/build.sh                                        makes tests/oracle/_build/oracle
    tests/oracle/_build/oracle run|check|test PROGRAM.zepto
    tests/oracle/tests/run.sh                                    its own examples
    python3 tests/oracle/tests/python.py 1                       numbers, formats and texts against Python
    python3 tests/oracle/tests/compare.py tests                  the programs of a folder through Zepto and through the interpreter

`compare.py` takes `build/zepto/bin/zepto`, or the program that `ZEPTO` names. The tests on GitHub do not run any of this yet.
