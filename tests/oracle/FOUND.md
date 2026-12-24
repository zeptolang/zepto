# What the comparison found

Zepto: the development state of 24 December 2026, after 0.2.9. Interpreter: this folder, see `CHANGES.md`. "Python" = 3.9.6. Snippets are the body of `main` unless a function is shown. The words of errors do not count.

200 programs: 113 the same, 54 not supported (services, tables), 33 differ: 14 only in the words of errors, 11 through the interpreter (part C), 6 through Zepto (A 9-12), 2 through an unclear sentence (B 12). A 1-8 come from own snippets (`tests/snippets/`).

## A. Zepto is wrong

**1. `null` is refused for a plain optional.** `let x: int? = parse_json("null")`, then `print(x)`.
Zepto: "JSON: the value should be an int, but it is null". Interpreter: `none`. The same for an assignment, a `return`, an argument, a struct field given in the program and `[int]?`. A `null` inside of a read struct works.
SPEC.md, JSON: "`parse_json(text)` reads JSON into the expected type: ... optionals". It looks as if the expected type loses its `?` before `parse_json` sees it.

**2. `/` on whole numbers above 2^53 is rounded twice.** `print(9007199254740993 / 3)`.
Zepto: `3002399751580330.5`. Interpreter and Python: `3002399751580331.0`, which is the exact quotient. SPEC.md: "Where a name below also exists in Python, it behaves as in Python" and "with Python's precedence. `/` always gives a `float`". No error, only a wrong number. If converting first is wanted for speed, a sentence is missing.

**3. Named arguments run in the order of the parameters.**
`fn t(s: str, n: int) -> int { print(s); return n }`, `fn f(a: int, b: int) -> int { return a - b }`, `f(b=t("b", 1), a=t("a", 2))`.
Zepto prints `a b`, the interpreter and Python `b a`. The same for structs: `S(o=..., a=...)`. SPEC.md does not describe the order, so: Zepto (against Python) or a missing sentence.

**4. Two globals that need each other pass the check.** `let a: int = b`, `let b: int = a`, `print(a)` in `main`.
Zepto: the check accepts it; the run ends with "native: the name `a` here is not supported yet", an internal message. It should be refused with a clear error.

**5. A line that starts with `+` or `??` continues the statement before it.** `let x = 1`, next line ` + 2`.
Zepto: `x` is 3. By SPEC.md it is 1: "A newline ends a statement, except ... before a line that starts with `.`, `and`, `or`." Lines with `-`, `*`, `|`, `==` do not continue, so the operators differ among themselves. Fault or sentence.

**6. `big / big` and `big / int` are refused.** `print(big(10) / 4)`.
Zepto: "`/` does not work on big and int". Python: 2.5. SPEC.md says that every integer operator also works on `big`. Fault or sentence.

**7. Printing a struct that contains itself kills the program.** `struct N { v: int, next: N? }`, `n.next = n`, `print(n)`.
Zepto: fatal stack overflow, not catchable. Interpreter: `N(v=1, next=...)`, as Python's dataclasses do. SPEC.md is silent.

**8. JSON: whole numbers above 64 bits cannot be read as `Json`.** `let j: Json = parse_json("9223372036854775808")`.
Zepto: "should be an int of at most 64 bits, but it is an int". Interpreter: `JFloat`. For data "of unknown shape" valid JSON should not fail; SPEC.md is silent.

**9. Letters and white space beyond ASCII** (known before: tests/fuzz/found 12 and 13). `"Straße".upper()` is `STRAßE` (Python `STRASSE`); `"a\x1cb".split()` and `.splitlines()` do not split (Python does).

**10. `float ** float` differs in the last digits** (known before: found/10). `1.1 ** 100.0`: Zepto `13780.612339822364`, Python `13780.61233982238`.

**11. A block `{ {3} }` as the value of an `if` branch is refused** (known before: found/30). `let s = if c { {1, 2} } else { {3} }`: "this block must end with a value".

**12. Small things.** `f"{42:{-8}}"` pads nothing, Python pads to 8 (this is also the only difference in `run/texts`). `float(big(10) ** 400)` is `inf`, Python: error. `len((1, 2))` is refused. `divmod(7.5, 2.0)` is refused. `"ab".center(5, "xy")` is accepted, Python: error. `let x = 07` is accepted, Python: error. `n ??= 4` is refused, though SPEC.md lists `??` before "`+=` and the like". `xs[-9223372036854775808]` names the wrong index in its error. A huge width in a format (found/29) ends in an unclear memory error. `iso_time(253402300800)` gives the year 10000, a form that `str(datetime)` does not accept.

## B. The sentence is to blame
Both behave sensibly, SPEC.md does not say which. Full list with Zepto's behaviour: `UNCLEAR.md`. Those that ordinary programs meet, most important first:

1. Lines that go on (1): after `=`, `=>`, `->`; `else` on a new line.
2. The value of a block (20): also for functions and lambdas.
3. Types of `[]`, `{}`, `none` without a type (52).
4. Order of evaluation, named arguments included (34).
5. JSON of enums, and spaces after `,` and `:` (14, 15).
6. How structs and enums print, and what a method `str` does (6, 51).
7. `??`: how tight it binds (4).
8. Escapes: the complete list, and that `\xHH` is a code point (2, 3).
9. A computed negative bound of a slice is an error too (26).
10. The same name declared twice in one block (17).
11. `2 ** -1` is a float when the exponent is written, an error when it is computed (10).
12. Globals used before their value is there (36).
13. Endless recursion cannot be caught (41).
14. Forms that work and are not mentioned: `CHANGES.md`, part B.

## C. The interpreter is wrong or too narrow (not repaired)
- `rules_inside`: 7 of its cases lose the rule of a named type when `parse_json` stands inside a list, an `if`, `??`, `append` or an index assignment. Zepto is right.
- Refused though fine: `comp_defaults` (defaults of nested functions that see local names), `comp_room` (a lambda without types in a list), `globals`, `present`, `own_assert`, `own_names`, `rules_declared`, `never`.
- `pythonic`: `int("٣")` fails here; Python and Zepto give 3. With that one call taken out, the rest agrees.
- `type_names`: `Html` in a list is printed without quotes here. SPEC.md is silent.
- `lower` of rare letters such as `ǅ`.
