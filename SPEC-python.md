# Zepto: where a Python name does not behave as in Python

`SPEC.md` promises that a name which also exists in Python behaves as in Python, unless it says otherwise.
This sheet lists the known exceptions that `SPEC.md` does not mention. It is not part of the prompt: none of
them showed up in the collected programs. Each has a card in the findings of the 0.2 hunt.

- **`x ** y` on floats** may differ from Python in the last digit (`1.1 ** 10`).
- **`upper()` and `lower()`** map one character to one character: `"ß".upper()` stays `"ß"`, and the final
  sigma is not treated specially.
- **`round(x, n)` with a negative `n`** may differ in the last digit for very large `x`
  (`round(2.304e29, -1)`); for an `int` it gives a `float` (`round(1250, -2)` is `1200.0`).
- **`splitlines()`** splits at `\n`, `\r\n` and `\r` only, not at `\v`, `\f`, `\x1c`-`\x1e`, `\x85`,
  `\u2028`. **`split()` and `strip()`** without arguments do not count `\x1c`-`\x1f` as spaces.
- **`print(..., sep=a(), end=b())`** evaluates `sep` before `end`, whatever the order they are written in.
- **`&` and `|` on `bool`** do not evaluate their right side when the left side decides the result.
- **`parse_float("-nan")`** gives `none`.
- **`range(a, b, step)`** right below the largest `int` does not stop (the counter overflows).
- **`bytes([...])`** gives a `str`, not a `bytes` object: in Zepto bytes live in a `str`.
- A format with `#` and precision 0 loses its point (`f"{x:#.0f}"`), and `=` alignment with a `0` flag pads
  with spaces.

Said in `SPEC.md` and therefore not listed here: `int` overflow stops the program, a computed negative index
is an error, `len` and indexes of a `str` count bytes, `true`, `false` and `none` print in lower case.
