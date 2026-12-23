#!/usr/bin/env python3
"""Random enums and values of them. A value of an enum with at most 8 variants has the number of the variant in the low bits of its address
(compiler/ir/embed.zepto), but not if the runtime makes values of it, as parse_json does. Here values are made, printed by the runtime and by
a `match` of the program, compared, put into lists, structs, maps and function values, and some enums go through JSON; the model knows the output.
usage: enumrand.py ZC RTDIR [SEED] [PROGRAMS] [all]     ZC a compiler for this Mac, RTDIR its native/rt; all: --release too"""
import json, random, randrun


def text(t, v):  # as print writes it inside of another value
    if v is None: return 'none'
    if t[0] == 'opt': return text(t[1], v)
    if t[0] == 'enum': return v[0] + ('(' + ', '.join(text(*x) for x in v[1]) + ')' if v[1] else '')
    if t[0] == 'list': return '[' + ', '.join(text(t[1], x) for x in v) + ']'
    if t[0] == 'map': return '{' + ', '.join(f"'{k}': {text(t[1], x)}" for k, x in v.items()) + '}'
    if t[0] == 'tuple': return '(' + ', '.join(text(a, x) for a, x in zip(t[1], v)) + ')'
    if t[0] == 'str': return f"'{v}'"
    if t[0] == 'bool': return 'true' if v else 'false'
    return str(v)


def source(t, v):
    return text(t, v).replace("'", '"')


def name(t):
    k = t[0]
    return t[1] if k == 'enum' else name(t[1]) + '?' if k == 'opt' else f'[{name(t[1])}]' if k == 'list' else '{str: ' + name(t[1]) + '}' if k == 'map' \
        else '(' + ', '.join(name(a) for a in t[1]) + ')' if k == 'tuple' else k


def program(seed):
    r = random.Random(seed)
    enums = {}
    names = [f'E{i}' for i in range(r.randint(1, 4))]

    def some_type(i, depth=0):
        k = r.random()
        if k < .5 or depth > 1: return (r.choice(['int', 'str', 'bool', 'float', 'int']),)
        if k < .75: return ('enum', r.choice(names))
        if k < .82: return ('list', some_type(i, depth + 1))
        if k < .88: return ('map', some_type(i, depth + 1))
        if k < .94: return ('tuple', [some_type(i, depth + 1) for _ in range(2)])
        return ('opt', ('enum', r.choice(names)))
    for i, e in enumerate(names):
        plain = r.random() < .25
        enums[e] = [(f'{e}v{j}', [] if j == 0 or plain else [some_type(i) for _ in range(r.randint(0, 4))]) for j in range(r.choice([1, 2, 3, 5, 7, 8, 8, 9, 10]))]

    def value(t, depth=0):
        k = t[0]
        if k == 'enum':
            v, fields = r.choice(enums[t[1]] if depth < 3 else enums[t[1]][:1])
            return v, [(f, value(f, depth + 1)) for f in fields]
        if k == 'opt': return None if r.random() < .3 else value(t[1], depth)
        if k == 'list': return [value(t[1], depth + 1) for _ in range(r.randint(1, 3))]
        if k == 'map': return {f'k{j}': value(t[1], depth + 1) for j in range(r.randint(1, 3))}
        if k == 'tuple': return tuple(value(a, depth + 1) for a in t[1])
        return {'int': lambda: r.randint(-9, 99), 'str': lambda: r.choice(['a', 'bc', 'x y']), 'bool': lambda: r.random() < .5, 'float': lambda: r.randint(0, 9) + .5}[k]()

    out, want = [], []
    for e, vs in enums.items():
        out.append(f'enum {e} {{ ' + ', '.join(v + ('(' + ', '.join(name(f) for f in fs) + ')' if fs else '') for v, fs in vs) + ' }')
        arms = []
        for v, fs in vs:
            xs = [f'x{j}' for j in range(len(fs))]
            told = ', '.join((f'{{tell{f[1]}({x})}}' if f[0] == 'enum' else f'{{[{x}]}}') for x, f in zip(xs, fs))
            arms.append(f'        {v}' + (f'({", ".join(xs)}) => f"{v}({told})"' if fs else f' => "{v}"'))
        r.shuffle(arms)
        out.append(f'fn tell{e}(e: {e}) -> str {{\n    return match e {{\n' + '\n'.join(arms) + '\n    }\n}')
        some = r.choice(vs)
        out.append(f'fn opt{e}(e: {e}?) -> str {{\n    return match e {{\n        none => "none"\n        {some[0]}' + ('(' + ', '.join('_' * len(some[1])) + ')' if some[1] else '') + f' if e != none => tell{e}(e)\n        x => tell{e}(x)\n    }}\n}}')
    e0 = names[0]
    out.append(f'struct Held {{ e: {e0}, more: [{e0}] = [], n: int = 0 }}')
    out.append('fn main() {')

    def told(t, v):  # as tellE writes it: what is no enum stands in a list
        return v[0] + ('(' + ', '.join(told(f, x) if f[0] == 'enum' else '[' + text(f, x) + ']' for f, x in v[1]) + ')' if v[1] else '')

    def put(line, *lines): out.append('    ' + line); want.extend(lines)
    through = [e for e in names if r.random() < .3]  # these go through JSON
    n = 0
    for _ in range(r.randint(4, 12)):
        e = r.choice(names); t = ('enum', e); v = value(t); w = value(t); n += 1
        put(f'let a{n}: {e} = {source(t, v)}'); put(f'let b{n}: {e} = {source(t, w)}')
        put(f'print(a{n}, tell{e}(b{n}))', text(t, v) + ' ' + told(t, w))
        put(f'print(tell{e}(a{n}), a{n} == b{n}, a{n} != {source(t, v)}, a{n} == {source(t, v)})', f'{told(t, v)} {text(("bool",), v == w)} false true')
        k = r.random()
        if k < .3:
            more = [value(t) for _ in range(3)]; l = [w] + more
            put(f'let l{n} = [b{n}, {", ".join(source(t, x) for x in more)}]')
            put(f'l{n}.append(a{n})\n    print(l{n}.index(a{n}), l{n}.count(a{n}), {source(t, more[0])} in l{n}, [tell{e}(x) for x in l{n}][-1], l{n}[1:3])',
                f'{(l + [v]).index(v)} {(l + [v]).count(v)} true {told(t, v)} {text(("list", t), more[:2])}')
        elif k < .5:
            f, x = r.choice([('some', v), ('none', None)])
            put(f'let o{n}: {e}? = ' + (f'a{n}' if x else 'none')); put(f'print(o{n} == none, tell{e}(o{n} ?? b{n}))', f'{text(("bool",), x is None)} {told(t, x or w)}')
            put(f'print(opt{e}(o{n}), opt{e}(b{n}))', f'{told(t, x) if x else "none"} {told(t, w)}')
        elif k < .7 and e == e0:
            put(f'let h{n} = Held(a{n}, [b{n}, a{n}], n={n})\n    h{n}.more.append(b{n})\n    h{n}.e = b{n}')
            put(f'print(h{n}, " ".join([tell{e}(x) for x in h{n}.more]), tell{e}(h{n}.e))', f'Held(e={text(t, w)}, more={text(("list", t), [w, v, w])}, n={n}) ' + ' '.join([told(t, w), told(t, v), told(t, w)]) + ' ' + told(t, w))
        elif k < .85:
            put(f'let f{n} = () => (tell{e}(a{n}), b{n})\n    print(f{n}(), f{n}().1 == b{n})', f"('{told(t, v)}', {text(t, w)}) true") if "'" not in told(t, v) else None
        if all(not fs for _, fs in enums[e]):
            ks = [value(t) for _ in range(6)]; d = {}
            for x in ks: d[x[0]] = d.get(x[0], 0) + 1
            put(f'let m{n}: {{{e}: int}} = {{}}\n    for x in [{", ".join(x[0] for x in ks)}] {{ m{n}[x] = m{n}.get(x, 0) + 1 }}')
            put(f'print(m{n}, len({{{", ".join(x[0] for x in ks)}}}), a{n} in m{n}, {{(1, a{n}): 5}}.get((1, b{n}), 0))',
                '{' + ', '.join(f'{x}: {c}' for x, c in d.items()) + f'}} {len(d)} {text(("bool",), v[0] in d)} {5 if v == w else 0}')
        if e in through:
            put(f'let j{n}: {e} = parse_json(to_json(a{n}))\n    print(j{n} == a{n}, tell{e}(j{n}), to_json(j{n}) == to_json(a{n}), j{n})', f'true {told(t, v)} true {text(t, v)}')
    out.append('}')
    return '\n'.join(out) + '\n', ''.join(x + '\n' for x in want)


randrun.main(program, r'= and i64 %\S+, 7\n', 'numbers in addresses')
