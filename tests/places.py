#!/usr/bin/env python3
"""Puts the body of `main` of a program into other places of the language, where it has to do the same: the default value of a
parameter, a field or an enum value, a method, an arm of `match`, the key of a sort, ... What a pass of the compiler does not
reach shows here: nothing is said, and the program does something else.
usage: places.py ZEPTO [--all] [--seed N] [FILE.zepto ...]     without files: the programs of this folder, three places for each"""
import concurrent.futures, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
V = 'if place_yes_() {\n%s\n0\n} else { 0 }'
PLACES = {
    'parameter': f'fn place_f_(place_x_: int = {V}) -> int {{ return place_x_ }}\nfn main() {{ place_f_() }}',
    'field': f'struct PlaceS_ {{ place_x_: int = {V} }}\nfn main() {{ PlaceS_() }}',
    'enum value': f'enum PlaceE_ {{ PlaceV_(place_x_: int = {V}) }}\nfn main() {{ let place_v_ = PlaceV_() }}',
    'field, JSON': f'struct PlaceS_ {{ place_x_: int = {V} }}\nfn main() {{ let place_v_: PlaceS_ = parse_json("{{}}") }}',
    'parameter of a method': f'struct PlaceS_ {{ place_n_: int = 0\nfn place_m_(self, place_x_: int = {V}) -> int {{ return place_x_ }} }}\nfn main() {{ PlaceS_().place_m_() }}',
    'method': 'struct PlaceS_ { place_n_: int = 0\nfn place_m_(self) -> int {\n%s\nreturn self.place_n_ } }\nfn main() { PlaceS_().place_m_() }',
    'function value': 'let place_f_: fn() = () => {\n%s\n}\nfn main() { place_f_() }',
    'inner function': 'fn main() {\nfn place_f_() {\n%s\n}\nplace_f_()\n}',
    'argument': f'fn place_f_(a: int, b: int) -> int {{ return a }}\nfn main() {{ place_f_(1, {V}) }}',
    'comprehension': f'fn main() {{ let place_v_ = [({V}) for place_q_ in [0]] }}',
    'key of a sort': 'fn main() { [2, 1].sort(key=place_q_ => { if place_q_ == 2 {\n%s\n}\nreturn 0 }) }',
    'match': 'fn main() { match 3 {\n1 | 2 => { }\nplace_n_ if place_n_ > 2 => {\n%s\n}\n_ => { }\n} }',
    'loop': 'fn main() { for place_i_ in range(3) { if place_i_ == 1 {\n%s\n} } }',
    'condition': f'fn main() {{ while ({V}) == 1 {{ }} }}',
    'f-string': f'fn main() {{ let place_v_ = f"{{place_id_({V})}}" }}',
    'catch': 'fn main() { try { fail("x") } catch place_e_ {\n%s\n} }',
}
# Known: a program whose only parse_json stands in the default value of a parameter or an enum value has no rules and no defaults of fields
# (KNOWN-ISSUES.md, Compiler). To be taken out with that fault.
KNOWN = lambda place, body, rest: place.startswith(('parameter', 'enum value')) and 'parse_json' in body and 'parse_json' not in rest
HELP = '\nfn place_yes_() -> bool { return args() == [] }\nfn place_id_(x: int) -> int { return x }\n'

def split(text):
    """what stands around the body of main, and the body; none if it is not known what a `return` in it leaves"""
    m = re.search(r'^fn main\(\) \{\n(.*?)^\}$', text, re.M | re.S)
    if not m or re.search(r'\breturn\b', m[1]) or 'args()' in text or 'serve(' in text or re.search(r'^\S', m[1], re.M): return None
    return text[:m.start()] + text[m.end():], m[1]

def run(zepto, folder, name, text, stdin):
    f, exe = f'{folder}/{name}.zepto', f'{folder}/{name}'
    with open(f, 'w', encoding='utf8') as out: out.write(text)
    b = subprocess.run([zepto, 'build', f, '-o', exe], capture_output=True, text=True)
    if b.returncode: return 'not built', (re.search(r'error: .*', b.stdout + b.stderr) or [b.stdout + b.stderr])[0]
    try: r = subprocess.run([exe], input=stdin, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired: return 'slow', ''
    finally: os.remove(exe)
    said = re.search(rb'^(runtime )?error: .*', r.stderr, re.M)
    return r.stdout, b'' if r.returncode == 0 else said[0] if said else b'exit %d' % r.returncode

def main():
    args = sys.argv[1:]; every = '--all' in args; seed = 0
    if every: args.remove('--all')
    if '--seed' in args: i = args.index('--seed'); seed = int(args[i + 1]); del args[i:i + 2]
    zepto = os.path.abspath(args[0]); files = args[1:] or sorted(f'{HERE}/{f}' for f in os.listdir(HERE) if f.endswith('.zepto'))
    names = list(PLACES); compared = refused = bad = 0; why = {}
    with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 2))) as pool:
        def one(k):
            with open(files[k], encoding='utf8') as f: text = f.read()
            parts = split(text)
            if not parts: return None
            stdin = files[k][:-6] + '.in'; stdin = open(stdin, 'rb').read() if os.path.exists(stdin) else b''
            want = run(zepto, folder, f'p{k}', text, stdin)
            if want[0] in ('not built', 'slow'): return None
            out = []
            for i in range(len(names)) if every else {(k * 3 + j * 5 + seed) % len(names) for j in range(3)}:
                t = parts[0] + PLACES[names[i]].replace('%s', '\0').replace('\0', parts[1]) + HELP
                if KNOWN(names[i], parts[1], parts[0]): continue
                out.append((files[k], names[i], want, run(zepto, folder, f'p{k}-{i}', t, stdin)))
            return out
        for r in pool.map(one, range(len(files))):
            for f, place, want, got in r or []:
                if got[0] == 'not built' and 'internal' not in got[1]: refused += 1; why.setdefault(got[1][:100], f'{os.path.basename(f)}, {place}'); continue
                compared += 1
                if got == want: continue
                bad += 1; print(f'FAIL {os.path.basename(f)}, main as {place}:', got[1] or next((f'{b!r} instead of {a!r}' for a, b in zip(want[0].split(b'\n'), got[0].split(b'\n')) if a != b), 'another length'))
    if every:
        for w, f in why.items(): print(f'refused: {w} ({f})')
    print(f'{compared} compared, {refused} refused by the compiler, {bad} different')
    sys.exit(bad > 0 or compared == 0)

if __name__ == '__main__': main()
