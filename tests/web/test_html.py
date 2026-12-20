"""Where html"..." accepts a value, and where the compiler refuses it with a message that names the fix.
The attacks themselves are in found/07_html_contexts.py; here: templates of real pages must compile.

    python3 tests/web/test_html.py path/to/zepto
"""
import json, os, subprocess, sys, tempfile
from hunt_lib import Checks, args

ACCEPTED = [
    '<a href=\\"/tasks?page={n}\\">next</a>',              # bug 01 of the user project: `=` before a value in quotes
    '<a title=\\"x={s}\\">y</a>',
    '<a href=\\"/ui/projects/{n}?page={n}&sort={s}\\">x</a>',
    '<a href=\\"{s}\\">x</a>',                               # a whole address: escapeURL
    '<a href=\\"mailto:{s}\\">x</a>',
    '<a href=\\"https://x.test/?q={s}\\">x</a>',
    "<a href='{s}'>x</a>",
    '<input type=\\"text\\" value=\\"{s}\\" required>',
    '<input type=checkbox name=\\"done\\" value=\\"{s}\\">',  # unquoted values of other attributes stay allowed
    '<img src=\\"/img/{n}.png\\" alt=\\"{s}\\">',
    '<p>{s} < {s} and {n} > 2</p>',                         # `<` followed by a space is text
    '<!-- {s} -->',
    '<div data-id=\\"{n}\\" class=\\"row {s}\\">{s}</div>',
    '<textarea name=\\"t\\">{s}</textarea>',
    '<title>{s}</title><h1>{s}</h1>',
    '<svg><use xlink:href=\\"#{s}\\"/></svg>',
    '<a title=\\"a > b\\" href=\\"{s}\\">x</a>',            # > inside quotes does not end the tag
    '<a href=\\"{s}{n}\\">x</a>', '<a href=\\"{s}/edit\\">x</a>', '<a href=\\"tel:{s}\\">x</a>',
    '<script src=\\"/static/{s}.js\\"></script>',
    '<textarea><a title=\\"</textarea><p class=\\"{s}\\">{s}</p>',   # tags inside of a textarea are text
    '<p>1 < 2 {s}</p>', '<!doctype html><title>{s}</title>', '<!-- <a href=\\"{s} --><b>{s}</b>',
]

REFUSED = [   # template, words of the message
    ('<div {s}>x</div>', "among the attributes"),
    ('<input type=checkbox {s}>', "among the attributes"),
    ('<{s}>', "name of a tag"),
    ('</{s}>', "name of a tag"),
    ('<a href={s}>x</a>', "needs quotes"),
    ('<a href=\\"javascript:go({s})\\">x</a>', "`javascript:` address"),
    ('<iframe src=\\"data:text/html,{s}\\"></iframe>', "`data:` address"),
    ('<iframe srcdoc=\\"{s}\\"></iframe>', "`srcdoc`"),
    ('<a/onclick=\\"go({s})\\">x</a>', "`onclick`"),
    ('<b onmouseover=\\"f({s})\\">x</b>', "`onmouseover`"),
    ('<span style=\\"color:{s}\\">x</span>', "style attribute"),
    ('<style>p {{ color: {s} }}</style>', "style sheet"),
    ('<script>let x = {s}</script>', "script"),
    ('<script src=\\"{s}\\"></script>', "loads code"), ('<script src=\\"/{s}\\"></script>', "loads code"), ('<base href=\\"{s}\\">', "loads code"),
    ('<b title=\\"x\\"{s}>x</b>', "among the attributes"), ('<a title=\\"a > b\\" {s}>x</a>', "among the attributes"),
    ('<a title=\\"a > b\\" href={s}>x</a>', "needs quotes"),
    ('<a href=\\"{s}', "not closed"), ('<script>', "not closed"), ('<!-- {s}', "not closed"), ('<b>x</b><', "beginning of a tag"),
]


ADDRESSES = [   # template, a, b, what must come out
    ('<a href="{a}{b}">', "java", "script:alert(1)", '<a href="#">'),
    ('<a title="a>b" href="{a}">', "javascript:alert(1)", "", '<a title="a>b" href="#">'),
    ('<a href="{a}:alert(1)">', "javascript", "", '<a href="#alert(1)">'),
    ('<a href="java{a}">', "script:a", "", '<a href="#">'),
    ('<a href="javascript&#{a};alert(1)">', "58", "", '<a href="#">'),
    ('<a href="{a}&#115;cript&colon;a">', "java", "", '<a href="#a">'),
    ('<animate values="{a}">', "/x;javascript:a", "", '<animate values="#">'),
    ('<a href="{a}">', "https://a.test/?x=1&y=2", "", '<a href="https://a.test/?x=1&amp;y=2">'),
    ('<a href="{a}{b}">', "/a", "b:c", '<a href="/ab:c">'),
    ('<a href="{a}">', "tel:+49", "", '<a href="tel:+49">'),
    ('<a href="/x/{a}">', "a:b", "", '<a href="/x/a:b">'),
]


def check(zepto, tpl):
    src = 'route GET "/p" (s: str = "", n: int = 0) -> Html {\n    return html"' + tpl + '"\n}\n\nfn main() {\n    serve(port=8000, data="d")\n}\n'
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "p.zepto")
        open(p, "w").write(src)
        r = subprocess.run([zepto, "check", p], capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_html")
    for tpl in ACCEPTED:
        code, out = check(zepto, tpl)
        c(code == 0, f"accepted: {tpl}", out.strip())
    for tpl, words in REFUSED:
        code, out = check(zepto, tpl)
        c(code != 0 and words in out and "help:" in out and "internal" not in out, f"refused with {words!r}: {tpl}", out.strip())
    # an address is judged as a whole, also if it is put together from several values
    src = "".join(f"fn f{i}(a: str, b: str) -> Html {{ return html{json.dumps(tpl)} }}\n" for i, (tpl, *_) in enumerate(ADDRESSES))
    src += "fn main() {\n" + "".join(f"    print(f{i}({json.dumps(x)}, {json.dumps(y)}))\n" for i, (_, x, y, _) in enumerate(ADDRESSES)) + "}\n"
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "a.zepto")
        open(p, "w").write(src)
        r = subprocess.run([zepto, "run", p], capture_output=True, text=True)
    lines = r.stdout.splitlines()
    c(len(lines) == len(ADDRESSES), "the program with addresses runs", r.stderr)
    for (tpl, _, _, want), got in zip(ADDRESSES, lines):
        c(got == want, f"address: {tpl}", got)
    c.done()


main()
