"""Where html"..." accepts a value, and where the compiler refuses it with a message that names the fix.
The attacks themselves are in found/07_html_contexts.py; here: templates of real pages must compile.

    python3 tests/web/test_html.py path/to/zepto
"""
import os, subprocess, sys, tempfile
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
    c.done()


main()
