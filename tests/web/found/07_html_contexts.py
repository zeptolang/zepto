"""html"..." lets values into places where escaping is not enough, and the compiler does not refuse
them. SPEC: "html"..." is an f-string that escapes every inserted value ... In links, addresses that
are not http, https, mailto or relative are removed." Each case passes if the compiler refuses the
template, or the answer to the attack value is harmless."""
import html, re, sys
from urllib.parse import quote
from found import BuildError, Checks, build, service, start, verdict, zepto

CASES = [   # template, attack value, what must not be in the answer (a regular expression on the page)
    ('<div {s}>x</div>', 'onmouseover=alert(1) x', r'<div onmouseover='),            # attribute name
    ('<{s}>', 'img src=x onerror=alert(1)', r'<img src=x onerror='),                   # tag name
    ('<a href=\\"javascript:go({s})\\">x</a>', 'alert(1)', r'javascript:go\(alert'),   # after a scheme in the template
    ('<iframe src=\\"data:text/html,{s}\\"></iframe>', '<script>alert(1)</script>', None),
    ('<iframe srcdoc=\\"{s}\\"></iframe>', '<script>alert(1)</script>', None),         # HTML in an attribute
    ('<object data=\\"{s}\\"></object>', 'javascript:alert(1)', r'data="javascript:'),  # URL attribute not in the list
    ('<svg><a><animate attributeName=\\"href\\" values=\\"{s}\\"/><text>x</text></a></svg>', 'javascript:alert(1)', r'values="javascript:'),
    ('<a/onclick=\\"go({s})\\">x</a>', '1);alert(1);//', r'alert\(1\)'),                # event attribute after /
]
c = Checks("07")
for i, (tpl, attack, bad) in enumerate(CASES):
    src = service(f'route GET "/p" (s: str = "") -> Html {{ return html"{tpl}" }}\n')
    try:
        prog = build(zepto(), src)
    except BuildError as e:
        c("internal compiler error" not in str(e), f"{tpl}: refused cleanly", str(e)[:200]); continue
    s = start(prog)
    page = s.get("/p?s=" + quote(attack)).text
    s.close()
    if bad is None:     # the value must not become markup after the browser decodes the attribute
        ok = "<script" not in html.unescape(page).replace("<iframe", "")
    else:
        ok = not re.search(bad, page)
    c(ok, f"{tpl.replace(chr(92), '')} with {attack!r} is harmless (or refused when compiled)", page)
verdict(c)
