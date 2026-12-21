# Lists the patterns in rules of fields, str(1..20, "..."), of all *.zepto below the folders: python3 patterns.py DIR...
import os, re, sys

found = set()
for root in sys.argv[1:]:
    for d, _, names in os.walk(root):
        for n in names:
            if n.endswith(".zepto"):
                with open(os.path.join(d, n), errors="replace") as f:
                    found.update(re.findall(r'str\(\s*\d*\s*\.\.\s*\d*\s*,\s*("(?:[^"\\\n]|\\.)*")', f.read()))
print("\n".join(sorted(found)))
