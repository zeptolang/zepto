"""Does `zcheck` say no? If the program that the other tests run accepted everything, they would all pass.

usage: refuses.py        (ZCHECK: another checker)

The functions of tests/example/ must be accepted as they are. With one thing changed that makes them wrong, each must be refused: another
instruction before `optimize`, another word of the machine code, a function that is not whole, none at all. Exit status 1 otherwise."""
import glob, os, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
ZCHECK = os.environ.get("ZCHECK") or os.path.join(here, "..", ".lake", "build", "bin", "zcheck")


def code(text, k, bit):
    """Word (or byte) k of the machine code with this bit changed."""
    m = re.search(r"^code (.*)$", text, re.M)
    words = m[1].split()
    words[k] = str(int(words[k]) ^ 1 << bit)
    return text[:m.start(1)] + " ".join(words) + " " + text[m.end(1):]


def once(text, old, new):
    if old not in text: sys.exit(f"tests/example: no line {old!r}")
    return text.replace(old, new, 1)


def main():
    wrong, n = [], 0
    with tempfile.TemporaryDirectory(prefix="refuses-") as tmp:
        def says(text):
            path = os.path.join(tmp, "f.dump")
            open(path, "w").write(text)
            r = subprocess.run([ZCHECK, path], capture_output=True, text=True)
            return r.returncode
        for path in sorted(glob.glob(os.path.join(here, "example", "*.dump"))):
            text, name = open(path).read(), os.path.basename(path)
            if says(text) != 0: wrong.append(f"{name} as it is: refused")
            k = len(re.search(r"^code (.*)$", text, re.M)[1].split())
            changed = {
                "a difference instead of a sum": once(text, "\naddv ", "\nsubv "),
                "a call to another function": re.sub(r"^(rel \d+ \d+) f_\w+", r"\1 f_other", text, count=1, flags=re.M),
                "another line of an error": re.sub(r"^line (\d+) (\d+)", lambda m: f"line {m[1]} {int(m[2]) + 1}", text, count=1, flags=re.M),
                "the function is not whole": once(text, "\nend", ""),
                "nothing": "",
            }
            if "\nrel " in text and changed["a call to another function"] == text: del changed["a call to another function"]  # `leaf` calls none
            for at in range(8): changed[f"word {at * k // 8} of the code"] = code(text, at * k // 8, 0)
            for what, t in changed.items():
                n += 1
                if says(t) != 1: wrong.append(f"{name}, {what}: not refused")
    for w in wrong: print(w)
    print(f"{n} wrong dumps, {len(wrong)} not as they should be")
    sys.exit(1 if wrong or not n else 0)


if __name__ == "__main__":
    main()
