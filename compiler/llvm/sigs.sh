#!/bin/sh
# Writes compiler/llvm/sigs.zepto from native/release_test/sigs.txt (made by release_test/sigs.sh after every change of
# native/rt): Zepto cannot embed a file, so the table of the functions of the runtime is a constant of the program.
#   compiler/llvm/sigs.sh            write it        compiler/llvm/sigs.sh --check    exit 1 if it is not the one of sigs.txt
cd "$(dirname "$0")/../.." || exit 2
python3 - "$1" <<'PY'
import sys
t = open('native/release_test/sigs.txt').read()
s = t.replace('\\', '\\\\').replace('"', '\\"').replace('\t', '\\t').replace('\n', '\\n')
out = ('# The functions of the runtime with their LLVM types and the attributes that clang found by itself when it\n'
       '# compiled them: name, result, parameters, attributes, separated by tabs. Written by compiler/llvm/sigs.sh from\n'
       '# native/release_test/sigs.txt; do not change it by hand.\n'
       'let ll_sig_text = "' + s + '"\n')
if sys.argv[1] == '--check':
    sys.exit(0 if open('compiler/llvm/sigs.zepto').read() == out else 1)
open('compiler/llvm/sigs.zepto', 'w').write(out)
PY
