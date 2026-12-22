#!/bin/sh
# check.sh: as proofs/journal/check.sh (which has to run first: Walk.lean is there), for several cores.
cd "$(dirname "$0")" || exit 2
[ -f ../journal/build/Walk.olean ] || sh ../journal/lean.sh ../journal/Walk.lean || exit 1
PROOFS="Model Explore Core CoreProof CoreSent CoreTold , Lock Cases Needed Alive + Reclaim Commit CommitProof CommitInv CommitSteps CommitKept CommitRight CommitTold CommitAlive CommitCases , CommitNeeded Main" \
MAIN="Walk Model Explore Cases Reclaim Commit CommitCases Main" THEOREMS=54 exec sh ../journal/check.sh "$PWD"
