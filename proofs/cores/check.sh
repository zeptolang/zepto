#!/bin/sh
# check.sh: as proofs/journal/check.sh, for several cores.
cd "$(dirname "$0")" || exit 2
[ ../journal/build/Walk.olean -nt ../journal/Walk.lean ] || (cd ../journal && sh lean.sh Walk.lean) || exit 1
PROOFS="Model Explore Core CoreProof CoreSent CoreTold , Lock Cases Needed Alive + Reclaim Replay ReplayMain tie/History + Commit CommitProof CommitInv CommitSteps CommitKept CommitRight CommitTold CommitAlive CommitAlone CommitCases , CommitNeeded Main" \
MAIN="Walk Model Explore Cases Reclaim Commit CommitCases Main" ELSEWHERE="tests/native/fetch_stored.py mc_store.h tests/workers/explore.py" NAME=Cores OPEN="Cores Cores.Commit" \
SHOW="Broken Commit.Broken Serial= Goes= Orderly= Right Commit.CRules Commit.good Commit.CAct Commit.Lawful Commit.Honest Commit.Reach Commit.Steps Commit.S.yet Commit.CAct.calm Commit.Calm Commit.CAct.own Commit.CAct.alone Commit.Comes Commit.step Commit.Healthy Commit.CAct.steady Commit.Steady Commit.S.ended" \
exec sh ../journal/check.sh "$PWD"
