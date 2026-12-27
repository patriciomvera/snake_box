#!/usr/bin/env bash
set -euo pipefail
repo="$(git rev-parse --show-toplevel)"
fc=/tmp/odd4214-hf.0oSj396T/run/FC
rev=0fe0fe0f319cd9a26eccb35aaf122b5b177f96e8
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
root=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1
p=checkpoints/c7-shared-profile-coverage/reductions/$root.lean
d="$(mktemp -d /tmp/q7-c7-parser.XXXXXXXX)"
git -C "$repo" show "$rev:$p" > "$d/original.lean"
echo "02faea05d9f73feb84d1708141fbed3ee0cceb1297007ff83f94ecda23dda422  $d/original.lean" | sha256sum -c
python3 -I - "$d" <<'PY'
import pathlib,sys
d=pathlib.Path(sys.argv[1]);s=(d/'original.lean').read_text()
old='(m=0→f (x.val+1)∨f (x.val+65))∧(1<m→¬f (x.val+1)∧¬f (x.val+65)))∧'
new='((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧'
assert s.count(old)==2
s=s.replace(old,new)
(d/'Parent.lean').write_text(s+'\n#print axioms OMA.R_'+sys.argv[0]+'\n' if False else s)
PY
cd "$fc"
echo "C7 exact syntax probe $d"
rc=0; timeout 150 lake env lean -j1 "$d/Parent.lean" > "$d/check.log" 2>&1 || rc=$?
tail -60 "$d/check.log"
echo "C7 PARENT PARSER EXIT=$rc"
exit "$rc"
