#!/usr/bin/env bash
# A/B model existence only; no archived LRAT regeneration or UNSAT claims.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
persist=/workspaces/q7-c4-persistent
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0 OMA_LINT_MERGED=1
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
h3="$repo/checkpoints/q7-derived/codespace-c7-receipts/H3"
(cd "$h3"; sha256sum --quiet -c checked.sha256)
python3 -I - "$h3/verdict.json" <<'PY'
import sys,json
v=json.load(open(sys.argv[1]))
assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log'] and 'sorryAx' not in v['log']
PY
mapfile -t logs < <(find "$persist" -maxdepth 2 -type f -path '*/c7-h3-repair.*/runner.log' -print)
test "${#logs[@]}" = 1
grep -q '^C7 H3 REPAIR PUBLISHED .* exit=0$' "${logs[0]}"
work="$(awk '/^C7 H3 REPAIR START / {print $(NF-1)}' "${logs[0]}")"
[[ "$work" = /tmp/q7-c7-h3-repair.* && -d "$work/oma" ]]
oma="$work/oma"
p="$work/source/checkpoints/c7-shared-profile-coverage"
fc=/tmp/odd4214-hf.0oSj396T/run/FC
oldpkg=/tmp/odd4214-hf.0oSj396T/pkg
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$oma" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
echo "593ca7f13d43c7e6b0b3882f108e91a8c197b8c2b69de29085ffcc9d67520bb7  $p/run.sh" | sha256sum -c
(cd "$p"; sha256sum --quiet -c SHA256SUMS)
(cd "$oma"; sha256sum --quiet -c "$p/checker.sha256")
(cd "$fc"; python3 -B "$oldpkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
root=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1
rev=bbd3cfcba34a83e37a418763a1b5cb753415c35d
echo "C7 A/B WARM READY $(date -u)"
for key in A B; do
 if [[ "$key" = A ]]; then
  id="$root.H2.R1.H1.R1.H2"; hash=277721f834081a84e9977c4b5e60672501949718806de328412bcd17574d927b
 else
  id="$root.H2.R1.H2.R1.H2"; hash=71866f5cb8c2f4f50497aef06bd557d016718eadf58253952847bedddd9207b5
 fi
 candidate="proofs/$id.lean"
 echo "$hash  $p/$candidate" | sha256sum -c
 test ! -e "$oma/c7-profile-verdicts/$id.json"
 test "$(df -Pk "$fc" | awk 'END{print $4}')" -gt 2097152
 out="$(mktemp -d "$persist/c7-model-$key.XXXXXXXX")"
 echo "C7 MODEL $key BEGIN $(date -u)"
 rc=0
 bash "$p/run.sh" "$oma" "$fc" "$candidate" || rc=$?
 test -s "$oma/c7-profile-verdicts/$id.json"
 cp "$oma/c7-profile-verdicts/$id.json" "$out/verdict.json"
 cp "$oma/c7-profile-verdicts/$id.log" "$out/check.log"
 cp "$p/checker.sha256" "$out/checker.sha256"
 cp "$p/SHA256SUMS" "$out/source-package.sha256"
 printf '%s\n' "$rev" > "$out/source-revision.txt"
 printf '%s\n' "$candidate" > "$out/candidate.txt"
 printf '%s\n' "$hash" > "$out/source.sha256"
 if [[ "$rc" = 0 ]]; then
  python3 -I - "$out/verdict.json" "$id" "$candidate" <<'PY'
import json,sys,re
v=json.load(open(sys.argv[1]))
assert v['ok'] and v['verdict']=='accepted' and v['problem']==sys.argv[2] and v['file']==sys.argv[3]
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip())) <= {'propext','Classical.choice','Quot.sound'}
print('C7 MODEL EXACT ACCEPTED',v['problem'])
PY
  dest="$repo/checkpoints/q7-derived/codespace-c7-receipts/model-$key"
 else
  dest="$repo/checkpoints/q7-derived/codespace-c7-receipts/model-$key-rejected-${hash:0:8}"
  echo "C7 MODEL $key UNVERIFIED; preserve exact result, no repeat"
 fi
 (cd "$out"; sha256sum verdict.json check.log checker.sha256 source-package.sha256 source-revision.txt candidate.txt source.sha256 > checked.sha256; sha256sum -c checked.sha256)
 test ! -e "$dest"
 mkdir -p "$dest"
 cp "$out/"{verdict.json,check.log,checker.sha256,source-package.sha256,source-revision.txt,candidate.txt,source.sha256,checked.sha256} "$dest/"
 (cd "$dest"; sha256sum -c checked.sha256)
 git add -- "$dest"
 git commit -m "Record exact C7 model $key checker exit $rc [skip ci]"
 git push origin HEAD:q7-codespace-c4
 test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/q7-codespace-c4 | cut -f1)"
 echo "C7 MODEL $key PUBLISHED $(git rev-parse HEAD) exit=$rc"
done
echo 'C7 A/B DONE'
