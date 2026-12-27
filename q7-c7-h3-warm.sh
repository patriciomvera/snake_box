#!/usr/bin/env bash
# Reuse the C4 exact warmed FC cache without repeating any C4 proof.
# No source/checker changes, upstream submission, new compute or private data.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test -z "$(git status --porcelain)"
persist=/workspaces/q7-c4-persistent
work="$(mktemp -d /tmp/q7-c7-h3.XXXXXXXX)"
out="$(mktemp -d "$persist/c7-h3.XXXXXXXX")"
exec > >(tee -a "$out/runner.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0 OMA_LINT_MERGED=1
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
echo "C7 H3 START $(date -u) $work $out"
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# All four prior C4 receipts are persisted and independently verified.
for key in odd4_delivery42144323 odd4_delivery42144324 odd4_delivery4214434 odd4_delivery4214443; do
  d="$repo/checkpoints/q7-derived/codespace-c4-receipts/$key"
  (cd "$d"; sha256sum --quiet -c checked.sha256)
done
mapfile -t logs < <(find "$persist" -maxdepth 2 -type f -path '*/shard-a.*/runner.log' -print)
test "${#logs[@]}" = 1
c4log="${logs[0]}"
grep -q '^C4 SHARD A FINISHED ' "$c4log"
pkgbase="$(awk '$1 == "HF" && $2 == "WORK" {print $3}' "$c4log")"
c4work="$(awk '/^C4 SHARD A START / {print $(NF-1)}' "$c4log")"
[[ "$pkgbase" = /tmp/odd4214-hf.* && -d "$pkgbase/pkg" && "$c4work" = /tmp/q7-c4-shard-a.* && -d "$c4work" ]]
pkg="$pkgbase/pkg"
run="$pkgbase/run"
fc="$run/FC"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
echo "598289326294e241e67d1ab232cf197880bbe080ec2febdd0d8b77b0a13fcbe0  $c4work/hf-4214.sh" | sha256sum -c
sed -n '/^clean_generated() {$/,/^}$/p' "$c4work/hf-4214.sh" > "$work/clean.sh"
test -s "$work/clean.sh"
source "$work/clean.sh"
clean_generated odd4_delivery4214443
test -z "$(git -C "$fc" status --porcelain)"
(cd "$fc"; python3 -B "$pkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo 'C7 H3 WARM FC READY'
receipt="$(find "$run" -type f -path '*/odd4_delivery4214443/checked.sha256' -print -quit)"
test -n "$receipt"
src="$(dirname "$receipt")"
(cd "$src"; sha256sum --quiet -c checked.sha256)
test "$(git -C "$src/oma" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152
cp -a "$src/oma" "$work/oma"
oma="$work/oma"
rev=b96eb474d1d974fd412dfb70e9bff327237544d8
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then git fetch --no-tags --depth=1 origin "$rev"; fi
test "$(git rev-parse "$rev^{commit}")" = "$rev"
mkdir "$work/source"
git archive "$rev" checkpoints/c7-shared-profile-coverage | tar -xf - -C "$work/source"
p="$work/source/checkpoints/c7-shared-profile-coverage"
echo "593ca7f13d43c7e6b0b3882f108e91a8c197b8c2b69de29085ffcc9d67520bb7  $p/run.sh" | sha256sum -c
(cd "$p"; sha256sum --quiet -c SHA256SUMS)
(cd "$oma"; sha256sum --quiet -c "$p/checker.sha256")
root=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1
id="$root.H3"
candidate="proofs/$id.lean"
echo "ce2e980f23fd8f158d4daa3a7d2d8d17dd526d5037b00dd7a33e7d66e997fa6a  $p/$candidate" | sha256sum -c
test ! -e "$oma/c7-profile-verdicts/$id.json"
echo "C7 H3 BEGIN $(date -u)"
if ! bash "$p/run.sh" "$oma" "$fc" "$candidate"; then
  echo "C7 H3 UNVERIFIED; retain exact failure, no retry"
  if [[ -f "$oma/c7-profile-verdicts/$id.json" ]]; then cp "$oma/c7-profile-verdicts/$id.json" "$out/verdict.json"; fi
  if [[ -f "$oma/c7-profile-verdicts/$id.log" ]]; then cp "$oma/c7-profile-verdicts/$id.log" "$out/check.log"; fi
  exit 2
fi
python3 -I - "$oma/c7-profile-verdicts/$id.json" "$id" "$candidate" <<'PY'
import json,sys,re
v=json.load(open(sys.argv[1]))
assert v['ok'] and v['verdict']=='accepted' and v['problem']==sys.argv[2] and v['file']==sys.argv[3]
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip())) <= {'propext','Classical.choice','Quot.sound'}
print('C7 H3 EXACT ACCEPTED',v['problem'])
PY
cp "$oma/c7-profile-verdicts/$id.json" "$out/verdict.json"
cp "$oma/c7-profile-verdicts/$id.log" "$out/check.log"
cp "$p/checker.sha256" "$out/checker.sha256"
cp "$p/SHA256SUMS" "$out/source-package.sha256"
printf '%s\n' "$rev" > "$out/source-revision.txt"
printf '%s\n' "$candidate" > "$out/candidate.txt"
(cd "$out"; sha256sum verdict.json check.log checker.sha256 source-package.sha256 source-revision.txt candidate.txt > checked.sha256; sha256sum -c checked.sha256)
dest="$repo/checkpoints/q7-derived/codespace-c7-receipts/H3"
mkdir -p "$dest"
cp "$out/"{verdict.json,check.log,checker.sha256,source-package.sha256,source-revision.txt,candidate.txt,checked.sha256} "$dest/"
(cd "$dest"; sha256sum -c checked.sha256)
git add -- "$dest"
git commit -m "Record exact C7.H2.H2 H3 checker receipt [skip ci]"
if git push origin "HEAD:$branch"; then
  test "$(git rev-parse HEAD)" = "$(git ls-remote origin "refs/heads/$branch" | cut -f1)"
  echo "C7 H3 PUBLISHED $(git rev-parse HEAD)"
else
  echo "C7 H3 PUSH BLOCKED; checked receipt durable at $out"
fi
echo "C7 H3 FINISHED $(date -u)"
