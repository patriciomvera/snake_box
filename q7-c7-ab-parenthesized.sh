#!/usr/bin/env bash
# Distinct source: exact parent and model let delimiters only.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
persist=/workspaces/q7-c4-persistent
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0 OMA_LINT_MERGED=1
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
for key in H3 model-A-rejected-277721f8 model-B-rejected-71866f5c model-A-rejected-a7e6759e model-B-rejected-b026d148; do
 (cd "$repo/checkpoints/q7-derived/codespace-c7-receipts/$key"; sha256sum --quiet -c checked.sha256)
done
mapfile -t logs < <(find "$persist" -maxdepth 2 -type f -path '*/c7-h3-repair.*/runner.log' -print)
test "${#logs[@]}" = 1
grep -q '^C7 H3 REPAIR PUBLISHED .* exit=0$' "${logs[0]}"
oldwork="$(awk '/^C7 H3 REPAIR START / {print $(NF-1)}' "${logs[0]}")"
[[ "$oldwork" = /tmp/q7-c7-h3-repair.* && -d "$oldwork/oma" ]]
oldoma="$oldwork/oma"
oldp="$oldwork/source/checkpoints/c7-shared-profile-coverage"
fc=/tmp/odd4214-hf.0oSj396T/run/FC
oldpkg=/tmp/odd4214-hf.0oSj396T/pkg
work="$(mktemp -d /tmp/q7-c7-ab-parenthesized.XXXXXXXX)"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$oldoma" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
(cd "$oldp"; sha256sum --quiet -c SHA256SUMS)
rev=38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then git fetch --no-tags --depth=1 origin "$rev"; fi
test "$(git rev-parse "$rev^{commit}")" = "$rev"
mkdir "$work/source"
git archive "$rev" checkpoints/c7-shared-profile-coverage | tar -xf - -C "$work/source"
p="$work/source/checkpoints/c7-shared-profile-coverage"
echo "593ca7f13d43c7e6b0b3882f108e91a8c197b8c2b69de29085ffcc9d67520bb7  $p/run.sh" | sha256sum -c
(cd "$p"; sha256sum --quiet -c SHA256SUMS)
(cd "$oldoma"; sha256sum --quiet -c "$p/checker.sha256")
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152
cp -a "$oldoma" "$work/oma"
oma="$work/oma"
root=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1
python3 -I - "$oldp" "$p" "$oma" "$work" "$root" <<'PY'
import pathlib,re,sys,hashlib,shutil
old,new,oma,work=map(pathlib.Path,sys.argv[1:5]);root=sys.argv[5]
files={
 f'reductions/{root}.H2.R1.H1.R1.lean':2,
 f'reductions/{root}.H2.R1.H2.R1.lean':2,
 f'proofs/{root}.H2.R1.H1.R1.H2.lean':1,
 f'proofs/{root}.H2.R1.H2.R1.H2.lean':1,
}
for path,n in files.items():
 oldbytes=(old/path).read_bytes();newbytes=(new/path).read_bytes()
 oldtext=oldbytes.decode();newtext,count=re.subn(r'(x\.val\^\^\^y\)\))(\n\s*\(m=0→)',r'\1;\2',oldtext)
 oldcmp='(m=0→f (x.val+1)∨f (x.val+65))∧(1<m→¬f (x.val+1)∧¬f (x.val+65)))∧'
 newcmp='((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧'
 assert count==n and newtext.count(oldcmp)==n,path
 assert newtext.replace(oldcmp,newcmp).encode()==newbytes,path
 assert (oma/path).read_bytes()==oldbytes,path
 dest=work/'prior-syntax'/path;dest.parent.mkdir(parents=True,exist_ok=True)
 shutil.move(oma/path,dest)
 print('Exact syntax-only comparison correction',path,hashlib.sha256(newbytes).hexdigest())
assert (old/f'proofs/{root}.H3.lean').read_bytes()==(new/f'proofs/{root}.H3.lean').read_bytes()
print('Accepted H3 source unchanged')
PY
mv "$oma/c7-profile-verdicts" "$work/prior-verdicts"
(cd "$fc"; python3 -B "$oldpkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo "C7 A/B SYNTAX REPAIR WARM READY $(date -u)"
for parent in "$p/reductions/$root.H2.R1.H1.R1.lean" "$p/reductions/$root.H2.R1.H2.R1.lean"; do
 echo "Exact parent parser gate: $parent"
 (cd "$fc"; timeout 150 lake env lean -j1 "$parent")
done
for key in A B; do
 if [[ "$key" = A ]]; then
  id="$root.H2.R1.H1.R1.H2"; hash=e1d528e3eea25c90c3cfde36eb3c588c37368fc04643dda03ba89fce489f85ed
 else
  id="$root.H2.R1.H2.R1.H2"; hash=455e25c7fac4febc85a27c7ba04ffaa9fc67896c746dfe1c903e64acc6b6977a
 fi
 candidate="proofs/$id.lean"
 echo "$hash  $p/$candidate" | sha256sum -c
 test ! -e "$oma/c7-profile-verdicts/$id.json"
 test "$(df -Pk "$fc" | awk 'END{print $4}')" -gt 2097152
 out="$(mktemp -d "$persist/c7-model-$key.XXXXXXXX")"
 echo "C7 MODEL $key SYNTAX REPAIR BEGIN $(date -u)"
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
