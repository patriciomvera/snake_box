#!/usr/bin/env bash
# Only distinct corrected source; rejected ce2e980f candidate remains preserved.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
persist=/workspaces/q7-c4-persistent
work="$(mktemp -d /tmp/q7-c7-h3-repair.XXXXXXXX)"
out="$(mktemp -d "$persist/c7-h3-repair.XXXXXXXX")"
exec > >(tee -a "$out/runner.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0 OMA_LINT_MERGED=1
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
echo "C7 H3 REPAIR START $(date -u) $work $out"
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# Preserve and validate both prior rejected H3 receipt and bounded C5 header gate.
(cd checkpoints/q7-derived/codespace-c7-receipts/H3-rejected-ce2e980f; sha256sum --quiet -c checked.sha256)
(cd checkpoints/q7-derived/codespace-c5-header-gate/c32fc953; sha256sum --quiet -c checked.sha256)
oldwork="$(awk '/^C7 H3 START / {print $(NF-1)}' "$persist/c7-h3.E5L0oQn4/runner.log")"
[[ "$oldwork" = /tmp/q7-c7-h3.* && -d "$oldwork/oma" ]]
oldoma="$oldwork/oma"
fc=/tmp/odd4214-hf.0oSj396T/run/FC
oldpkg=/tmp/odd4214-hf.0oSj396T/pkg
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$oldoma" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
rev=bbd3cfcba34a83e37a418763a1b5cb753415c35d
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then git fetch --no-tags --depth=1 origin "$rev"; fi
test "$(git rev-parse "$rev^{commit}")" = "$rev"
mkdir "$work/source"
git archive "$rev" checkpoints/c7-shared-profile-coverage | tar -xf - -C "$work/source"
p="$work/source/checkpoints/c7-shared-profile-coverage"
echo "593ca7f13d43c7e6b0b3882f108e91a8c197b8c2b69de29085ffcc9d67520bb7  $p/run.sh" | sha256sum -c
(cd "$p"; sha256sum --quiet -c SHA256SUMS)
(cd "$oldoma"; sha256sum --quiet -c "$p/checker.sha256")
root=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1
id="$root.H3"
candidate="proofs/$id.lean"
echo "ce2e980f23fd8f158d4daa3a7d2d8d17dd526d5037b00dd7a33e7d66e997fa6a  $oldoma/$candidate" | sha256sum -c
echo "6a233b06ce1367680f93dd2e7cb57f3aadc5815bd5cc8c44f1e85fa24bb44863  $p/$candidate" | sha256sum -c
# Exact source lineage shared with the unchanged original H3 parent.
python3 -I - "$fc" "$p" "$oldoma" <<'PY'
import hashlib,pathlib,subprocess,sys,re
fc,p,oma=map(pathlib.Path,sys.argv[1:])
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def git(*a):return subprocess.check_output(['git','-C',str(fc),*a])
assert not git('diff','--cached','--name-only')
status=git('status','--porcelain','-uall').decode().splitlines()
assert all(s==' M lakefile.toml' or re.fullmatch(r'\?\? OMAReductions/R_[A-Za-z0-9_]+\.lean',s) for s in status),status[:5]
base=git('show','HEAD:lakefile.toml')
assert hashlib.sha256(base).hexdigest()=='738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c'
suffix=b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
assert (fc/'lakefile.toml').read_bytes() in (base,base+suffix)
allowed={}
for source in [p/'ancestors',p/'reductions']:
 for f in source.glob('*.lean'):
  mod='R_'+re.sub('[^A-Za-z0-9]','_',f.stem)+'.lean'
  allowed[mod]=sha(f)
  assert (oma/'reductions'/f.name).read_bytes()==f.read_bytes(),f
for f in (fc/'OMAReductions').glob('*.lean'):
 assert f.is_file() and not f.is_symlink() and f.name in allowed and sha(f)==allowed[f.name],f
print('Exact warm C7 public ancestors verified')
PY
(cd "$fc"; python3 -B "$oldpkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152
cp -a "$oldoma" "$work/oma"
oma="$work/oma"
mv "$oma/$candidate" "$work/rejected-original.lean"
if [[ -d "$oma/c7-profile-verdicts" ]]; then mv "$oma/c7-profile-verdicts" "$work/prior-verdicts"; fi
echo "C7 H3 REPAIR BEGIN $(date -u)"
rc=0
bash "$p/run.sh" "$oma" "$fc" "$candidate" || rc=$?
test -s "$oma/c7-profile-verdicts/$id.json"
cp "$oma/c7-profile-verdicts/$id.json" "$out/verdict.json"
cp "$oma/c7-profile-verdicts/$id.log" "$out/check.log"
cp "$p/checker.sha256" "$out/checker.sha256"
cp "$p/SHA256SUMS" "$out/source-package.sha256"
printf '%s\n' "$rev" > "$out/source-revision.txt"
printf '%s\n' "$candidate" > "$out/candidate.txt"
printf '%s\n' 6a233b06ce1367680f93dd2e7cb57f3aadc5815bd5cc8c44f1e85fa24bb44863 > "$out/source.sha256"
if [[ "$rc" = 0 ]]; then
 python3 -I - "$out/verdict.json" "$id" "$candidate" <<'PY'
import json,sys,re
v=json.load(open(sys.argv[1]))
assert v['ok'] and v['verdict']=='accepted' and v['problem']==sys.argv[2] and v['file']==sys.argv[3]
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip())) <= {'propext','Classical.choice','Quot.sound'}
print('C7 H3 REPAIR EXACT ACCEPTED',v['problem'])
PY
 dest="$repo/checkpoints/q7-derived/codespace-c7-receipts/H3"
else
 echo "C7 H3 REPAIR UNVERIFIED; preserve exact receipt, no retry"
 dest="$repo/checkpoints/q7-derived/codespace-c7-receipts/H3-rejected-6a233b06"
fi
(cd "$out"; sha256sum verdict.json check.log checker.sha256 source-package.sha256 source-revision.txt candidate.txt source.sha256 > checked.sha256; sha256sum -c checked.sha256)
test ! -e "$dest"
mkdir -p "$dest"
cp "$out/"{verdict.json,check.log,checker.sha256,source-package.sha256,source-revision.txt,candidate.txt,source.sha256,checked.sha256} "$dest/"
(cd "$dest"; sha256sum -c checked.sha256)
git add -- "$dest"
git commit -m "Record exact C7 H3 corrected checker exit $rc [skip ci]"
git push origin HEAD:q7-codespace-c4
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/q7-codespace-c4 | cut -f1)"
echo "C7 H3 REPAIR PUBLISHED $(git rev-parse HEAD) exit=$rc"
exit "$rc"
