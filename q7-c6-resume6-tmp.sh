#!/usr/bin/env bash
# Resume exactly six disjoint registered C6 checks; previous first memory rejection preserved, no repeat. No cold build, no new OMA fetch, no submit.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
original="/workspaces/snake_box"
test -d "$original/.git"
[[ "$repo" == /tmp/q7c6 ]] || { echo "Run only inside exact isolated native sparse clone /tmp/q7c6"; exit 9; }
test "$(git branch --show-current)" = q7-codespace-check
test -z "$(git diff --cached --name-only)"
pkg_orig="$original/checkpoints/q7-terminal"
keylist=(pair6_delivery2411113111113 pair6_delivery24111131112 pair6_delivery2411113112 pair6_delivery2411113113 pair6_delivery23111112 pair6_delivery24111112)
old="$HOME/q7-codespace-work"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0 TMPDIR=/tmp
test -d "$pkg_orig"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null || pgrep -f '[b]ash q7-c6-resume8.sh|[b]ash q7-c6-native8.sh|[b]ash q7-c6-local-oma.sh|[b]ash q7-c6-oldstore7-early.sh' >/dev/null; then echo 'Another existing C6 checker active; do not interrupt'; exit 9; fi
# Existing clean materialized upstream source required, with every exact pinned object.
export GIT_NO_LAZY_FETCH=1
source_tree=''
shopt -s nullglob
for c in "$old"/result.*/oma /tmp/q7-c6-native.*/result.*/oma /tmp/q7-c6-next7.*/result.*/oma; do
  [[ -d "$c/.git" ]] || continue
  [[ "$(git -C "$c" rev-parse HEAD 2>/dev/null)" == 26b4f6bc54ca49aa93a9f51111849daac01d9519 ]] || continue
  [[ -z "$(git -C "$c" status --porcelain)" ]] || continue
  if python3 -I - "$pkg_orig" "$c" <<'PY'
import pathlib,hashlib,subprocess,sys
pkg,oma=map(pathlib.Path,sys.argv[1:]);tip=(pkg/'oma-main.txt').read_text().strip();n=0
for line in (pkg/'oma-objects.txt').read_text().splitlines():
 blob,digest,path=line.split();assert hashlib.sha256((oma/path).read_bytes()).hexdigest()==digest,path
 assert subprocess.check_output(['git','-C',str(oma),'rev-parse',tip+':'+path],text=True).strip()==blob,path
 n+=1
assert n==15
print('Exact local pin objects verified',n)
PY
  then source_tree="$c";break;fi
done
test -n "$source_tree" || { echo 'No exact local pinned materialized OMA checkout; no fresh fetch'; exit 9; }
export OMA_PINNED_LOCAL="$source_tree"
echo "Reuse exact OMA $source_tree"
work=''
for w in /tmp/q7-c6-native.* /tmp/q7-c6-next7.*; do
 [[ -d "$w/FC/.lake" ]] || continue
 [[ "$(git -C "$w/FC" rev-parse HEAD 2>/dev/null)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]] || continue
 work="$w";break
done
if [[ -z "$work" ]]; then
 test -d "$old/FC/.lake"
 test "$(git -C "$old/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
 need="$(du -sk "$old/FC" | cut -f1)"
 avail="$(df -Pk /tmp | awk 'END{print $4}')"
 ((avail > need+2097152)) || { echo 'Native tmp insufficient for exact warm FC copy'; exit 8; }
 work="$(mktemp -d /tmp/q7-c6-next7.XXXXXXXX)"
 cp -a --reflink=auto "$old/FC" "$work/FC"
fi
echo "Reuse existing native FC $work"
export WORK="$work"
df -h "$work"
(( $(df -Pk "$work" | awk 'END{print $4}') > 1048576 )) || exit 8
fc="$work/FC"
st="$(git -C "$fc" status --porcelain)"
if [[ -n "$st" ]]; then
 if printf '%s\n' "$st" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/|\?\? OMASubmission_2\.(lean|stderr))$' | grep -q .; then echo "$st";exit 8;fi
 save="$(mktemp -d "$work/generated.XXXXXXXX")"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for dir in OMAReductions OMAStatements; do [[ ! -d "$fc/$dir" ]] || mv "$fc/$dir" "$save/$dir";done
 for gen in OMASubmission_2.lean OMASubmission_2.stderr; do
  [[ -e "$fc/$gen" ]] || continue
  [[ -f "$fc/$gen" && ! -L "$fc/$gen" ]] || { echo "Unexpected nonregular generated $gen";exit 8; }
  mv "$fc/$gen" "$save/$gen"
 done
 (cd "$save" && find . -type f ! -name GENERATED.sha256 -print0 | sort -z | xargs -0 -r sha256sum > GENERATED.sha256 && sha256sum --quiet -c GENERATED.sha256)
 echo "Preserved generated checker state $save"
 test -z "$(git -C "$fc" status --porcelain)"
fi
(cd "$fc" && sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
python3 -B "$pkg_orig/pins.py"
lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox
)


# Recover only the known local unpushed accepted pair6_delivery3 receipt; preserve original tree.
oldreceipt="$original/checkpoints/q7-derived/codespace-receipts/pair6_delivery3"
newreceipt="$repo/checkpoints/q7-derived/codespace-receipts/pair6_delivery3"
oldraw=""
for d in "$old"/result.*/pair6_delivery3 /tmp/q7-c6-native.*/result.*/pair6_delivery3;do [[ ! -f "$d/checked.sha256" ]] || { oldraw="$d";break; };done
if [[ -n "$oldraw" && -f "$oldreceipt/checked.sha256" ]] && ! git cat-file -e "HEAD:checkpoints/q7-derived/codespace-receipts/pair6_delivery3/checked.sha256" 2>/dev/null;then
  (cd "$oldreceipt" && sha256sum --quiet -c checked.sha256)
  python3 -I - "$pkg_orig" "$oldreceipt" "$oldraw" <<'PY'
import json,pathlib,hashlib,re,sys
p,d,raw=map(pathlib.Path,sys.argv[1:]);c=json.loads((p/'cases.json').read_text())['pair6_delivery3'];v=json.loads((d/'verdict.json').read_text());t=json.loads((d/'tests/lint.json').read_text())
assert c['sha256']=='8068c94fa2f230a26ec690fe0b6cfa996ef160142ce40918cb7b3361125831ce' and hashlib.sha256((p/c['file']).read_bytes()).hexdigest()==c['sha256']
assert v['ok'] and v['verdict']=='accepted' and v['file']==c['file'] and 'OMA guard: ok' in v['log']
assert all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v['log']);assert m and set(re.split(r',\s*',m[1].strip()))<= {'propext','Classical.choice','Quot.sound'}
assert (raw/'checked.sha256').read_bytes()==(d/'checked.sha256').read_bytes()
assert hashlib.sha256((raw/'oma'/c['file']).read_bytes()).hexdigest()==c['sha256']
for f in c['inputs']:assert hashlib.sha256((raw/'oma'/'reductions'/pathlib.Path(f).name).read_bytes()).hexdigest()==hashlib.sha256((p/f).read_bytes()).hexdigest()
print('Recovered exact accepted local pair6_delivery3 receipt with original raw source/ordered ancestors')
PY
  mkdir -p "$newreceipt/tests"
  cp "$oldreceipt/"{checked.sha256,check.log,lint.log,verdict.json} "$newreceipt/"
  cp "$oldreceipt/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$newreceipt/tests/"
  (cd "$newreceipt" && sha256sum --quiet -c checked.sha256)
  git add --sparse -- "$newreceipt"
  git commit -m "Recover exact accepted C6 pair6_delivery3 receipt from original Codespace [skip ci]"
  git push origin HEAD:q7-codespace-check || echo "PUSH blocked; exact local Git receipt preserved"
fi

# Exact registered terminal cases only; no new math, no changed checker.
pkg="$(mktemp -d "$work/native7-pkg.XXXXXXXX")"
python3 -I - "$pkg_orig" "$pkg" "$original" <<'PY'
import pathlib,sys,hashlib,json,subprocess,shutil
src,pkg,repo=map(pathlib.Path,sys.argv[1:])
expected="{\"pair6_delivery2411113111112\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean\",\"sha256\":\"1b5ed909ae6ead214b5119e2a1c889eb55a61ecc5060cb572bdf3bb11d672faf\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery2411113111113\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean\",\"sha256\":\"00ab0788351b1f049d9af58e471dd634701e81619f83cb43a37a7b2175135ea2\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery24111131112\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.lean\",\"sha256\":\"f02f31cd072dcf0088a377d76d7c36145f5de6f2213a502c3ddfce20698b5f51\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery2411113112\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.lean\",\"sha256\":\"8e5f8ded134cec75df412a0c8c41aca47b6a0050d930c01d97bdc45dc05e63d7\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery2411113113\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3.lean\",\"sha256\":\"7ee7fcc32307e2f602d26f57064ffcd293cd7b6ffd9e738c7d535ecc9d5ffbe5\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery23111112\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean\",\"sha256\":\"aaa339c432159f487679395ebaffcc7fb570e0bf7ab78bbeb4dbf5bc3f861196\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0},\"pair6_delivery24111112\":{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2\",\"file\":\"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean\",\"sha256\":\"e2a31b772c6f15f8161a41bbecd7652090b91a745a28a06dbb11cf330a829916\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\"],\"subgoals\":0}}"
expected=json.loads(expected)
reg=json.loads((src/'cases.json').read_text())
assert len(expected)==7
for k,v in expected.items():
 assert v==reg[k] and v['subgoals']==0,k
 for f in [v['file'],*v['inputs']]:
  b=(src/f).read_bytes()
  assert b==subprocess.check_output(['git','-C',str(repo),'show','5e5861fdc7a457a9d6c18df71a4e396b6a288353:checkpoints/q7-terminal/'+f]),f
  dst=pkg/f;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
 assert hashlib.sha256((src/v['file']).read_bytes()).hexdigest()==v['sha256'],k
for f in ['check-leaves.sh','validate.py','oma-main.txt','oma-objects.txt','fetch-inputs.py','pins.py']:
 shutil.copyfile(src/f,pkg/f)
(pkg/'cap3.sh').write_text("set -euo pipefail\ncg=\"/sys/fs/cgroup$(awk -F: '$1==\"0\"{print $3}' /proc/self/cgroup)\"\ntest \"$(cat \"$cg/memory.max\")\" = 12884901888\ntest \"$(cat \"$cg/memory.swap.max\")\" = 0\necho \"Scope limit $(cat \"$cg/memory.max\")\"\n(while sleep 45; do echo \"Scope sample $(cat \"$cg/memory.current\") $(cat \"$cg/memory.peak\")\"; done) & monitor=$!\nreport() { kill \"$monitor\" || true; echo \"Scope peak $(cat \"$cg/memory.peak\")\"; cat \"$cg/memory.events\"; }\ntrap report EXIT\n/usr/bin/time -v bash check-leaves.sh check \"$WORK\"\n")
assert hashlib.sha256((pkg/'validate.py').read_bytes()).hexdigest()=='df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1'
f=pkg/'check-leaves.sh';s=f.read_text();assert hashlib.sha256(s.encode()).hexdigest()=='83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8'
start=s.index('  git init -q "$oma"');end=s.index('source_tree=$oma',start)+len('source_tree=$oma')
new=s[:start]+'source_tree="$OMA_PINNED_LOCAL"\n  test -d "$source_tree/.git"\n  test "$(git -C "$source_tree" rev-parse HEAD)" = "$OMA_LINT_BASE"\n  test -z "$(git -C "$source_tree" status --porcelain)"'+s[end:]
f.write_text(new); print('TRANSPORT ONLY ADAPTER',hashlib.sha256(s.encode()).hexdigest(),hashlib.sha256(new.encode()).hexdigest())
(pkg/'cases.json').write_text(json.dumps(expected,sort_keys=True)+'\n')
(pkg/'SHA256SUMS').write_text(''.join(hashlib.sha256(x.read_bytes()).hexdigest()+'  '+str(x.relative_to(pkg))+'\n' for x in sorted(pkg.rglob('*')) if x.is_file() and x.name!='SHA256SUMS'))
print('Exact seven sources and ordered ancestry verified')
PY
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS && bash -n check-leaves.sh)

for key in "${keylist[@]}"; do
  export GROUP="$key"
  cd "$repo"
  evidence="$repo/checkpoints/q7-derived/codespace-receipts/$key"
  if [[ -f "$original/checkpoints/q7-derived/codespace-receipts/$key/checked.sha256" ]];then
    (cd "$original/checkpoints/q7-derived/codespace-receipts/$key" && sha256sum --quiet -c checked.sha256)
    echo "SKIP recovered existing original workspace exact receipt $key";continue
  fi
  if git -C "$repo" cat-file -e "HEAD:checkpoints/q7-derived/codespace-receipts/$key/checked.sha256" 2>/dev/null;then
    echo "SKIP already durable remote exact receipt $key";continue
  fi
  if [[ -f "$evidence/checked.sha256" ]];then
    (cd "$evidence" && sha256sum --quiet -c checked.sha256)
    echo "SKIP exact prior Git receipt $key"; continue
  fi
  if [[ -f "$evidence/NO_ACCEPTANCE.txt" || -f "$evidence-native7-unverified/NO_ACCEPTANCE.txt" ]];then echo "SKIP exact prior rejected source $key";continue;fi
  prior=''
  for d in "$old"/result.*/"$key" /tmp/q7-c6-native.*/result.*/"$key" /tmp/q7-c6-next7.*/result.*/"$key"; do
    [[ -d "$d" ]] || continue
    if [[ -f "$d/verdict.json" ]]; then
      if [[ ! -f "$d/checked.sha256" ]]; then
        echo "Existing raw verdict without receipt for $key; inspect, don't repeat"
        prior=blocked;break
      fi
      (cd "$d" && sha256sum --quiet -c checked.sha256)
      prior="$d";break
    fi
  done
  if [[ "$prior" == blocked ]]; then continue;fi
  if [[ -n "$prior" ]];then
    echo "RECOVER exact prior verified $key $prior"
    dest="$prior"
  else
    live="$(for state in queued in_progress; do gh api --paginate "/repos/patriciomvera/snake_box/actions/runs?per_page=100&status=$state" --jq '.workflow_runs[].id'; done)" || exit 9
    active=0
    for run in $live; do
      names="$(gh api --paginate "/repos/patriciomvera/snake_box/actions/runs/$run/jobs?per_page=100" --jq '.jobs[] | select(.status!="completed" or .conclusion=="success") | .name')" || exit 9
      if grep -Fxq "verify ($key)" <<<"$names" || grep -Fxq "$key" <<<"$names"; then active=1;break;fi
    done
    if [[ "$active" == 1 ]];then echo "SKIP current active group $key";continue;fi
    (( $(df -Pk "$work" | awk 'END{print $4}') > 2097152 )) || { echo "STOP: <2GiB free"; exit 8; }
    st="$(git -C "$fc" status --porcelain)"
if [[ -n "$st" ]]; then
 if printf '%s\n' "$st" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/|\?\? OMASubmission_2\.(lean|stderr))$' | grep -q .; then echo "$st";exit 8;fi
 save="$(mktemp -d "$work/generated.XXXXXXXX")"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for dir in OMAReductions OMAStatements; do [[ ! -d "$fc/$dir" ]] || mv "$fc/$dir" "$save/$dir";done
 for gen in OMASubmission_2.lean OMASubmission_2.stderr; do
  [[ -e "$fc/$gen" ]] || continue
  [[ -f "$fc/$gen" && ! -L "$fc/$gen" ]] || { echo "Unexpected nonregular generated $gen";exit 8; }
  mv "$fc/$gen" "$save/$gen"
 done
 (cd "$save" && find . -type f ! -name GENERATED.sha256 -print0 | sort -z | xargs -0 -r sha256sum > GENERATED.sha256 && sha256sum --quiet -c GENERATED.sha256)
 echo "Preserved generated checker state $save"
 test -z "$(git -C "$fc" status --porcelain)"
fi
    echo "BEGIN $key $(date -u)"
cd "$pkg"
set +e
if command -v systemd-run >/dev/null && sudo -n systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- true;then
 sudo -n --preserve-env=WORK,GROUP,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GH_TOKEN,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash cap3.sh 2>&1 | tee "$work/native7-$key-check.log"
 rc=$?
else
 # Devcontainers may not expose systemd; conservative summed RSS watchdog for this exact launched process tree only.
 python3 -I - "$pkg" "$work" <<'PY' 2>&1 | tee "$work/native7-$key-check.log"
import pathlib,subprocess,os,signal,sys,time
pkg,work=map(pathlib.Path,sys.argv[1:]);p=subprocess.Popen(['bash',str(pkg/'check-leaves.sh'),'check',str(work)],start_new_session=True)
cap=12*1024*1024;peak=0
print('External process-tree summed RSS cap KiB',cap,flush=True)
def rss_total():
 parents={};sizes={}
 for q in pathlib.Path('/proc').iterdir():
  if not q.name.isdigit():continue
  try:
   vals=dict((a.split(':',1)[0],a.split(':',1)[1].strip())for a in (q/'status').read_text().splitlines()if ':'in a)
   parents[int(q.name)]=int(vals.get('PPid','0'));sizes[int(q.name)]=int(vals.get('VmRSS','0').split()[0])
  except (FileNotFoundError,PermissionError,ValueError,IndexError):pass
 descendants={p.pid}
 while True:
  add={i for i,pp in parents.items()if pp in descendants}
  if add<=descendants:break
  descendants|=add
 return sum(sizes.get(i,0)for i in descendants)
while p.poll() is None:
 v=rss_total();peak=max(peak,v)
 if v>cap:
  print('Conservative RSS limit exceeded, terminating only our exact checker',v,flush=True)
  os.killpg(p.pid,signal.SIGTERM)
  try:p.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
  print('Peak summed RSS KiB',peak,flush=True);sys.exit(137)
 time.sleep(1)
print('Peak summed RSS KiB',peak,flush=True);sys.exit(p.returncode)
PY
 rc=$?
fi
set -e

    echo "END $key exit=$rc $(date -u)"
    if ((rc!=0));then
      dest=''
      for d in "$work"/result.*/"$key";do [[ ! -d "$d" ]] || dest="$d";done
      reject="$repo/checkpoints/q7-derived/codespace-receipts/$key-native7-unverified"
      mkdir -p "$reject/tests"
      printf 'Exact source not accepted; exit %s\n' "$rc" > "$reject/NO_ACCEPTANCE.txt"
      cp "$work/native7-$key-check.log" "$reject/scope.log"
      if [[ -n "$dest" ]];then
        for f in check.log lint.log verdict.json;do [[ ! -f "$dest/$f" ]] || cp "$dest/$f" "$reject/";done
        for f in identifier ancestors.json lint.json lineage.json candidate;do [[ ! -f "$dest/tests/$f" ]] || cp "$dest/tests/$f" "$reject/tests/";done
      fi
      cd "$repo";git add --sparse -- "$reject";git commit -m "Preserve exact $key unverified Codespace checker result [skip ci]" || true
      git push origin HEAD:q7-codespace-check || echo "PUSH blocked; exact local Git commit preserved"
      continue
    fi
    mapfile -t receipts < <(find "$work" -type f -path "*/$key/checked.sha256")
    test "${#receipts[@]}" = 1
    dest="$(dirname "${receipts[0]}")"
  fi
  (cd "$dest" && sha256sum --quiet -c checked.sha256)
  python3 -I - "$pkg" "$dest" "$key" <<'PY'
import json,pathlib,hashlib,re,sys
p,d=map(pathlib.Path,sys.argv[1:3]);c=json.loads((p/'cases.json').read_text())[sys.argv[3]];v=json.loads((d/'verdict.json').read_text());t=json.loads((d/'tests/lint.json').read_text())
assert v['ok'] and v['verdict']=='accepted' and v['file']==c['file'] and 'OMA guard: ok' in v['log']
assert all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v['log']);assert m and set(re.split(r',\s*',m[1].strip()))<= {'propext','Classical.choice','Quot.sound'}
assert hashlib.sha256((d/'oma'/c['file']).read_bytes()).hexdigest()==c['sha256']
for f in c['inputs']:assert hashlib.sha256((d/'oma'/'reductions'/pathlib.Path(f).name).read_bytes()).hexdigest()==hashlib.sha256((p/f).read_bytes()).hexdigest()
PY
  mkdir -p "$evidence/tests"
  cp "$dest/"{checked.sha256,check.log,lint.log,verdict.json} "$evidence/"
  cp "$dest/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$evidence/tests/"
  (cd "$evidence" && sha256sum --quiet -c checked.sha256)
  cd "$repo";git add --sparse -- "$evidence";git commit -m "Record exact C6 native accepted $key [skip ci]"
  git push origin HEAD:q7-codespace-check || echo "PUSH blocked; exact local Git commit preserved"
  echo "ACCEPTED $key"
done
echo "Native six exact remaining registered checks complete"
