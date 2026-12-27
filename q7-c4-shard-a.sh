#!/usr/bin/env bash
# Exact immutable HF runner's verified package, reused persistent FC cache.
# No new mathematical source, checker changes, upstream submission or dispatch.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test -z "$(git status --porcelain)"
persist=/workspaces/q7-c4-persistent
mkdir -p "$persist"
work="$(mktemp -d /tmp/q7-c4-shard-a.XXXXXXXX)"
out="$(mktemp -d "$persist/shard-a.XXXXXXXX")"
exec > >(tee -a "$out/runner.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
echo "C4 SHARD A START $(date -u) $work $out"
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
curl --proto '=https' --max-time 90 --retry 3 --retry-all-errors -fsSL 'https://raw.githubusercontent.com/patriciomvera/snake_box/3d7171fd289fa94b625834c5c79e9a0f7d629223/checkpoints/q7-derived/c4-odd-4214-successor/hf-4214.sh' -o "$work/hf-4214.sh"
echo "598289326294e241e67d1ab232cf197880bbe080ec2febdd0d8b77b0a13fcbe0  $work/hf-4214.sh" | sha256sum -c
bash "$work/hf-4214.sh" --verify-only A | tee "$out/preflight-source.log"
pkgbase="$(awk '$1 == "HF" && $2 == "WORK" {print $3}' "$out/preflight-source.log")"
[[ "$pkgbase" = /tmp/odd4214-hf.* && -d "$pkgbase/pkg" ]]
pkg="$pkgbase/pkg"
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
run="$pkgbase/run"
cache="$persist/FC-pinned.tar.zst"
# Restore exact previously archived FC; stop if not available rather than cold build.
test -s "$cache" && test -s "$cache.sha256" || { echo "STOP warm FC cache absent"; exit 4; }
(cd "$persist"; sha256sum -c FC-pinned.tar.zst.sha256)
test "$(df -Pk "$run" | awk 'END{print $4}')" -gt 10485760 || { echo "STOP insufficient disk for FC restore"; exit 5; }
tar --zstd -xf "$cache" -C "$run"
test "$(git -C "$run/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -z "$(git -C "$run/FC" status --porcelain)"
(cd "$run/FC"; python3 -B "$pkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo 'C4 SHARD A WARM FC READY'
# Reuse exactly the immutable runner's safe cleanup routine. Checker remains untouched.
sed -n '/^clean_generated() {$/,/^}$/p' "$work/hf-4214.sh" > "$work/clean.sh"
test -s "$work/clean.sh"
source "$work/clean.sh"
evidence="$repo/checkpoints/q7-derived/codespace-c4-receipts"
mapfile -t keys < "$pkgbase/keys"
test "${keys[*]}" = 'odd4_delivery42144323 odd4_delivery42144324 odd4_delivery4214434 odd4_delivery4214443'
audit() {
 python3 -I - "$key" "$1" "$pkg" <<'PY'
import hashlib,json,pathlib,sys,re
key,p,pkg=sys.argv[1],pathlib.Path(sys.argv[2]),pathlib.Path(sys.argv[3])
sha=lambda b:hashlib.sha256(b).hexdigest()
c=json.loads((pkg/'cases.json').read_bytes())[key]
v=json.loads((p/'verdict.json').read_bytes())
lineage=json.loads((p/'tests/lineage.json').read_bytes())
assert v['file']==c['file'] and v['problem']==c['target'] and v['ok'] and v['verdict']=='accepted'
assert lineage['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and lineage['sha256']==c['sha256']==sha((pkg/c['file']).read_bytes())
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip())) <= {'propext','Classical.choice','Quot.sound'}
print('C4 EXACT ACCEPTED',key,c['sha256'],sha((p/'verdict.json').read_bytes()))
PY
}
for key in "${keys[@]}"; do
  dest="$evidence/$key"
  if [[ -f "$dest/checked.sha256" ]]; then
    (cd "$dest"; sha256sum --quiet -c checked.sha256)
    audit "$dest"
    echo "SKIP accepted $key"
    continue
  fi
  test "$(df -Pk "$run" | awk 'END{print $4}')" -gt 2097152 || { echo "STOP disk reserve"; exit 5; }
  echo "BEGIN $key $(date -u)"
  if GROUP="$key" bash "$pkg/check-leaves.sh" check "$run" > "$out/$key.log" 2>&1; then
    receipt="$(find "$run" -type f -path "*/$key/checked.sha256" -print -quit)"
    test -n "$receipt"
    src="$(dirname "$receipt")"
    (cd "$src"; sha256sum --quiet -c checked.sha256)
    audit "$src"
    mkdir -p "$out/$key/tests" "$dest/tests"
    cp "$src/"{checked.sha256,verdict.json,check.log,lint.log} "$out/$key/"
    cp "$src/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$out/$key/tests/"
    (cd "$out/$key"; sha256sum --quiet -c checked.sha256)
    cp -a "$out/$key/." "$dest/"
    (cd "$dest"; sha256sum --quiet -c checked.sha256)
    git add -- "$dest"
    git commit -m "Record exact C4 shard A checker receipt: $key [skip ci]"
    if git push origin "HEAD:$branch"; then
      test "$(git rev-parse HEAD)" = "$(git ls-remote origin "refs/heads/$branch" | cut -f1)"
      echo "PUBLISHED $key $(git rev-parse HEAD)"
    else
      echo "PUSH BLOCKED $key; exact durable receipt retained under $out"
    fi
  else
    echo "UNVERIFIED $key; retain evidence and proceed only to other distinct candidates"
    tail -n 12 "$out/$key.log"
  fi
  if [[ "$key" != "${keys[-1]}" ]]; then clean_generated "$key"; fi
done
echo "C4 SHARD A FINISHED $(date -u)"
