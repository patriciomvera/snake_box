#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
mapfile -t ready_work < <(find /tmp -maxdepth 2 -type f -name 'pair6_delivery2412.accepted' -printf '%h\n')
test "${#ready_work[@]}" = 1 || { echo "No unique completed native C6 work"; exit 8; }
work="${ready_work[0]}"
test -f "$work/pair6_delivery23.accepted"
test "$(git -C "$work/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -d "$work/FC/.lake"
echo "REUSE EXISTING NATIVE C6 WORK $work"
df -h "$work"
export Q7_WORK="$work"
# Restore only recognized checker-generated changes in the new copy; preserve their exact bytes.
clean_generated() {
  local fc="$work/FC" save
  local statuses
  statuses="$(git -C "$fc" status --porcelain)"
  if [[ -z "$statuses" ]]; then return 0; fi
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$work/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do
    if [[ -d "$fc/$d" ]]; then mv "$fc/$d" "$save/$d"; fi
  done
  test -z "$(git -C "$fc" status --porcelain)"
}
clean_generated
# Dedicated Codespace runner; never submits or modifies the OMA checker.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
work="$Q7_WORK"
mkdir -p "$work"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2 GIT_TERMINAL_PROMPT=0
exec > >(tee -a "$work/runner.log") 2>&1
date -u
git rev-parse HEAD
df -h "$work"
free -h
if ! command -v elan >/dev/null; then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain list | grep -F "leanprover/lean4:v4.33.1"
# OMA stages into a separate directory without lean-toolchain.
# Use the exact same pinned default in this dedicated Codespace.
elan default leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
pkg="$repo/checkpoints/q7-terminal"
groups=(pair6_delivery2311 pair6_delivery2411 pair6_delivery23112 pair6_delivery24112 pair6_delivery23111 pair6_delivery24111 pair6_delivery231112 pair6_delivery241112 pair6_delivery231111 pair6_delivery241111)
python3 - "$pkg" "${groups[@]}" <<'PY'
import hashlib,json,sys,pathlib
p=pathlib.Path(sys.argv[1]); d=json.load(open(p/'cases.json'))
expected={"pair6_delivery2311":"1754adb7b956736b320783642b9cd182fb769dea26eeccd365edc730b453ec33","pair6_delivery2411":"ed6a832ede576be243fc024108efd9f4e980aeac1f7114ac7664e890bcbafff5","pair6_delivery23112":"05c628d0c68bd1fc8bac70b74eaac692224bb47e519b2108fc0a80f4556e6d25","pair6_delivery24112":"27862083c9154317f69ed61dea66f7dcda3360adc38d555939397f7404902309","pair6_delivery23111":"11e89b07959ad63649088a5d2658f10ff0e90e3f052bd6c70369383175d6306a","pair6_delivery24111":"81f591f7f5fd1164930b5c0d7618f71adec0c11f945458968de18bf84511e858","pair6_delivery231112":"8739b9712e09039694f60af027c8afc56627fd7ff2e2b95df3ba6ca9f315dab6","pair6_delivery241112":"5920f857eaeb7fcfabcdf432b0769fa95f5825e99b1f0885ad916dace9e52028","pair6_delivery231111":"b8890e2dd3c06a95fcf1e2b607b8bec68f8ea07c71b43024794608760c6da052","pair6_delivery241111":"492b16abef2588f7ae54342d0a9820ec996c0ee1231c811d8b62039df0156f18"}
for key in sys.argv[2:]:
    x=d[key]; assert x['sha256']==expected[key],key
    assert hashlib.sha256((p/x['file']).read_bytes()).hexdigest()==expected[key],key
print('Exact candidate hashes verified:',len(sys.argv[2:]))
PY
if [[ -d "$work/FC" ]] && (cd "$work/FC" && lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox); then
  echo "Reuse ready pinned Mathlib/FC"
else
  echo "Copied cache not ready; no cold rebuild attempted"
  exit 8
fi
evidence="$repo/checkpoints/q7-derived/codespace-receipts"
mkdir -p "$evidence"
for key in "${groups[@]}"; do
  if [[ -f "$work/$key.accepted" || -f "$evidence/$key/verdict.json" ]]; then echo "Already recorded $key"; continue; fi
  case "$key" in
    pair6_delivery2311) job=160738497121 ;;
    pair6_delivery2411) job=160738496811 ;;
    pair6_delivery23112) job=160738497077 ;;
    pair6_delivery24112) job=160738497470 ;;
    pair6_delivery23111) job=160743875287 ;;
    pair6_delivery24111) job=160743875019 ;;
    pair6_delivery231112) job=160743875401 ;;
    pair6_delivery241112) job=160743875259 ;;
    pair6_delivery231111) job=160743875330 ;;
    pair6_delivery241111) job=160743875380 ;;
  esac
  if command -v gh >/dev/null && jobstate=$(gh api "/repos/patriciomvera/snake_box/actions/jobs/$job" --jq .status 2>/dev/null); then
    if [[ "$jobstate" != queued ]]; then echo "SKIP duplicate or completed Actions $key $jobstate"; continue; fi
  else
    echo "Could not verify current Actions state for $key; stopping to avoid duplicate"; exit 9
  fi
  clean_generated || exit 3
  if (( $(df -Pk "$work" | awk 'END{print $4}') < 1048576 )); then echo "STOP: less than 1 GiB free"; exit 5; fi
  echo "BEGIN $key $(date -u)"
  if GROUP="$key" bash "$pkg/check-leaves.sh" check "$work"; then
    receipt=$(find "$work" -type f -path "*/$key/checked.sha256" -print -quit)
    test -n "$receipt"
    dest="$(dirname "$receipt")"
    (cd "$dest" && sha256sum -c checked.sha256)
    mkdir -p "$evidence/$key/tests"
    cp "$dest/"{checked.sha256,check.log,lint.log,verdict.json} "$evidence/$key/"
    cp "$dest/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$evidence/$key/tests/"
    (cd "$evidence/$key" && sha256sum -c checked.sha256)
    git add -- "$evidence/$key"
    git commit -m "Record Codespace check: $key [skip ci]"
    git push origin HEAD:q7-codespace-check
    touch "$work/$key.accepted"
    echo "ACCEPTED $key"
  else
    echo "UNVERIFIED $key"
    # A repeated ancestor build failure is a concrete blocker; avoid wasting an entire batch.
    exit 7
  fi
  df -h "$work"
done
echo "BATCH FINISHED"
