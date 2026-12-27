#!/usr/bin/env bash
# Dedicated Codespace runner; never submits or modifies the OMA checker.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
work="$HOME/q7-codespace-work"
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
elan toolchain install leanprover/lean4:v4.33.1
# OMA stages into a separate directory without lean-toolchain.
# Use the exact same pinned default in this dedicated Codespace.
elan default leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
pkg="$repo/checkpoints/q7-terminal"
manifest="$repo/checkpoints/q7-derived/delivery17/r7-local-candidates.json"
groups=(pair6_delivery231111211 pair6_delivery2311112111 pair6_delivery23111121111 pair6_delivery23111121112 pair6_delivery23111121113 pair6_delivery23111121114 pair6_delivery2311112112 pair6_delivery2311112113 pair6_delivery2311112114 pair6_delivery231111311 pair6_delivery2311113111 pair6_delivery23111131112 pair6_delivery2311113112 pair6_delivery2311113113 pair6_delivery231111411 pair6_delivery2311114112 pair6_delivery2311114113 pair6_delivery241111211 pair6_delivery2411112111 pair6_delivery24111121111 pair6_delivery24111121112 pair6_delivery24111121113 pair6_delivery24111121114 pair6_delivery2411112112 pair6_delivery2411112113 pair6_delivery2411112114 pair6_delivery241111311 pair6_delivery2411113111 pair6_delivery24111131112 pair6_delivery2411113112 pair6_delivery2411113113 pair6_delivery241111411 pair6_delivery2411114112 pair6_delivery2411114113)
python3 - "$manifest" "$pkg" "${groups[@]}" <<'PY'
import hashlib,json,sys,pathlib
m=json.load(open(sys.argv[1])); p=pathlib.Path(sys.argv[2]); d={x["group"]:x for x in m["candidates"]}
for key in sys.argv[3:]:
    x=d[key]; assert x["local_guard"]=="ok" and x["lint"]=="ok",key
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==x["sha256"],key
print("Exact candidate hashes verified:",len(sys.argv[3:]))
PY
if [[ -d "$work/FC" ]] && (cd "$work/FC" && lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox); then
  echo "Reuse ready pinned Mathlib/FC"
else
  bash "$pkg/check-leaves.sh" probe "$work"
  bash "$pkg/check-leaves.sh" warm "$work"
fi
evidence="$repo/checkpoints/q7-derived/codespace-receipts"
mkdir -p "$evidence"
for key in "${groups[@]}"; do
  if [[ -f "$work/$key.accepted" ]]; then continue; fi
  if [[ -n "$(git -C "$work/FC" status --porcelain)" ]]; then
    echo "STOP: checkout changed; inspect generated files before continuing"
    git -C "$work/FC" status --porcelain
    exit 3
  fi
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
  fi
  df -h "$work"
done
echo "BATCH FINISHED"
