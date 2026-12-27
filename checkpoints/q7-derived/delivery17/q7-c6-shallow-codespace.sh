#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
old="$HOME/q7-codespace-work"
work="$(mktemp -d /tmp/q7-fast.XXXXXXXX)"
echo "FAST WORK $work"
df -h "$old" "$work"
test "$(git -C "$old/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -d "$old/FC/.lake"
# Keep original cache and all failed evidence intact; make a separate native-volume copy.
cp -a --reflink=auto "$old/FC" "$work/FC"
echo "Cache copied"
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
groups=(pair6_delivery23 pair6_delivery24 pair6_delivery242 pair6_delivery231 pair6_delivery232 pair6_delivery241 pair6_delivery2312 pair6_delivery2322 pair6_delivery2412)
python3 - "$pkg" "${groups[@]}" <<'PY'
import hashlib,json,sys,pathlib
p=pathlib.Path(sys.argv[1]); d=json.load(open(p/'cases.json'))
expected={"pair6_delivery23":"94e9ada5ff9e19380ca4abd64ba0ffa8abf779c6c62d849d6491af97d542c3b0","pair6_delivery24":"21fd61445c4134cfb961ca2cc5b71332b281733cf5377097d34f1225c4690cd2","pair6_delivery242":"af6a3d902e39b228912a5e0fc3cc705e5bc157a186a8b43e2f22314a2c47314b","pair6_delivery231":"645ccdaae8db7de6a252f852c3f863d6118b54517eca8fbb0fb235d396725aa2","pair6_delivery232":"68eef5f2f1818e98ba8f768ec15f7faca6f3ea6b1e7c45e2fe0531162c67c6ba","pair6_delivery241":"4c6a3849d310ee48df187661b4ec7e951b464f5e5a12af732abd2f731ea7f3f4","pair6_delivery2312":"57ef133ad81e520c6a37ce9e791dafe12c1045eeb6f103e2e1932c50b92547f4","pair6_delivery2322":"72375447cfe06e42c581a88427e7e649c2b6835d9bc4ac7445d69249d27833f9","pair6_delivery2412":"c847ab1828ad31a7a135926c9259e9a93e49d4f4fc7370e5ff5f8a0515004f63"}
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
    pair6_delivery23) job=160732222909 ;;
    pair6_delivery24) job=160732223362 ;;
    pair6_delivery242) job=160732223329 ;;
    pair6_delivery231) job=160735061798 ;;
    pair6_delivery232) job=160735061626 ;;
    pair6_delivery241) job=160735061257 ;;
    pair6_delivery2312) job=160735061620 ;;
    pair6_delivery2322) job=160735061719 ;;
    pair6_delivery2412) job=160735061637 ;;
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
