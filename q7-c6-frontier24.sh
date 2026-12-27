#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
mapfile -t ready_work < <(find /tmp -maxdepth 2 -type f -name 'pair6_delivery2412.accepted' -printf '%h\n')
test "${#ready_work[@]}" = 1 || { echo "No unique completed native C6 work"; exit 8; }
work="${ready_work[0]}"
test -f "$work/pair6_delivery23.accepted"
test -f "$work/pair6_delivery241111.accepted"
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
groups=(pair6_delivery231111212 pair6_delivery23111122 pair6_delivery23111121 pair6_delivery2311112 pair6_delivery241111212 pair6_delivery24111122 pair6_delivery24111121 pair6_delivery2411112 pair6_delivery231111312 pair6_delivery23111132 pair6_delivery23111131 pair6_delivery2311113 pair6_delivery241111312 pair6_delivery24111132 pair6_delivery24111131 pair6_delivery2411113 pair6_delivery231111412 pair6_delivery23111142 pair6_delivery23111141 pair6_delivery2311114 pair6_delivery241111412 pair6_delivery24111142 pair6_delivery24111141 pair6_delivery2411114)
python3 - "$pkg" "${groups[@]}" <<'PY'
import hashlib,json,sys,pathlib
p=pathlib.Path(sys.argv[1]); d=json.load(open(p/'cases.json'))
expected={"pair6_delivery231111212":"dd5e9f0887e08df3ff135e54b015999bb51ee3d0be50074a91eac6855311ca59","pair6_delivery23111122":"3de91b9d152cbbf17c128378ef3f754c7e0810299839af61463b06830dd90755","pair6_delivery23111121":"8a05bec3fc9c5254067fb4527b8f84597823ec1b11c1812b7779adbd2ab547ae","pair6_delivery2311112":"3e50fa929f9cb8b6b7b50465b5a2af773863279dbe21f02dedec8866e6f505b1","pair6_delivery241111212":"8d4c33b38df10605f2a46476411e6767198c6768eeafb939e62c5547b5b69c68","pair6_delivery24111122":"37fbbccddd25889955e16c8df9bb7dac76a1f208efe73402e3fa3e5d0c000f1e","pair6_delivery24111121":"898aa84c5b8ae8ec72b6967f60276f48dc901b70aca8281e42a8b82566780bb5","pair6_delivery2411112":"f5a4265506a664110ef38282d2be48e5b1892d5997516ba93d5f0370f462561d","pair6_delivery231111312":"1c12225228279e71153aa661ce571ce5a26f8277639dc4128804cebd9706bce1","pair6_delivery23111132":"70a576b9925bf0e86514cfef28e5d8516b7ed59635926f411da8a7eaec23d2d9","pair6_delivery23111131":"227ee4239920a3626d30302b3c952fe6f57d7a978a494607e8cade48a2332deb","pair6_delivery2311113":"b3fff5bb4b493983b48ba4ccbed094175af088f54f9ef1883ab59137fd34abd0","pair6_delivery241111312":"9d944ad740c71c79c6023be245089c67905e1096c4a1f6c622a386bd144750a7","pair6_delivery24111132":"4f893522690d15b823fc3a19deee9f113bc0c0f81dabebfc40f7d47ff9d14a98","pair6_delivery24111131":"e8b755d3bf1a51c063e7d7d248761f51b40a53075ad8937fcd0f3e44c0a3334d","pair6_delivery2411113":"f64c8866dde60a643789a95dd14ef946efc02abe3043f9e1a08724d477054943","pair6_delivery231111412":"e8292c7eae2b44d2407fee0d9aeb521ff2bd31761714423da469b5ded40b648e","pair6_delivery23111142":"fdd4900065703cacc4920dcc4bc1a1f541809520e531272ff61dcadb3bc3e885","pair6_delivery23111141":"b7ac4a9049291676e6b055e66b813d4922804b7f81ac25786ee835b9dcf470c2","pair6_delivery2311114":"d25b528529cec3f998c9dc0673f478e32297eedbb9000f5a8bc84f0f13fe0c3e","pair6_delivery241111412":"594457403ce5082abbe4eb9ea89b10701d52e14aee717f60699c6de8e9419193","pair6_delivery24111142":"700e6563719c23409098eec219d44a2ee46710d1c0a4f0cbf76b3ba4d2e3cf8a","pair6_delivery24111141":"d9e30ecadaac5768779f32ec76fd206bed7ab678eb30b2422c31ebaeabd95d50","pair6_delivery2411114":"b93709b373934bcd00169d2b7074c7166e5a86f472343142d74c3e40c0460eb4"}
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
    pair6_delivery231111212) job=160753351001 ;;
    pair6_delivery23111122) job=160753350702 ;;
    pair6_delivery23111121) job=160753350852 ;;
    pair6_delivery2311112) job=160753350762 ;;
    pair6_delivery241111212) job=160753350925 ;;
    pair6_delivery24111122) job=160753350759 ;;
    pair6_delivery24111121) job=160753350830 ;;
    pair6_delivery2411112) job=160753350843 ;;
    pair6_delivery231111312) job=160753350772 ;;
    pair6_delivery23111132) job=160753350719 ;;
    pair6_delivery23111131) job=160753350826 ;;
    pair6_delivery2311113) job=160753350787 ;;
    pair6_delivery241111312) job=160753350924 ;;
    pair6_delivery24111132) job=160753350763 ;;
    pair6_delivery24111131) job=160753350837 ;;
    pair6_delivery2411113) job=160753350407 ;;
    pair6_delivery231111412) job=160753350829 ;;
    pair6_delivery23111142) job=160753350769 ;;
    pair6_delivery23111141) job=160753350828 ;;
    pair6_delivery2311114) job=160753350801 ;;
    pair6_delivery241111412) job=160753350888 ;;
    pair6_delivery24111142) job=160753350738 ;;
    pair6_delivery24111141) job=160753350720 ;;
    pair6_delivery2411114) job=160753350775 ;;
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
