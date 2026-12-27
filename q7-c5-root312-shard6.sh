#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
rev=aedc900550c722d0c1b6dc3003afeaa8115124d5
path=checkpoints/q7-derived/c5-square-closure-audit/codespace-root312-warm-six-shards.sh
persist=/workspaces/q7-c4-persistent
out="$(mktemp -d "$persist/c5-root312-shard6.XXXXXXXX")"
git cat-file -e "$rev^{commit}" || git fetch --no-tags --depth=1 origin "$rev"
test "$(git rev-parse "$rev^{commit}")" = "$rev"
git show "$rev:$path" > "$out/runner.sh"
echo "bbb8e30cbffdae1af287c67ba92806528023774f592b85b81b404d3f98688fe5  $out/runner.sh" | sha256sum -c
export Q7_WARM_FC=/tmp/odd4214-hf.0oSj396T/run/FC
export Q7_WARM_OMA=/tmp/q7-c7-h3-repair.rFkYJS1o/oma
test "$(git -C "$Q7_WARM_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$Q7_WARM_OMA" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
publish() {
 local key="$1" work="$2" src="$work/run/receipts/$key"
 [[ "$key" =~ ^square5_delivery312[0-9]+$ ]] || return 1
 test -s "$src/checked.sha256" || return 1
 (cd "$src"; sha256sum --quiet -c checked.sha256) || return 1
 local dest="$repo/checkpoints/q7-derived/codespace-c5-root312-shard6/$key"
 if [[ -e "$dest" ]]; then echo "Already present $key; do not duplicate"; return 1; fi
 mkdir -p "$dest/tests"
 for f in checked.sha256 verdict.json check.log lint.log tests/identifier tests/ancestors.json tests/lint.json tests/lineage.json; do
   cp "$src/$f" "$dest/$f" || return 1
 done
 (cd "$dest"; sha256sum --quiet -c checked.sha256) || return 1
 printf '%s\n' "$rev" > "$dest/runner-revision.txt"
 printf '%s\n' 2d6988becb0880b8eac575e04709a75d72113bf3 > "$dest/source-manifest-revision.txt"
 git add -- "$dest" || return 1
 git commit -m "C5 root312 shard6 exact checker receipt $key [skip ci]" || return 1
 git push origin HEAD:q7-codespace-c4 || return 1
 test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/q7-codespace-c4 | cut -f1)" || return 1
 echo "C5 SHARD6 PUBLISHED $key $(git rev-parse HEAD)"
}
# Run only exact shard6, keep full raw output on persistent disk and publish verified receipts as each passes.
work=
set +e
bash "$out/runner.sh" 6 2>&1 | tee "$out/full.log" | while IFS= read -r line; do
 case "$line" in
   'HF WORK '*) work="${line#HF WORK }"; echo "$line" ;;
   'Q7_HF_RECEIPT '*|'Q7_HF_BATCH_RECEIPTS '*) ;; # actual raw receipt streams remain in full.log
   'Q7_HF_ACCEPTED '*) echo "$line"; publish "${line#Q7_HF_ACCEPTED }" "$work" || echo "C5 receipt preserved locally; Git publish retry needed: $line" ;;
   *) echo "$line" ;;
 esac
done
st=("${PIPESTATUS[@]}")
set -e
printf '%s\n' "${st[@]}" > "$out/exit-status"
echo "C5 SHARD6 RUNNER COMPLETE statuses=${st[*]} durable=$out"
exit "${st[0]}"
