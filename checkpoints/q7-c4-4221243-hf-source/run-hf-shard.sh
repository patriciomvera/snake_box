#!/usr/bin/env bash
# One immutable exact C4 child331 HF shard, never submits. No dispatch from this script.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
shard="${1:-}"
[[ "$shard" =~ ^hf-(0[1-9]|1[0-9]|2[0-2])$ && $# == 1 ]] || exit 64
# GNU /usr/bin/time is mandatory for the unmodified checker; shell built-in is not enough.
if ! command -v git >/dev/null || ! command -v curl >/dev/null || ! command -v zstd >/dev/null || ! command -v jq >/dev/null || ! command -v unzip >/dev/null || ! /usr/bin/time --version 2>/dev/null | grep -q 'GNU'; then
  [[ $(id -u) == 0 ]] || exit 69
  apt-get update -qq
  apt-get install -y -qq --no-install-recommends git curl zstd jq unzip time ca-certificates xz-utils
fi
/usr/bin/time --version | grep -F GNU >/dev/null
test -x /usr/bin/time
echo 'Q7_GNU_TIME_PREFLIGHT_OK'
work=$(mktemp -d /tmp/q7-4221243-hf.XXXXXXXX)
ref='f67430b5dc7e84425ff807e08dbb162e60d0e3d7'
base='checkpoints/q7-c4-4221243-hf-source'
git init -q "$work/git"
git -C "$work/git" remote add origin https://github.com/patriciomvera/snake_box.git
git -C "$work/git" config remote.origin.promisor true
git -C "$work/git" config remote.origin.partialclonefilter blob:none
git -C "$work/git" sparse-checkout set --cone "$base"
git -C "$work/git" fetch --no-tags --filter=blob:none --depth=1 origin "$ref"
git -C "$work/git" checkout -q --detach "$ref"
test "$(git -C "$work/git" rev-parse HEAD)" = "$ref"
src="$work/git/$base/package"
test "$(git -C "$work/git" rev-parse "$ref:$base/package")" = '3e439341e525d8e6643afaae95c5d9fceec24542'
cd "$src"
printf '%s  %s\n' '2d0da234e424c866fa7797fd76068ba4d0f0b59fe5d454aa2d1e8a751a01eb28' run-local.sh 'cfab67fede33b59dd2b849102ca67bcacd95071f46a3840cc4d6aa75a0795bf1' EXACT-PLAN.json 'aadbbf06bbff6d8fb28c82fc6cbb7cf8eaf637e4c99e2c0116352a8b1a643ba2' SHA256SUMS | sha256sum -c -
sha256sum --quiet -c SHA256SUMS
printf '%s  %s\n' 'bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc' prepare-oma-offline.sh 'f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909' oma-objects.txt | sha256sum -c -
mapfile -t groups < <(python3 -I - "$shard" <<'PY'
import json,sys
p=json.load(open('EXACT-PLAN.json'));g=[g for g in p['groups'] if g['batch']==sys.argv[1]]
assert len(g)==1 and 1<=len(g[0]['keys'])<=4 and len(set(g[0]['keys']))==len(g[0]['keys'])
assert all(k.startswith('odd4_delivery4221243') and k!='odd4_delivery4221243' for k in g[0]['keys'])
print(*g[0]['keys'],sep='\n')
PY
)
(( ${#groups[@]}>=1 && ${#groups[@]}<=4 )) || exit 64
PLAN_ONLY=1 bash "$src/run-local.sh" 422124 "${groups[@]}"
bash "$src/prepare-oma-offline.sh" "$src/oma-vendor" "$src/oma-objects.txt" "$work/oma" "$src/oma-metadata"
echo "Q7_HF_SHARD_BEGIN $shard ${groups[*]} $ref"
# Original runner prints every exact lineage, 8-file compressed/hash-checked receipt,
# per-target acceptance/failure, and fail-closed aggregate; preserve entire stdout.
set +e
/usr/bin/time -v env Q7_LOCAL_PACKAGE="$src" Q7_LOCAL_OMA="$work/oma" bash "$src/run-local.sh" 422124 "${groups[@]}"
rc=$?
set -e
echo "Q7_HF_SHARD_END $shard $rc"
exit "$rc"
