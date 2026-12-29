#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
[[ $# = 1 && ( "$1" = --run || "$1" = --plan ) ]]
if ! command -v git >/dev/null || ! command -v curl >/dev/null || ! command -v zstd >/dev/null || ! command -v jq >/dev/null || ! command -v unzip >/dev/null || ! /usr/bin/time --version 2>/dev/null | grep -q GNU; then
 [[ $(id -u) == 0 ]] || exit 69
 apt-get update -qq
 apt-get install -y -qq --no-install-recommends git curl zstd jq unzip time ca-certificates xz-utils
fi
/usr/bin/time --version | grep -F GNU >/dev/null
echo Q7_GNU_TIME_PREFLIGHT_OK
w=$(mktemp -d /tmp/q7-44212-hf.XXXXXXXX)
ref='65588c3d4810bf4a1c36d20792aa7594e73fedda'
base='checkpoints/q7-c4-4224124421-next11and37'
off='618dd9f339fd497b0e42d5f1ad7c861c523f9081'
vdir='checkpoints/q7-c4-42222-recovery'
for d in src offline;do
 git init -q "$w/$d"
 git -C "$w/$d" remote add origin https://github.com/patriciomvera/snake_box.git
 if [[ "$d" = src ]];then rev="$ref";sub="$base";else rev="$off";sub="$vdir";fi
 git -C "$w/$d" config remote.origin.promisor true
 git -C "$w/$d" config remote.origin.partialclonefilter blob:none
 git -C "$w/$d" sparse-checkout set --cone "$sub"
 git -C "$w/$d" fetch --no-tags --filter=blob:none --depth=1 origin "$rev"
 git -C "$w/$d" checkout -q --detach "$rev"
 test "$(git -C "$w/$d" rev-parse HEAD)" = "$rev"
done
p="$w/src/$base";v="$w/offline/$vdir"
printf '%s  %s\n' '48543bd62ce1310b730923457e9b0c55d732645e0f256daf3e03f254affac681' "$p/SHA256SUMS" '574332028bc46ac57f6e14528175c81e04fc76e6528b0e6d7aea50156a410dfb' "$p/run-hf-joins.sh" 'ad83eda8a21af4b5bc48367ebe351e63a3662c0c4ffa98b0e009397168b5feae' "$p/PILOT-SCOPE.json" | sha256sum -c -
(cd "$p";sha256sum --quiet -c SHA256SUMS)
printf '%s  %s\n' 'bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc' "$v/prepare-oma-offline.sh" 'f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909' "$p/oma-objects.txt" | sha256sum -c -
bash "$v/prepare-oma-offline.sh" "$v/oma-vendor" "$p/oma-objects.txt" "$w/oma" "$v/oma-metadata"
export GROUP=a
PLAN_ONLY=1 bash "$p/run-hf-joins.sh" "$p" "$w/plan" "$w/oma"
[[ "$1" = --run ]] || exit 0
echo 'Q7_HF_SHARD_BEGIN 44212-two-joins exact immutable 65588c3d4810bf4a1c36d20792aa7594e73fedda'
/usr/bin/time -v bash "$p/run-hf-joins.sh" "$p" "$w/run" "$w/oma"
echo 'Q7_HF_SHARD_END 44212-two-joins 0'
