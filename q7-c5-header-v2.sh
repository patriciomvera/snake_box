#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-c4
test -z "$(git status --porcelain)"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
unset LEAN_PATH LEAN_SRC_PATH OMA_FC_TEMPLATE
fc=/tmp/odd4214-hf.0oSj396T/run/FC
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
d="$(mktemp -d /tmp/sinz312-hdr.XXXXXXXX)"
out="$(mktemp -d /workspaces/q7-c4-persistent/c5-header-gate.XXXXXXXX)"
rev=3b55279ace436955c95ccdc94590944726bfec3a
source_sha=4dd6760f139c4d5d130e9ca6384ba9af784df1afc84eb55600883f317de9435a
source_path=checkpoints/q7-derived/c5-square-closure-audit/Sinz312-header-proposed-v2.lean
echo "C5 HEADER GATE START $(date -u)"
curl --proto '=https' -fsSL --max-time 90 "https://raw.githubusercontent.com/patriciomvera/snake_box/$rev/$source_path" -o "$d/Header.lean"
echo "$source_sha  $d/Header.lean" | sha256sum -c
lean --version | tee "$out/lean-version.log" | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
(cd "$fc"; timeout 120 lake build --no-build +Mathlib)
rc=0
start=$SECONDS
(cd "$fc"; timeout 180 lake env lean -j1 "$d/Header.lean") >"$out/header.log" 2>&1 || rc=$?
printf 'exit=%s\nwall_seconds=%s\n' "$rc" "$((SECONDS-start))" | tee "$out/result.txt"
printf '%s\n%s\n%s\n' "$rev" "$source_path" "$source_sha" > "$out/source.txt"
tail -60 "$out/header.log"
(cd "$out"; sha256sum header.log result.txt lean-version.log source.txt > checked.sha256; sha256sum -c checked.sha256)
dest="$repo/checkpoints/q7-derived/codespace-c5-header-gate/4dd6760f"
test ! -e "$dest"
mkdir -p "$dest"
cp "$out/"{header.log,result.txt,lean-version.log,source.txt,checked.sha256} "$dest/"
(cd "$dest"; sha256sum -c checked.sha256)
git add -- "$dest"
git commit -m "Record bounded C5 Sinz312 header-only v2 gate exit $rc [skip ci]"
git push origin HEAD:q7-codespace-c4
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/q7-codespace-c4 | cut -f1)"
echo "C5 HEADER GATE PUBLISHED $(git rev-parse HEAD)"
exit "$rc"
