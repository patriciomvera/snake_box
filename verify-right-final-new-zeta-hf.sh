#!/usr/bin/env bash
# Exact public transport only: one of the two original normalization prerequisite pairs.
# Parent must authorize each paid job. No credentials, no private input, no submission.
set -euo pipefail
[[ $# == 2 && "$1" == final && "$2" == /* && ! -e "$2" ]] || { echo "Usage: final ABSOLUTE_NEW_WORK"; exit 64; }
shard=$1; root=$2
mkdir -p "$root"; trap 'r=$?; printf "Q7_TRI_EXIT %s %s\n" "$shard" "$r"' EXIT
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
for x in git curl tar python3 sha256sum timeout /usr/bin/time; do command -v "$x" >/dev/null || exit 2; done
mkdir "$root/pkg"
curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors 'https://codeload.github.com/patriciomvera/snake_box/tar.gz/e7b132cfe17e33cd0b39d43e4a44fb09641cb65d' | tar xz --strip-components=1 -C "$root/pkg"
(cd "$root/pkg"; echo '415889079dfae702d16b5c343d94b68167f81f71961fdcca099ee94a77226cc6  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo '0dff56795893fd0e272746d60d63b587970fdff8ca0e1ddac32836e00839a10c  verify-triangle-offline-warm.sh' | sha256sum -c -)
python3 -I - "$root/pkg" "$shard" <<'PY'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases.json'));assert list(c)==['dynamic','final'] and sys.argv[2]=='final';k=c['final'];assert k['sha']=='00822119d2dcf20552e7b18e980ec47c28df3add3825f66cb010bfbfc2a840e2' and len(k['ancestors'])==16;assert len((p/k['file']).read_bytes())==460746 and hashlib.sha256((p/k['file']).read_bytes()).hexdigest()==k['sha'];print('EXACT_FINAL_SELECTOR',k['sha'],flush=True)
PY
echo "Q7_TRI_PACKAGE_READY $shard e7b132cfe17e33cd0b39d43e4a44fb09641cb65d"
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null | grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'; then
 curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$root/elan.tar.gz"
 tar -xzf "$root/elan.tar.gz" -C "$root" elan-init
 "$root/elan-init" -y --no-modify-path --default-toolchain none
 export PATH="$HOME/.elan/bin:$PATH"
 elan toolchain install "$ELAN_TOOLCHAIN"
fi
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
fc="$root/FC";pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
git init -q "$fc"
git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
for wait_s in 0 30 60; do sleep "$wait_s"; git -C "$fc" fetch --depth=1 --no-tags origin "$pin" && break; done
git -C "$fc" checkout -q --detach "$pin"
test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
(cd "$fc"; timeout 1200 lake exe cache get >"$root/cache.log" 2>&1) || { tail -c 4000 "$root/cache.log"; exit 2; }
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
echo "Q7_TRI_PINNED_FC_READY $shard"
# Fresh FC has Mathlib caches but not necessarily this project module. Build once, then require no-build readiness.
if ! (cd "$fc"; /usr/bin/time -v timeout 1200 lake build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-prewarm.log" 2>&1); then
  echo 'Q7_TRI_FC_PREWARM_FAILED'; tail -c 12000 "$root/fc-prewarm.log"; exit 2
fi
if ! (cd "$fc"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-no-build.log" 2>&1); then
  echo 'Q7_TRI_FC_NO_BUILD_FAILED'; tail -c 12000 "$root/fc-no-build.log"; exit 2
fi
echo "Q7_TRI_WARM_NO_BUILD_PASSED $shard"
tail -n 25 "$root/fc-prewarm.log"
r=0
bash "$root/pkg/verify-triangle-offline-warm.sh" --check "$fc" "$root/check" "$shard" || r=$?
if [[ $r != 0 ]]; then
  for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/final/actual-result.json" "$root/check/receipts/final/check.log"; do
    [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }
  done
fi
exit "$r"
