#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && ( "$3" == G021ComplementaryRoots || "$3" == G022ComplementaryRoots ) ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK G021ComplementaryRoots|G022ComplementaryRoots"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
test "$(git -C "$pkg" rev-parse HEAD)" = 77f0213e66038041cc2c914d86e313f04674c6ee
(cd "$pkg"; echo '5128ad421d24ce01d56c89c0a4cd5b0258502e8474eed7b0771887491a636896  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo '608b87e56075010873e8d9228dc54291284a19fd89f2b2c51db27b77c9d70532  COMPLEMENTARY-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c COMPLEMENTARY-SHA256SUMS; echo '9242701b68fca871e7af0e8dd846e6d52882488766041944fb7f7703fbda252c  COMPLEMENTARY-RESIDUAL-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c COMPLEMENTARY-RESIDUAL-SHA256SUMS)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases-complementary-residual.json'));g=json.load(open(p/'groups-complementary-residual.json'));k=sys.argv[2];assert g=={"G021ComplementaryRoots":["R1221122_root","R1221211_root","R1221212_root","R1221221_root","R1221222_root"],"G022ComplementaryRoots":["R1222112_root","R1222121_root","R1222122_root","R1222211_root","R1222212_root","R1222221_root","R1222222_root"]} and list(c)==["R1221122_root","R1221122_inherited","R1221122_new","R1221211_root","R1221211_inherited","R1221211_new","R1221212_root","R1221212_inherited","R1221212_new","R1221221_root","R1221221_inherited","R1221221_new","R1221222_root","R1221222_inherited","R1221222_new","R1222112_root","R1222112_inherited","R1222112_new","R1222121_root","R1222121_inherited","R1222121_new","R1222122_root","R1222122_inherited","R1222122_new","R1222211_root","R1222211_inherited","R1222211_new","R1222212_root","R1222212_inherited","R1222212_new","R1222221_root","R1222221_inherited","R1222221_new","R1222222_root","R1222222_inherited","R1222222_new"] and k in g and all(c[x]['type']=='reduction' and len(c[x]['ancestors'])==16 for x in g[k]);print('EXACT_GROUP',k,*g[k],flush=True)
PY
mkdir -p "$root"
# Exact pinned static lint prior to warm or kernel execution.
bash "$pkg/verify-complementary-residual-warm.sh" --dry /dev/null "$root/static-dry" "$shard"
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
for x in git curl tar python3 sha256sum timeout /usr/bin/time systemd-run sudo; do command -v "$x" >/dev/null || exit 2; done
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null | grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'; then
 curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$root/elan.tar.gz"
 tar -xzf "$root/elan.tar.gz" -C "$root" elan-init
 "$root/elan-init" -y --no-modify-path --default-toolchain none
 export PATH="$HOME/.elan/bin:$PATH"
 elan toolchain install "$ELAN_TOOLCHAIN"
fi
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
fc="$root/FC";pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
git init -q "$fc";git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
for wait_s in 0 30 60; do sleep "$wait_s"; git -C "$fc" fetch --depth=1 --no-tags origin "$pin" && break; done
git -C "$fc" checkout -q --detach "$pin";test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
(cd "$fc"; timeout 1200 lake exe cache get >"$root/cache.log" 2>&1) || { tail -c 4000 "$root/cache.log"; exit 2; }
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$fc"; /usr/bin/time -v timeout 1200 lake build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-prewarm.log" 2>&1) || { tail -c 12000 "$root/fc-prewarm.log"; exit 2; }
(cd "$fc"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-no-build.log" 2>&1) || { tail -c 12000 "$root/fc-no-build.log"; exit 2; }
echo "Q7_TRI_WARM_NO_BUILD_PASSED $shard"
# Standard runner: one 12G/no-swap scope, sequential exact checkers in one dedicated warm FC.
# If cgroup OOM stops the scope, keep prior raw evidence and retry only deduplicated residual after diagnosis.
rc=0
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-complementary-residual-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/actual-result.json "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
