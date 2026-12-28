#!/usr/bin/env bash
# Exact public transport only: one of the two original normalization prerequisite pairs.
# Parent must authorize each paid job. No credentials, no private input, no submission.
set -euo pipefail
[[ $# == 2 && ( "$1" == H1 || "$1" == H2 ) && "$2" == /* && ! -e "$2" ]] || { echo "Usage: H1|H2 ABSOLUTE_NEW_WORK"; exit 64; }
shard=$1; root=$2
mkdir -p "$root"; trap 'r=$?; printf "Q7_TRI_EXIT %s %s\n" "$shard" "$r"' EXIT
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
for x in git curl tar python3 sha256sum timeout /usr/bin/time; do command -v "$x" >/dev/null || exit 2; done
mkdir "$root/pkg"
curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors 'https://codeload.github.com/patriciomvera/snake_box/tar.gz/50bafeb28255d4c09dd553862e753fa36afacf25' | tar xz --strip-components=1 -C "$root/pkg"
(cd "$root/pkg"; echo 'bd53e60069c5eb26266fb748f0ed65cd245c820e8a890fe075cc4dccfcbd78bc  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo '7a61001b42caad1a4e8515d122702196913fc27f7747549858691c2acd35e03e  verify-triangle-offline-warm.sh' | sha256sum -c -)
echo "Q7_TRI_PACKAGE_READY $shard 50bafeb28255d4c09dd553862e753fa36afacf25"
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
bash "$root/pkg/verify-triangle-offline-warm.sh" --check "$fc" "$root/check" "$shard"
