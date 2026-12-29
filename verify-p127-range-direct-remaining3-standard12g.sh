#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && "$3" =~ ^p127range[2-4]$ ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK p127range2|p127range3|p127range4"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
test "$(git -C "$pkg" rev-parse HEAD)" = 4d73cef1eb064af05fa6d55e919f47e99be88148
(cd "$pkg"; echo 'facbc1f30005cff477c36ab785e6ee3953ab6a9b83c9687a7d4e6aca2f43fe29  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'dda4db73ea78c32da7113f6f66dc87e151c9fe4b62824a3ad519f50bdae95f01  verify-p127-pure-warm.sh' | sha256sum -c -; echo 'd61dacdd6a51a49fff7206f05188fd08ee09e908fd109336cb446a3581b17bcd  H4-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c H4-SHA256SUMS; echo '37c45168192517b4a356272985544cecfe50aaab686a23772319b32727c6754c  P127-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-SHA256SUMS; echo '5c5239482b8fd98d64871e6f59954047708e645afc9e6119e83d025d4510035b  P127-PURE-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-SHA256SUMS; echo '55cb19ed953e59129f33f49a5bb9c2d8e661e5d6c915bc12fe57ff3b24ad85de  P127-PHYS-PREREQ-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PHYS-PREREQ-SHA256SUMS; echo 'c06cc0c2fe52b86d3177fb2ba089d2217ff1511a04f83739643b21d8245a03ca  P127-RAW-ROOT-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-RAW-ROOT-SHA256SUMS; echo 'ab5766f8617baa2c47d9e65d6b7f8005ec421bfd96f431dc66a7fffd347fd1aa  P127-RAW-NEXT2-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-RAW-NEXT2-SHA256SUMS; echo '51d076a20abed24ae3b822a600e22dd10c9b07d56b798526137baa3e6330e4ac  P127-RAW-FOUR-RANGES-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-RAW-FOUR-RANGES-SHA256SUMS)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases-p127-raw-four-ranges.json'));k=sys.argv[2];assert k in ['p127range2','p127range3','p127range4'] and list(c)==["p127range1","p127range2","p127range3","p127range4"] and [c[x]['sha'] for x in c]==["17e09c350defbb94527e69a5cebe4d5e44b3a644c5f256134f96a534a181304d","5d529cfa4a83a10ab3dbac5d1a6581388979b8d2268622476dad79023adb366f","e35da0b787750505934c8abb2f2448cad9d249a4e3d89dc283c67f37530029e4","eda20ab3451a16e94b03798208b79f2748abee35a17e6fd187523330f87f7c70"] and [len(c[x]['ancestors']) for x in c]==[11,11,11,11];print('EXACT_GROUP',k,flush=True)
PY
mkdir -p "$root"
bash "$pkg/verify-p127-raw-four-ranges-warm.sh" --dry /dev/null "$root/static-dry" "$shard"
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
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-p127-raw-four-ranges-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/actual-result.json "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
