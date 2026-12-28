#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && "$3" == p127LeftChain ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK p127LeftChain"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
test "$(git -C "$pkg" rev-parse HEAD)" = 08dde6f38e6b1781c9c86cc20c67bd7b6ac1c7fb
(cd "$pkg"; echo 'facbc1f30005cff477c36ab785e6ee3953ab6a9b83c9687a7d4e6aca2f43fe29  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'dda4db73ea78c32da7113f6f66dc87e151c9fe4b62824a3ad519f50bdae95f01  verify-p127-pure-warm.sh' | sha256sum -c -; echo 'd61dacdd6a51a49fff7206f05188fd08ee09e908fd109336cb446a3581b17bcd  H4-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c H4-SHA256SUMS; echo '37c45168192517b4a356272985544cecfe50aaab686a23772319b32727c6754c  P127-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-SHA256SUMS; echo '5c5239482b8fd98d64871e6f59954047708e645afc9e6119e83d025d4510035b  P127-PURE-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-SHA256SUMS; echo '8128645ea69228d66ae6b6b1ce9a5f2ed2a14fd96a091babffb61151ffb6b6c7  P127-PURE-H1-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H1-SHA256SUMS; echo 'af227b24d4ca52c243d2c0f7d6e37fb18476bf6e8d11baf5628b0bf6f3fc51b1  P127-PURE-H11-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H11-SHA256SUMS; echo '8c06c2cb0c26db373f8ee5d921bea46c04e648b95b8ef254aaedda80d240096f  P127-LEFT-CHAIN-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT-CHAIN-SHA256SUMS)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases-p127-left-chain.json'));k=sys.argv[2];assert k=='p127LeftChain' and list(c)==["p127Left3","p127Left4","p127Left5","p127Left6","p127Packet1","p127Packet2"] and [c[x]['sha'] for x in c]==["bb2216ebbb3c4d1a677a31666de9659cdcc141716c5800465709324582d53359","f4efd2d6e08885e302ddbad763ea687fafe9c6a86a27dee219b9df42c0ebe8bc","546fe396a49cd80e9799da58c7300b62fc86ac8774539facd1080a65bddd4ac7","812bbc3ff77b6d1b87a7cb30a14964a2ee28c88b0c1c324ea38253f8f05963e8","32859a192f6055b68ef974d5f65a57f625288b0fea2584227fd180899a1c6fbb","bb8230a0292dc6ffff4bcbb9563e42bccae788646ddaa17e6728f38945dbd9e7"] and [len(c[x]['ancestors']) for x in c]==[12,13,14,15,16,16];print('EXACT_GROUP',k,*c,flush=True)
PY
mkdir -p "$root"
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
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-p127-left-chain-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/actual-result.json "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
