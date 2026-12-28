#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && ( "$3" == p127Left4Root || "$3" == p127Left4A || "$3" == p127Left4B ) ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK p127Left4Root|p127Left4A|p127Left4B"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
test "$(git -C "$pkg" rev-parse HEAD)" = af04cacc2a8663362e29af7a5d740a64e0e779a3
(cd "$pkg"; echo 'facbc1f30005cff477c36ab785e6ee3953ab6a9b83c9687a7d4e6aca2f43fe29  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'dda4db73ea78c32da7113f6f66dc87e151c9fe4b62824a3ad519f50bdae95f01  verify-p127-pure-warm.sh' | sha256sum -c -; echo 'd61dacdd6a51a49fff7206f05188fd08ee09e908fd109336cb446a3581b17bcd  H4-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c H4-SHA256SUMS; echo '37c45168192517b4a356272985544cecfe50aaab686a23772319b32727c6754c  P127-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-SHA256SUMS; echo '5c5239482b8fd98d64871e6f59954047708e645afc9e6119e83d025d4510035b  P127-PURE-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-SHA256SUMS; echo '8128645ea69228d66ae6b6b1ce9a5f2ed2a14fd96a091babffb61151ffb6b6c7  P127-PURE-H1-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H1-SHA256SUMS; echo 'af227b24d4ca52c243d2c0f7d6e37fb18476bf6e8d11baf5628b0bf6f3fc51b1  P127-PURE-H11-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H11-SHA256SUMS; echo '7d26ceffcf56748c471bb7ad75a173e8a65763636ad796bd714e1055d8719e01  P127-LEFT-CHAIN-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT-CHAIN-SHA256SUMS; echo '0563d0dc3c490fa26982f7d39ec6fa1c64ecb6aa9877082a7882ab08866a386a  P127-PACKET2-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PACKET2-BOUNDED-SHA256SUMS; echo 'cecbd9abd5c701ec20b338a0029b40a8833a70bb228925f81633d602bd1a5293  P127-LEFT5-RIGHT-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT5-RIGHT-BOUNDED-SHA256SUMS; echo '0a0b121607a664dc5167ab5c40f86543ea272a015794f058b840ed151dd8dc24  P127-LEFT4-RIGHT-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT4-RIGHT-BOUNDED-SHA256SUMS)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases-p127-left4-right-bounded.json'));k=sys.argv[2];groups=json.load(open(p/'groups-p127-left4-right.json'));assert groups=={"p127Left4Root":["p127Left4Right1"],"p127Left4A":["p127Left4Right2","p127Left4Right3","p127Left4Right4"],"p127Left4B":["p127Left4Right5","p127Left4Right6","p127Left4Right7","p127Left4Right8","p127Left4Right9"]} and k in groups and list(c)==["p127Left4Right1","p127Left4Right2","p127Left4Right3","p127Left4Right4","p127Left4Right5","p127Left4Right6","p127Left4Right7","p127Left4Right8","p127Left4Right9"] and [c[x]['sha'] for x in c]==["86e103c958bba67b1463a1b56d1900981dc9ba1b35b9090fe45a4bc97a623460","6f9cf84eecbfbe45253c95ca375ba4a9c5e6478e57f3906ad12f2483df7e3262","474852749c7342d6fa96eacfbe2807a343f8700bf22078d894f5df3963f10392","f9eac6e8166c286548aa3f282dc44aa7499c4367a78ab541638eb29479a26c31","af238563bf3fae8bf11b264186bb44405b09a83039a7d6ee817284e50acac016","eb63555ef3eae8b4082c297dee1e8853c1f055ae846df93bc67e1ccb1bf2ed2f","e531a5f4802d41df768fec16e472b660d89bc5973e1a7ab15f4cf0c8292e08ed","4d1960c0c90a94347f535000b505a93a0cce14b47a8ddea5da12d566b9172732","1010fb46977485b066ec155ed807b9f5f1d2439ce157cd59c65bf0ffdfdbdd2b"] and [len(c[x]['ancestors']) for x in c]==[14,15,16,16,15,16,16,17,17];print('EXACT_GROUP',k,*groups[k],flush=True)
PY
mkdir -p "$root"
# Exact pinned static lint prior to warm or kernel execution.
bash "$pkg/verify-p127-left4-right-bounded-warm.sh" --dry /dev/null "$root/static-dry" "$shard"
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
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-p127-left4-right-bounded-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/actual-result.json "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
