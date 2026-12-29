#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && "$3" =~ ^p127Last751B(Known[1-4]|Altered[1-3])$ ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK p127Last751BKnown1|...|p127Last751BAltered1"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
test "$(git -C "$pkg" rev-parse HEAD)" = 678a55f4b9860ac1a13ec0f674754631fa05ee03
(cd "$pkg"; echo 'facbc1f30005cff477c36ab785e6ee3953ab6a9b83c9687a7d4e6aca2f43fe29  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'dda4db73ea78c32da7113f6f66dc87e151c9fe4b62824a3ad519f50bdae95f01  verify-p127-pure-warm.sh' | sha256sum -c -; echo 'd61dacdd6a51a49fff7206f05188fd08ee09e908fd109336cb446a3581b17bcd  H4-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c H4-SHA256SUMS; echo '37c45168192517b4a356272985544cecfe50aaab686a23772319b32727c6754c  P127-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-SHA256SUMS; echo '5c5239482b8fd98d64871e6f59954047708e645afc9e6119e83d025d4510035b  P127-PURE-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-SHA256SUMS; echo '8128645ea69228d66ae6b6b1ce9a5f2ed2a14fd96a091babffb61151ffb6b6c7  P127-PURE-H1-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H1-SHA256SUMS; echo 'af227b24d4ca52c243d2c0f7d6e37fb18476bf6e8d11baf5628b0bf6f3fc51b1  P127-PURE-H11-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PURE-H11-SHA256SUMS; echo '7d26ceffcf56748c471bb7ad75a173e8a65763636ad796bd714e1055d8719e01  P127-LEFT-CHAIN-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT-CHAIN-SHA256SUMS; echo '0563d0dc3c490fa26982f7d39ec6fa1c64ecb6aa9877082a7882ab08866a386a  P127-PACKET2-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-PACKET2-BOUNDED-SHA256SUMS; echo 'cecbd9abd5c701ec20b338a0029b40a8833a70bb228925f81633d602bd1a5293  P127-LEFT5-RIGHT-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT5-RIGHT-BOUNDED-SHA256SUMS; echo '0a0b121607a664dc5167ab5c40f86543ea272a015794f058b840ed151dd8dc24  P127-LEFT4-RIGHT-BOUNDED-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT4-RIGHT-BOUNDED-SHA256SUMS; echo 'bee2af93c0dda2729c6c2b5e6d9e172f22a5cdb3855497c5565d6f5558a1f1da  P127-LEFT3-ROOT-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-LEFT3-ROOT-SHA256SUMS; echo 'f549e68e67b49f1ab9b8566cddb692cfa324ee1002a9dcdb656c73f1d6199031  P127-NATIVE-INDEPENDENT-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-INDEPENDENT-SHA256SUMS; echo '0aa1ff3cc919fff3c0b4a36d9dd74161cdcdfa09706225e70d4084619f8b52ee  P127-NATIVE-NEXT-SIX-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-NEXT-SIX-SHA256SUMS; echo '6c5447613cb82687926c106e0606035980b383b9ab7b81ddc0729ec151349928  P127-NATIVE-SMALL17-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SMALL17-ROOTS-SHA256SUMS; echo 'f6787b085dde4e206e296302295c2ae16a6f61435a7b6e9cf4d7088d24abd3dc  P127-NATIVE-SMALL19-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SMALL19-ROOTS-SHA256SUMS; echo 'd4a0eab1478bedf149c995cd64c64a4f62539b03dc9dfbc071ffb8f7882fdbdf  P127-NATIVE-MID37-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-MID37-ROOTS-SHA256SUMS; echo '0b6dee89f9c47888d695560370ad34a868c32db902409162e0cf7ca284c18ebd  P127-NATIVE-MID37-RIGHT-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-MID37-RIGHT-ROOTS-SHA256SUMS; echo '90c655e283f7c4e1d052526d76940da6e061f328b16589b92359f508404da2c6  P127-NATIVE-SECOND37-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SECOND37-ROOTS-SHA256SUMS; echo '1bcbe8a4b8fffc68efeb774be992e9745d40cc1248377473e338acf975c6be34  P127-NATIVE-SECOND37-RIGHT-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SECOND37-RIGHT-ROOTS-SHA256SUMS; echo '758e17caf228bf5737559adb7cea6f247e6b9e7297891282f53c11d483150933  P127LAST751B-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127LAST751B-ROOTS-SHA256SUMS; echo '27526e75f25f63b2318deff719f90200e6bebe650d4973ebaccf3836df2b20b6  P127LAST751B-PACKETS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127LAST751B-PACKETS-SHA256SUMS)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases-p127last751b-packets.json'));g=json.load(open(p/'groups-p127last751b-packets.json'));k=sys.argv[2];assert g=={"p127Last751BKnown1":["p127Last751BPacket1","p127Last751BPacket2","p127Last751BPacket3","p127Last751BPacket6"],"p127Last751BKnown2":["p127Last751BPacket7","p127Last751BPacket8","p127Last751BPacket9","p127Last751BPacket10"],"p127Last751BKnown3":["p127Last751BPacket11","p127Last751BPacket12","p127Last751BPacket13","p127Last751BPacket14"],"p127Last751BKnown4":["p127Last751BPacket15","p127Last751BPacket17","p127Last751BPacket18","p127Last751BPacket19"],"p127Last751BAltered1":["p127Last751BPacket4"],"p127Last751BAltered2":["p127Last751BPacket5"],"p127Last751BAltered3":["p127Last751BPacket16"]} and k in g and all(c[x]['type']=='step' for x in g[k]);print('EXACT_GROUP',k,*g[k],flush=True)
PY
mkdir -p "$root"
# Exact pinned static lint prior to warm or kernel execution.
bash "$pkg/verify-p127last751b-packets-warm.sh" --dry /dev/null "$root/static-dry" "$shard"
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
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-p127last751b-packets-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/actual-result.json "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
