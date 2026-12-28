#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# -ge 4 && "$2" == /* && ! -e "$2" && "$3" =~ ^G[0-9]{3}$ ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK GROUP_ID"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"; shift 3; expected=("$@")
test "$(git -C "$pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
(cd "$pkg"; echo '5128ad421d24ce01d56c89c0a4cd5b0258502e8474eed7b0771887491a636896  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'b8bb1c2ae759893dd562806ae30acdc5217540392ead25c1d7170e0c7b3938b7  GROUPS.json' | sha256sum -c -; echo '4fdbf599a96bdd2c0aba846e6e325edf8db86c10f3748c4c37ce1a4253ffa818  verify-dormant-group-warm.sh' | sha256sum -c -; echo 'c7fd57c740f7319e64cbfc15885d6579dd7bf9a49c4b6fc0fe8c524cc7b7dc21  materialize-terminal-repair.py' | sha256sum -c -; echo 'a08e23c03382d8b02f249e9d3ae41eefc36c9baa5d54fe2eb12935f1cbaaa0d1  terminal-repair-manifest-v2.json' | sha256sum -c -; echo 'b899fce27f6b0669fb1906fee16cb004571e2a854705ca411d075e74ee7b67b5  verify-terminal-group-generic-warm.sh' | sha256sum -c -)
python3 -I - "$pkg" "$shard" "${expected[@]}" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);g=json.load(open(p/'GROUPS.json'));c=json.load(open(p/'cases.json'));k=g['groups'][sys.argv[2]]['keys'];assert len(c)==259 and len(g['groups'])==51 and g['groups'][sys.argv[2]]['kind']=='step' and k==sys.argv[3:] and len(set(k))==len(k) and not set(k)&set(g['activeExcluded']) and not set(k)&{'R2222221','R2222222'};print('EXACT_GROUP',sys.argv[2],*k,flush=True)
PY
python3 -I "$pkg/materialize-terminal-repair.py" "$pkg" "$pkg/terminal-repair-manifest-v2.json" "$shard" "${expected[@]}"
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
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
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$pkg/verify-terminal-group-generic-warm.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/"*/ancestor-stage.log "$root/check/receipts/"*/ancestor-warm.log "$root/check/receipts/"*/check.log; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 12000 "$f"; }; done
fi
exit "$rc"
