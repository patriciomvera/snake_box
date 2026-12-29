#!/usr/bin/env bash
# Exact U19 sixth root6; public source-only transport; one native 32GB HF worker. No credentials or submission.
set -euo pipefail
umask 077
[[ $# == 2 && "$1" == root6 && "$2" == /* && ! -e "$2" ]] || exit 64
root="$2";mkdir "$root"
trap 'r=$?; printf "Q7_U19_HF_EXIT %s\n" "$r"' EXIT
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
for x in git curl tar python3 sha256sum timeout /usr/bin/time;do command -v "$x" >/dev/null;done
python3 - <<'PY'
import pathlib
m={x.split(':',1)[0]:int(x.split()[1])*1024 for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.split()[1].isdigit()}
assert m['MemTotal']>=28*1024**3 and m['MemAvailable']>=20*1024**3 and m['SwapTotal']==0,m
c=pathlib.Path('/sys/fs/cgroup/memory.max')
if c.exists() and c.read_text().strip()!='max':assert int(c.read_text())>=28*1024**3
print('Q7_U19_HF_NATIVE_MEM_OK',m['MemTotal'],m['MemAvailable'],m['SwapTotal'])
PY
fetchpin(){
 local dir="$1" pin="$2" path="$3"
 git init -q "$dir"
 git -C "$dir" remote add origin https://github.com/patriciomvera/snake_box.git
 for delay in 0 20 40;do sleep "$delay";git -c credential.helper= -C "$dir" fetch --depth=1 --no-tags --filter=blob:none origin "$pin" && break;done
 git -C "$dir" sparse-checkout set "$path"
 git -C "$dir" checkout -q --detach "$pin"
 [[ "$(git -C "$dir" rev-parse HEAD)" == "$pin" && -z "$(git -C "$dir" status --porcelain)" ]]
}
fetchpin "$root/old" 5a8e37640d4457679becae9480de9ff172a7812b "checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/next-balanced-2176-2826-four-finalmap-stage"
fetchpin "$root/source" "6bf1705f6ec19cec9ba419bf805cf5d023c906c9" "checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/third-balanced-2826-4251-source-only"
fetchpin "$root/stage" "666d62f95f44338c5f51f1d2b30185ce40a998bc" "checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/third-balanced-2826-4251-source-only"
fetchpin "$root/offline" 618dd9f339fd497b0e42d5f1ad7c861c523f9081 checkpoints/q7-c4-42222-recovery
S="$root/stage/checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/third-balanced-2826-4251-source-only";OLD="$root/old/checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/next-balanced-2176-2826-four-finalmap-stage";NEW="$root/source/checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/third-balanced-2826-4251-source-only";V="$root/offline/checkpoints/q7-c4-42222-recovery"
echo 'c622a193987bb2733193d438cd594e2d529a51074d3666955196adaa2baf7d62  '"$S/stage-sixth-root6.py" | sha256sum -c -
echo '8a149b57a6c16aa0165fa44d92425f3bb9e120f2b0a423fcff9c635350faf862  '"$S/SIXTH-ROOT6-SCOPE.json" |sha256sum -c -
curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors "https://raw.githubusercontent.com/patriciomvera/snake_box/6724b67e6689a4de1b89b9c19cdf3c0b4c740ca3/checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1/third-balanced-2826-4251-source-only/run-sixth-root6-hf-native.sh" -o "$root/run-native.sh"
echo '78d677df8d4f229ac2f80f892a91cbe7f9d3ad2cc6867da27e3fb896dbf514b5  '"$root/run-native.sh"|sha256sum -c -
python3 -I "$S/stage-sixth-root6.py" --plan "$S/SIXTH-ROOT6-SCOPE.json" "$OLD" "$NEW" "$root/pkg"
python3 -I "$S/stage-sixth-root6.py" "$S/SIXTH-ROOT6-SCOPE.json" "$OLD" "$NEW" "$root/pkg"
bash "$V/prepare-oma-offline.sh" "$V/oma-vendor" "$root/pkg/oma-objects.txt" "$root/oma" "$V/oma-metadata"
PLAN_ONLY=1 bash "$root/run-native.sh" "$root/pkg" "$root/dry" "$root/oma"
echo "Q7_U19_HF_MANDATORY_PLAN_ONLY_PASSED"
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null|grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6';then
 curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$root/elan.tar.gz"
 tar -xzf "$root/elan.tar.gz" -C "$root" elan-init
 "$root/elan-init" -y --no-modify-path --default-toolchain none
 elan toolchain install "$ELAN_TOOLCHAIN"
fi
lean --version|grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
bash "$root/run-native.sh" "$root/pkg" "$root/run" "$root/oma"
