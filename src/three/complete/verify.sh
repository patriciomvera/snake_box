#!/usr/bin/env bash
# Verified-object import by default. "source" builds just this layer.
set -euo pipefail
bank=$(realpath "${1:?usage: verify.sh BANK [import|source] [HANDOFF_ZIP]}")
mode=${2:-import}
kai=$(realpath "${3:-$bank/Q7-C3-Kai-donor-handoff.zip}")
[[ $mode == import || $mode == source ]] || exit 2
cd "$(dirname "$0")"
here=$PWD
seal=$(tail -1 dependencies.sha256 | awk '{print $2}')
[[ $seal =~ ^Q7-C3-Roll[0-9]+\.tar\.xz$ ]] || exit 2
source_path() {
  local dir
  for dir in . ../roll344 ../roll336 ../roll326 ../frontier ../after318 ../roll281; do
    if [[ -f "$dir/$1.lean" ]]; then printf '%s/%s.lean' "$dir" "$1"; return; fi
  done
  return 1
}
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
sha256sum --quiet -c sources.sha256
unset LEAN_PATH LEAN_CORE_COPY LEAN_SRC_PATH
work=$(mktemp -d "${TMPDIR:-/tmp}/frontier.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR=$work
mkdir "$work/base" "$work/roll" "$work/build"
while read -r digest name; do
  file=$bank/$name
  case "$name" in
    Q7-C3-Kai-donor-handoff.zip) file=$kai ;;
    Higher-base.zip) [[ -f $file ]] || file=$bank/higher/$name ;;
    Q7-D700-full.zip) [[ -f $file ]] || file=$bank/Q7-D700-full_2.zip ;;
    $seal) [[ $mode == import ]] || continue ;;
  esac
  printf '%s  %s\n' "$digest" "$file" | sha256sum --quiet -c -
done < dependencies.sha256

# The pinned 197 verifier unpacks all predecessor layers into this fresh TMPDIR.
tar -xJf "$bank/Q7-C3-197.tar.xz" -C "$work/base"
bash "$work/base/verify.sh" "$bank" "$kai" >"$work/base-audit"
envfiles=("$work"/kai.*/env)
[[ ${#envfiles[@]} == 1 ]]
source "${envfiles[0]}"
cd "$here"
if [[ $mode == import ]]; then
  tar -xJf "$bank/$seal" -C "$work/roll"
  (cd "$work/roll"; sha256sum --quiet -c SHA256SUMS)
  while read -r m; do
    cmp "$(source_path "$m")" "$work/roll/$m.lean"
    test -s "$work/roll/objects/$m.olean"
  done < modules
  for f in modules AuditRoll.lean ledger.tsv donors.tsv pending.txt ready.txt awaiting-donors.tsv; do
    cmp "$f" "$work/roll/$f"
  done
  export LEAN_PATH="$work/roll/objects:$LEAN_PATH"
else
  export LEAN_PATH="$work/build:$LEAN_PATH"
  mkdir "$work/src"
  while read -r m; do
    cp "$(source_path "$m")" "$work/src/"
  done < modules
  while read -r m; do
    (cd "$work/src"; lean -j1 -M 4000 -o "$work/build/$m.olean" "$m.lean")
  done < modules
fi
lean -j1 AuditRoll.lean | tee "$work/result"
diff -u expected.txt "$work/result"

# Compose with the Heavy25Closed and Total26 layers, in a clean directory.
mkdir "$work/ext26" "$work/final"
if [[ $mode == import ]]; then
  archive="$bank/Q7-C3-Extended26.tar.xz"
  printf '31ab871ce3b867825401a3e0af580fdd40baf6e3ca9fd904ae0ee26cfd98bc96  %s\n' "$archive" | sha256sum --quiet -c -
  tar -xJf "$archive" -C "$work/ext26"
  (cd "$work/ext26"; sha256sum --quiet -c "$here/../extended/sources.sha256"
    while read -r m; do sha256sum --quiet -c "$m.sha256"; done <modules)
else
  mkdir "$work/ext26/objects"
  (cd "$here/../extended"; sha256sum --quiet -c sources.sha256
    export LEAN_PATH="$work/ext26/objects:$LEAN_PATH"
    while read -r m; do lean -j1 -M 3150 -o "$work/ext26/objects/$m.olean" "$m.lean"; done <modules)
fi
export LEAN_PATH="$work/final:$work/ext26/objects:$LEAN_PATH"
for m in Complete348 ThreeClosed; do
  lean -j1 -M 3150 -o "$work/final/$m.olean" "$m.lean"
done
lean -j1 -s65536 AuditThree.lean |tee "$work/three"
diff -u three-expected.txt "$work/three"
