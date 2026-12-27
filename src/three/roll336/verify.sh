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
  for dir in . ../roll326 ../frontier ../after318 ../roll281; do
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

# Optional composition with total 26. Use checked objects from an extracted
# Q7-C3-Extended26 checkpoint, after verifying it against the public sources.
if [[ -n ${EXTENDED26:-} ]]; then
  ext=$(realpath "$EXTENDED26")
  (cd ../extended; sha256sum --quiet -c sources.sha256)
  (cd "$ext"; sha256sum --quiet -c "$here/../extended/sources.sha256"
    while read -r m; do sha256sum --quiet -c "$m.sha256"; done < modules)
  mkdir "$work/join"
  export LEAN_PATH="$work/join:$ext/objects:$LEAN_PATH"
  (cd ../roll326; lean -j1 -M 3150 -o "$work/join/Axes.olean" Axes.lean)
  for m in Join336; do
    lean -j1 -M 3150 -o "$work/join/$m.olean" "$m.lean" >>"$work/composed"
  done
  diff -u join-expected.txt "$work/composed"
  cat "$work/composed"
fi
