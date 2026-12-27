#!/usr/bin/env bash
set -euo pipefail
bank=$(realpath "${1:?usage: verify.sh BANK [import|source]}")
mode=${2:-import}
cd "$(dirname "$0")"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
sha256sum --quiet -c sources.sha256
unset LEAN_PATH LEAN_CORE_COPY LEAN_SRC_PATH
work=$(mktemp -d "${TMPDIR:-/tmp}/extended.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work/objects"
mkdir "$work/objects"
while read -r digest name; do
  f=$bank/$name
  if [[ $name == Higher-base.zip && ! -f $f ]]; then f=$bank/higher/$name; fi
  printf '%s  %s\n' "$digest" "$f" | sha256sum --quiet -c -
  unzip -q "$f" 'objects/*.olean' -d "$work/$digest"
  export LEAN_PATH="$LEAN_PATH:$work/$digest/objects"
done <dependencies.sha256
case $mode in
  import)
    while read -r m; do
      sha256sum --quiet -c "$m.sha256"
      cp "objects/$m.olean" "$work/objects/"
    done <modules ;;
  source)
    while read -r m; do
      lean -j1 -M 3150 -o "$work/objects/$m.olean" "$m.lean"
    done <modules ;;
  *) exit 2 ;;
esac
lean -j1 Audit.lean | tee "$work/audit"
diff -u expected.txt "$work/audit"
