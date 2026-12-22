#!/usr/bin/env bash
set -euo pipefail
bank=$(realpath "${1:?Pass the directory containing the four verified archives}")
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
cd "$out"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
cp "$src"/{Masks26,Apply26}.lean "$src"/../Definitions.lean .
unset LEAN_PATH
lean -j1 -s65536 -o Masks26.olean Masks26.lean > masks.log &
first=$!
lean -j1 -o Definitions.olean Definitions.lean
wait "$first"
cmp masks.log "$src/masks.log"
test "$(sha256sum "$bank"/Q7-C3-Extended26.tar.xz|cut -d' ' -f1)" = 31ab871ce3b867825401a3e0af580fdd40baf6e3ca9fd904ae0ee26cfd98bc96
mkdir -p saved
tar xf "$bank"/Q7-C3-Extended26.tar.xz -C saved
(cd saved; sha256sum -c --quiet sources.sha256; while read -r m; do sha256sum --quiet -c "$m.sha256"; done <modules)
export LEAN_PATH="$PWD:$PWD/saved/objects"
while read -r digest name; do
 f="$bank"/$name
 if test "$name" = Higher-base.zip && ! test -f "$f"; then f="$bank"/higher/$name; fi
 echo "$digest  $f" | sha256sum -c -
 unzip -nq "$f" 'objects/*.olean' -d "$digest"
 export LEAN_PATH="$LEAN_PATH:$PWD/$digest/objects"
done <saved/dependencies.sha256
lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o Apply26.olean Apply26.lean | tee apply.log
cmp apply.log "$src/apply.log"
echo "Verified in $out"
