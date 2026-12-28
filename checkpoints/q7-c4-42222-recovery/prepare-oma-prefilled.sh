#!/usr/bin/env bash
# Exact upstream source transport only. Prefill the 15 official pinned public Git blobs.
set -euo pipefail
umask 077
pin=26b4f6bc54ca49aa93a9f51111849daac01d9519
vendor="$1"; pins="$2"; dest="$3"
test -d "$vendor" && test -f "$pins" && test ! -e "$dest"
test "$(wc -l < "$pins")" = 15
git init -q "$dest"
git -C "$dest" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$dest" config remote.origin.promisor true
git -C "$dest" config remote.origin.partialclonefilter blob:none
while read -r blob digest name; do
  test -f "$vendor/$name"
  printf '%s  %s\n' "$digest" "$vendor/$name" | sha256sum --quiet -c -
  test "$(git -C "$dest" hash-object -w -- "$vendor/$name")" = "$blob"
done < "$pins"
echo 'Verified and prefilled all 15 exact public upstream Git blobs'
# Fetch only original commit and tree metadata; never manufacture original commit or tree.
git -C "$dest" -c protocol.version=2 fetch --no-tags --filter=blob:none --depth=1 origin "$pin"
test "$(git -C "$dest" rev-parse FETCH_HEAD)" = "$pin"
test "$(git -C "$dest" rev-parse 'FETCH_HEAD^{tree}')" = 24877a2a6f7a91c282ebee6b2ca31c0fe9dfcbd8
while read -r blob digest name; do
 test "$(git -C "$dest" rev-parse "$pin:$name")" = "$blob"
done < "$pins"
cut -d ' ' -f3 "$pins" | sed 's|^|/|' | git -C "$dest" sparse-checkout set --no-cone --stdin
git -C "$dest" checkout -q --detach "$pin"
test "$(git -C "$dest" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$dest" status --porcelain)"
while read -r blob digest name; do
 test "$(git -C "$dest" hash-object -- "$dest/$name")" = "$blob"
 printf '%s  %s\n' "$digest" "$dest/$name" | sha256sum --quiet -c -
done < "$pins"
echo 'Exact original OMA HEAD, tree, 15 Git objects and working file SHA256 all verified'
