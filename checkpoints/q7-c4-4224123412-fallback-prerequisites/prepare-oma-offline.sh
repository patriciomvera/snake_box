#!/usr/bin/env bash
# Reconstitute the original public upstream sparse Git checkout with no upstream network.
set -euo pipefail
umask 077
export GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0
pin=26b4f6bc54ca49aa93a9f51111849daac01d9519
vendor="$1"; pins="$2"; dest="$3"; metadata="$4"
test -d "$vendor" && test -f "$pins" && test -d "$metadata" && test ! -e "$dest"
test "$(wc -l < "$pins")" = 15
test "$(sha256sum "$metadata/chunks.sha256"|cut -d' ' -f1)" = 8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2
test "$(sha256sum "$metadata/objects.txt"|cut -d' ' -f1)" = fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5
(cd "$metadata"; sha256sum --quiet -c chunks.sha256)
git init -q "$dest"
# Intentionally no working network remote. Standard partial-clone promisor metadata.
git -C "$dest" remote add origin file:///nonexistent-oma-offline
git -C "$dest" config remote.origin.promisor true
git -C "$dest" config remote.origin.partialclonefilter blob:none
printf '%s\n' "$pin" > "$dest/.git/shallow"
while read -r blob digest name; do
  test -f "$vendor/$name"
  printf '%s  %s\n' "$digest" "$vendor/$name" | sha256sum --quiet -c -
  test "$(git -C "$dest" hash-object -w -- "$vendor/$name")" = "$blob"
done < "$pins"
echo 'Verified and prefilled all 15 exact public upstream Git blobs'
pack="$(mktemp -p "$dest/.git" metadata.XXXXXXXX.pack)"
while read -r digest part; do
  [[ "$part" =~ ^part-[0-9]{2}\.b64$ ]] || exit 64
  base64 -d "$metadata/$part" >> "$pack"
done < "$metadata/chunks.sha256"
test "$(stat -c '%s' "$pack")" = 4521249
printf '%s  %s\n' 6d4ae1488fa3ddb5f8cf3c4b5edf24e80292457702a71a0c07f1464825b19e47 "$pack" | sha256sum -c -
git -C "$dest" index-pack --fsck-objects --stdin --promisor < "$pack"
idx="$dest/.git/objects/pack/pack-a824415e46ed60fddbb957c39294fcc995153a6e.idx"
test -s "$idx"
git -C "$dest" verify-pack -v "$idx" | awk '$2=="tree" || $2=="commit" || $2=="blob" || $2=="tag" {print $1" "$2" "$3}' | LC_ALL=C sort | cmp - "$metadata/objects.txt"
test "$(git -C "$dest" rev-parse "$pin^{tree}")" = 24877a2a6f7a91c282ebee6b2ca31c0fe9dfcbd8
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
git -C "$dest" fsck --connectivity-only --no-dangling
echo 'OFFLINE exact original OMA HEAD, tree, 184 public metadata objects, 15 pinned blobs, clean sparse checkout: verified'
