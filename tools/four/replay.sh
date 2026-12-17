#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
sha256sum -c --quiet SHA256SUMS
base=$(realpath "${1:?foundation}")
prior=$(realpath "${2:?checked directory containing Both.olean and EndPorts.olean}")
shift 2
[[ -s "$prior/Both.olean" && -s "$prior/EndPorts.olean" ]]
(cd "$base"; echo '9f7ffc80dc988619e34cc9b7d27654cb7a0b47611513900d560a58671a2f5770  SHA256SUMS'|sha256sum -c -; grep '  objects/' SHA256SUMS|sha256sum --quiet -c -)
export LEAN_PATH="$PWD:$base/objects:$prior"
for d in "$@";do LEAN_PATH="$LEAN_PATH:$(realpath "$d")";done
for d in "$prior"/Q7-??????;do
  if [[ -d "$d" ]];then LEAN_PATH="$LEAN_PATH:$d";fi
done
for m in OddList AllCover Routes Reuse; do
 lean -s65536 -o "$m.olean" "$m.lean"
done
sha256sum -c --quiet CERTIFICATES.sha256
while read -r hash z;do
 dir=${z%.zip}
 code=${dir#Q7-}
 if [[ ! -d "$dir" ]];then unzip -q "$z" -d "$dir";fi
 if [[ ! -s "$dir/completed.sha256" ]] || ! (cd "$dir" && sha256sum --quiet -c completed.sha256); then
    bash "$dir/replay.sh" "$base"
    (cd "$dir" && sha256sum *.olean *.lean >completed.sha256)
 fi
 export LEAN_PATH="$LEAN_PATH:$PWD/$dir"
done < CERTIFICATES.sha256
lean -s65536 -o Four.olean Four.lean | tee replay.log
diff -u audit.log replay.log
