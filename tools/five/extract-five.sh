#!/bin/bash
set -euo pipefail
# Empty directory for extraction. The dependencies and exports have separate locations.
z=$(realpath "$1"); pins=$(realpath "$2")
groups=(1231 1221 127 409 40331 40332 40333 40334 40251 40252 40351 40352 40353 40111 40112 407)
(cd "$z";sha256sum --quiet -c Source.sha256)
unzip -oq "$z/FiveSources.zip"
unzip -oq "$z/Assembly.zip"
for g in "${groups[@]}";do
 unzip -oq "$z/Source-$g.zip"
 if [[ -s "$z/Trace-$g.zip" ]];then unzip -oq "$z/Trace-$g.zip";else cat "$z"/Trace-"$g".gz.??? >"P$g/p.lrat.gz";fi
 (cd "P$g";sha256sum --quiet -c solved trimmed)
done
bash check-source.sh "$pins" "${groups[@]}"
