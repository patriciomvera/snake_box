#!/usr/bin/env bash
# Full kernel replay of the new proof on top of SixFinish. Run in an EMPTY directory.
set -euo pipefail
export D=$(realpath "$1") OUT=$(realpath "$2")
archive=$(realpath "$3")
test "$PWD" != "$D" && test "$PWD" != "$OUT"
(cd "$OUT";sha256sum --quiet -c SOURCES.sha256 INPUTS.sha256)
source "$OUT/restore40.sh" "$D" "$OUT" "$archive"
cp "$OUT/packetG.sh" "$OUT/saveSet.sh" .
# Load the existing foundation. Recompile the new common rules and reductions.
for m in Forty Family Cover9 Cover7 Cover11 Cover25 Cover33;do
 lean -j2 -s65536 -o "$m.olean" "$m.lean" >"$m.log"
done
for n in 9 7 11 25 33;do
 p=G$n
 if test -f "$OUT/$p-sealed.sha256";then
  (cd "$OUT";sha256sum --quiet -c "$p-sealed.sha256")
  continue
 fi
 if ! test -f "$p/trace/ready";then
  unzip -q "$OUT/$p-inputs.zip" -d "$p" -x 'trace/*'
  bash prepG.sh "$n"
 fi
 unzip -p "$OUT/$p-inputs.zip" root_ids|cmp - "$p/root_ids"
 unzip -p "$OUT/$p-inputs.zip" trace/partHashes|cmp - "$p/trace/partHashes"
 if ! test -f "$p.jobs";then python3 link40.py "$n";fi
 python3 closed.py "$n" >"$p"Closed.lean
 (cd "$OUT/source/$p";sha256sum --quiet -c SHA256SUMS)
 while IFS= read -r name; do file=$name; case $file in ./trace/*) file="$p/$file";; esac; cmp "$file" "$OUT/source/$p/$name";done < <(cd "$OUT/source/$p";find . -name '*.lean')
 bash runG.sh "$n"
 bash saveSet.sh "$n"
done
# The assembly command in README runs in its own empty work directory.
