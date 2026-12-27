#!/bin/bash
# Start in a new Linux directory. The first argument points to the downloaded checkpoint.
set -euo pipefail
z=$(realpath "$1")
u=$PWD
lean --version|grep 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
(cd "$z";sha256sum --quiet -c Source.sha256)
if ! test -s Higher-base.zip;then cat "$z"/Higher-base.zip.00{1..4} >Higher-base.zip;fi
echo "5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1  Higher-base.zip"|sha256sum -c -
unzip -oq Higher-base.zip -d base
(cd base;sha256sum --quiet -c BASE.sha256)
for f in "$z"/Core-*.zip "$z"/FiveSources.zip "$z"/Assembly.zip;do unzip -oq "$f";done
for f in *.ltar;do test -s "${f%.ltar}.olean" || leantar -x "$f";done
sha256sum --quiet -c base5.hash
sha256sum --quiet -c MustExit.ok Orient.ok Subsets.ok Direct4033.ok
export LEAN_PATH="$u:$u/base/objects"
build() {
 for f in "$@";do
  m=${f%.lean}
  if test -s "$m.replayed";then sha256sum --quiet -c "$m.replayed";continue;fi
  lean -j1 -s65536 -o "$m.olean" "$m.lean" >"$m.replay.log" 2>&1 || { head -10 "$m.replay.log";exit 1; }
  if grep -E 'sorry|native|error:' "$m.replay.log";then exit 1;fi
  sha256sum "$m.lean" "$m.olean" >"$m.replayed"
 done
}
groups=(1231 1221 127 409 40331 40332 40333 40334 40251 40252 40351 40352 40353 40111 40112 407)
for n in "${groups[@]}";do
 p=P$n
 unzip -oq "$z/Source-$n.zip"
 if [[ -s "$z/Trace-$n.zip" ]];then unzip -oq "$z/Trace-$n.zip";else cat "$z"/Trace-"$n".gz.??? >"$p/p.lrat.gz";fi
 export LEAN_PATH="$u/$p:$LEAN_PATH"
 (cd "$p";sha256sum --quiet -c solved trimmed)
 if [[ ${CHECK_INPUTS_ONLY:-0} = 1 ]];then continue;fi
 if compgen -G "$z/Cache-$n-*.zip" >/dev/null;then
  for c in "$z"/Cache-"$n"-*.zip;do unzip -oq "$c";done
  (cd "$p";sha256sum --quiet -c SEALED
   for f in *.ltar;do test -s "${f%.ltar}.olean" || leantar -x "$f";done
   sha256sum --quiet -c *.record)
  continue
 fi
 (
 cd "$p"
 if ! test -s generated;then
  gzip -dc p.lrat.gz >p.lrat
  sed -e "s/Reach61/$p/g;s/CertFive/$p/g" "$u/trim61.py" >trim.py
  if [[ $n == 407 || ${#n} == 5 ]];then python3 "$u/compact.py";fi
  mkdir -p generate;cd generate
  cp "$u/physical.py" .
  ln -sf ../p.lrat .;ln -sf ../p.cnf .
  WRITE_PACKETS=1 python3 ../trim.py
  cmp root_ids ../root_ids;cmp partHashes ../partHashes
  cd ..;echo yes > generated
 fi
 build "${p}Roots" "${p}Link" "${p}Checker" "${p}Base"
 mkdir -p parts
 for f in "$p"Part???.lean;do
  m=${f%.lean};j=${m: -3}
  if ! test -s "$m.replayed";then
   gzip -dc "generate/partsZ/$j.gz" >"parts/$j"
   grep "parts/$j$" partHashes |sha256sum --quiet -c -
  fi
  build "$m"
  if [[ -f parts/$j ]] && cmp -s <(gzip -dc "generate/partsZ/$j.gz") "parts/$j";then rm -- "parts/$j";fi
 done
 build "${p}Refutation" "${p}Closed"
 )
done
if [[ ${CHECK_INPUTS_ONLY:-0} = 1 ]];then echo 'Certificate inputs verified.';exit 0;fi
for m in Done1231 Done1221 Done127 Done409 Done4033;do sha256sum --quiet -c "$m.ok";done
build FinalFive
printf 'import FinalFive\n#check Higher.five_crossings_impossible\n#print axioms Higher.five_crossings_impossible\n' > VerifyFinal.lean
lean -j1 VerifyFinal.lean |tee VerifyFinal.log
grep -F "Higher.five_crossings_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]" VerifyFinal.log
