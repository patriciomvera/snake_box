set -euo pipefail
src=$PWD/upper/src
cd trialV
sed -n '3,27p' "$src/VCommon.lean" > VCommon.lean
gzip -dc partsZ/001.gz >parts/001
sha256sum -c partHashes
for m in VCommon V36a33{Roots,Checker,Base,Part001,Refutation}; do
 if [[ $m != VCommon ]]; then cp "$src/$m.lean" .; fi
 LEAN_PATH="$PWD" lean -j1 -s65536 -o "$m.olean" "$m.lean"
done
