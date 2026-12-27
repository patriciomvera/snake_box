set -euo pipefail
src=$PWD/upper/src
cd trialG
{ echo 'import Std'; sed -n '2p;5,9p' "$src/Glued.lean"; echo 'end Higher.Glued'; } >SixPair.lean
mkdir -p parts
for f in partsZ/*.gz; do gzip -dc "$f" > "parts/$(basename "$f" .gz)"; done
sha256sum -c partHashes
for m in SixPair G9{Roots,Logic,Checker,Base,Part00{1..9},Refutation}; do
 if [[ $m != SixPair ]]; then cp "$src/$m.lean" .; fi
 echo "$m"
 LEAN_PATH="$PWD" lean -j1 -s65536 -o "$m.olean" "$m.lean"
done
