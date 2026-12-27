#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "${1:?supply extracted checked Orbit001247 with objects and parts}")
out=${2:?supply a new directory for the module overlay}
here=$(cd "$(dirname "$0")" && pwd)
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
(cd "$src"; sha256sum --quiet -c "$here/inputs.sha256")
mkdir "$out"
cd "$out"
mkdir parts
cp "$src"/parts/{014,015} parts/
cp "$src/Link.lean" FourLink001247.lean
cp "$src/Roots.lean" FourRoots001247.lean
cp "$src/Part014.lean" FourPart014.lean
sed 's/^import Link$/import FourLink001247/' "$src/Orbit001247.lean" > Orbit001247.lean
sed 's/^import Part014$/import FourPart014/' "$src/Part015.lean" > Part015.lean
for m in Checker Rules;do
  sed 's/^import Roots$/import FourRoots001247/' "$src/$m.lean" > "$m.lean"
done
cp "$here/"{Verify,CollisionAudit}.lean .
sha256sum --quiet -c "$here/sources.sha256"
export LEAN_PATH="$PWD:$src:$src/objects"
for m in FourRoots001247 Checker Rules FourPart014 Part015 FourLink001247 Orbit001247; do
  lean -j1 -s65536 -o "$m.olean" "$m.lean"
done
lean -j1 Verify.lean
