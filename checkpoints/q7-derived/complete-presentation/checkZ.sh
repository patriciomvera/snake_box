set -euo pipefail
src=$PWD/lower/src
mkdir rawZ
unzip -q "$1" trim.py prepare.py split.py p.lrat.xz p.cnf root_ids PARTS.sha256 -d rawZ
xz -dc rawZ/p.lrat.xz >rawZ/p.lrat
python3 makecert.py rawZ trialZ
cd trialZ
sha256sum -c ../rawZ/PARTS.sha256
for m in Z123556{Logic,Roots,Checker,Base,Part001,Refutation}; do
 cp "$src/$m.lean" .
 LEAN_PATH="$PWD" lean -j1 -s65536 -o "$m.olean" "$m.lean"
done
