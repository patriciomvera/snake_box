set -euo pipefail
# Start in an empty Linux work directory. Arguments are the SixFinish directory and the Forty directory.
D=$(realpath "$1"); OUT=$(realpath "$2"); foundation=$(realpath "$3")
export D OUT W=$PWD TMPDIR=$PWD
lean --version|grep 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
echo "5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1  $foundation"|sha256sum -c -
unzip -q "$foundation" -d base
(cd base;sha256sum --quiet -c BASE.sha256)
(cd "$D";sha256sum --quiet -c SIX-SHA256SUMS)
unzip -q "$D/ExactBridges.zip"
sha256sum --quiet -c SHA256SUMS
export LEAN_PATH="$W:$W/Six:$W/base/objects"
(cd "$OUT";sha256sum --quiet -c Tools40.sha256)
unzip -oq "$OUT/Tools40.zip"
bash checkerG.sh
for m in Forty Family Cover9 Cover7 Cover11 Cover25 Cover33;do
 (cd "$OUT";sha256sum --quiet -c "$m.sha256")
 unzip -oq "$OUT/$m.zip"
 sha256sum --quiet -c "$m.ok"
done
