set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
lean --version | grep -F '4.33.1'
for src in Region Main3 Slice3 Test32 Band BandB BandC Look Speed SpeedB SpeedC; do
  /usr/bin/time -v lean -j1 -s65536 -o "$src.olean" "$src.lean"
done
