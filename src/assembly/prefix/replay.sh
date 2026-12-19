#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 && ( $# != 3 || $3 != --prepare-only ) ]]; then
  echo "Usage: bash replay.sh /path/to/open-math-agents /path/to/SnakeInTheBox.lean [--prepare-only]" >&2
  exit 2
fi
oma=$(cd "$1" && pwd)
target=$(realpath "$2")
(cd "$here" && sha256sum --quiet -c SHA256SUMS)
while read -r blob file; do
  if [[ $(git hash-object --no-filters "$oma/$file") != "$blob" ]]; then
    echo "Unexpected Git blob for $file" >&2
    exit 1
  fi
done < "$here/reductions.git-blobs"
work=$(mktemp -d "${TMPDIR:-/tmp}/q7-prefix.XXXXXXXX")
echo "Replay directory $work"
cd "$work"
cp "$here/../../../UPSTREAM.lock" .
cp "$target" SnakeInTheBox.lean
cp "$oma/reductions/SnakeInBox.snake_small_dimensions.R1.lean" .
python3 "$here/../make_slice.py"
mod=SnakeInBox.snake_small_dimensions.R1.H2.R1
ns=OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1
{
  echo 'import PinnedSlice'
  echo 'import CountTransport'
  echo "namespace $ns"
  echo 'open SimpleGraph SnakeInBox'
  sed -n '/^def H2 : Prop :=/,/^$/p' "$oma/reductions/$mod.lean"
  echo "end $ns"
  sed '/^import /d' "$oma/reductions/$mod.H2.R1.lean"
  sed '/^import /d' "$here/PrefixTrace.lean"
  sed '/^import /d' "$here/LocalPrefixBridge.lean"
  echo "#print axioms ${ns}_H2_R1.main"
  for m in spacing early middle late; do echo "#print axioms PrefixCuts.$m"; done
} >TransferCheck.lean
sha256sum -c "$here/generated.sha256"
if [[ ${3:-} == --prepare-only ]]; then exit 0; fi
: "${LEAN_PATH:?Set absolute paths for the matching AllCrossings bank and pinned Mathlib}"
lean --version | grep -F '4.33.1' | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
export LEAN_PATH="$work:$LEAN_PATH"
cp "$here/../CountTransport.lean" .
for m in PinnedSlice CountTransport; do
  lean -j1 -o "$m.olean" "$m.lean"
done
lean -j1 TransferCheck.lean | tee transfer.log
grep -F 'depends on axioms' transfer.log >actual-axioms.txt
diff -u "$here/expected-axioms.txt" actual-axioms.txt
