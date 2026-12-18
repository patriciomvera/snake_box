#!/bin/bash
set -euo pipefail
base=$(realpath "${1:?supply Higher-base.zip}")
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
lean --version | grep 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
echo "5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1  $base" | sha256sum --quiet -c -
w=$(mktemp -d "${TMPDIR:-/tmp}/Q7-bank.XXXXXX")
echo "Isolated build directory $w"
unzip -q "$base" 'objects/*' -d "$w"
export LEAN_PATH="$w:$w/objects"
cd checked
for m in Cross3Lengths Cross3Assembly RankedBanks PortColor Region MaskCheck C3Geometry WindowRows Saturation StarRows StarTree TreeRows EndpointCover LocalLedger Components Joint23 JointA JointB JointC JointD JointE LocalClosed ExtraMasks Child20 Child24 Child60 Siblings BranchCheck Branch0 Branch1 Branch2 Branch3 Branch4 Branch5 ParentClosed AffineBank Images Donor12_0 Donor12_1 Donor12_2 Donor12_3 Donor12_4 Donor12_5 Donor12_6 Donor12_7 Donor12_8 Donor12_9 AffineClosed; do
  lean -j1 -M 9000 -o "$w/$m.olean" "$m.lean"
done
lean Audit.lean
lean RowAudit.lean
lean PrintResidual.lean | diff -u ../residual.txt -
bash ../verify-affine.sh
