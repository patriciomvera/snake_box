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
for m in Cross3Lengths Cross3Assembly RankedBanks PortColor Region MaskCheck C3Geometry WindowRows Saturation StarRows StarTree TreeRows EndpointCover LocalLedger Components Joint23 JointA JointB JointC JointD JointE LocalClosed ExtraMasks Child20 Child24 Child60 Siblings BranchCheck Branch0 Branch1 Branch2 Branch3 Branch4 Branch5 ParentClosed AffineBank Images Donor12_0 Donor12_1 Donor12_2 Donor12_3 Donor12_4 Donor12_5 Donor12_6 Donor12_7 Donor12_8 Donor12_9 AffineClosed RankFront SplitStem Stem12_00 Stem12_01 Stem12_02 Stem12_03 Stem12_04 Stem12_05 Stem12_06 Stem12_07 Stem12_08 Stem12_09 Stem12_10 Stem12_11 Stem12_12 Stem12_13 Stem12_14 Stem12_15 Stem12_16 Stem12_17 Stem12_18 Stem12_19 Stem12_20 Stem12_21 Stem12_22 Stem12_23 Stem12_24 Stem12_25 Stem12_26 Stem12_27 Stem12_28 Stem12_29 Stem12_30 Stem12_31 Rank12Closed Front09 Split09 Stem09_00 Stem09_01 Stem09_02 Stem09_03 Stem09_04 Stem09_05 Stem09_06 Stem09_07 Stem09_08 Stem09_09 Stem09_10 Stem09_11 Stem09_12 Stem09_13 Stem09_14 Stem09_15 Stem09_16 Stem09_17 Stem09_18 Stem09_19 Stem09_20 Stem09_21 Stem09_22 Stem09_23 Stem09_24 Stem09_25 Stem09_26 Stem09_27 Stem09_28 Stem09_29 Stem09_30 Stem09_31 Stem09_32 Rank09Closed Front10 Split10 Stem10_00 Stem10_01 Stem10_02 Stem10_03 Stem10_04 Stem10_05 Stem10_06 Stem10_07 Stem10_08 Stem10_09 Stem10_10 Stem10_11 Stem10_12 Stem10_13 Stem10_14 Stem10_15 Stem10_16 Stem10_17 Stem10_18 Stem10_19 Stem10_20 Stem10_21 Stem10_22 Stem10_23 Stem10_24 Stem10_25 Stem10_26 Stem10_27 Stem10_28 Stem10_29 Stem10_30 Stem10_31 Stem10_32 Rank10Closed Front11 Split11 Stem11_00 Stem11_01 Stem11_02 Stem11_03 Stem11_04 Stem11_05 Stem11_06 Stem11_07 Stem11_08 Stem11_09 Stem11_10 Stem11_11 Stem11_12 Stem11_13 Stem11_14 Stem11_15 Stem11_16 Stem11_17 Stem11_18 Stem11_19 Stem11_20 Stem11_21 Stem11_22 Stem11_23 Stem11_24 Stem11_25 Stem11_26 Stem11_27 Stem11_28 Stem11_29 Stem11_30 Stem11_31 Stem11_32 Rank11Closed SharedLow LowImages LowDonor0 LowDonor1 LowDonor2 LowDonor3 LowDonor4 LowDonor5 LowDonor6 LowDonor7 LowDonor8 LowDonor9 LowDonor10 LowBank Reuse24 LowStem00 LowStem01 LowStem02 LowStem03 LowStem04 LowStem05 LowStem06 LowStem07 LowStem08 LowStem09 LowStem10 LowStem11 LowStem12 LowStem13 LowStem14 LowStem15 LowStem16 LowStem17 LowStem18 LowStem19 LowStem20 LowStem21 LowStem22 LowStem23 LowStem24 LowStem25 LowStem26 LowStem27 LowStem28 LowStem29 LowStem30 LowStem31 LowStem32 LowClosed Heavy25Closed; do
  lean -j1 -M 9000 -o "$w/$m.olean" "$m.lean"
done
lean Audit.lean
lean RowAudit.lean
lean PrintResidual.lean | diff -u ../residual.txt -
bash ../verify-affine.sh
lean Audit25.lean | grep -Fx "'SnakeQ7Assembly.crossing3_heavy25_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]"
cd ../total24
lean -j1 -o "$w/Total24.olean" Total24.lean
lean AuditFront24.lean | diff -u front.audit -
