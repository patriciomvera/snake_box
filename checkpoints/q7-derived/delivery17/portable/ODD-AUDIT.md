# C4.H2.H2 · independent modular Lean audit

The original odd target was proved unconditionally with Lean 4.33.1 in a private cloud build. The unchanged statement guard checked the assembled theorem against the original H2 body, copied byte for byte after trimming surrounding whitespace from the pinned ancestor. Both commands exited 0. No premise remains on OMA.solution. The audit below records the full assembly and the nine geometry links.

This is **not an official OMA client verdict**. The build imports locally checked modules from private source conversion, outside the standard submission import policy. No modular exception has been assumed. The final theorem was compiled over Std with the exact H2 definition, without importing the Mathlib ancestor chain. The official client previously exited at the R1 ancestor build with 137 before evaluating corrected coverage. Do not count this result toward the official ledger without approval and official verification.

## Independent replay

Use a clean checkout of this checkpoint, Python 3.11 or newer, Lean 4.33.1 on Linux and the original private Q7-four-A.zip, Q7-four-B.zip and Q7-four-C.zip in BANK. Set OUT to a fresh private absolute directory outside the repository. Set OMA to the unmodified checker at 26b4f6bc54ca49aa93a9f51111849daac01d9519. Run from checksums' directory (portable). Use the ancestor input named by the registered case. The actual guard run used the identical file staged under FormalConjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

```bash
set -eu
umask 077
mkdir -p "$OUT"
python3 -B static4.py "$BANK" "$OUT" 4222 4221 4223 42241
python3 -B more4.py "$BANK" "$OUT" 1 2 3 41 421
python3 -B original4.py "$OUT"
pins="$PWD/odd4.sha256"
(cd "$OUT" && sha256sum -c "$pins")
for d in 4221 4222 4223 42241 1 2 3 41 421
do
  bash static4-replay.sh "$OUT/$d"
done
python3 -B finish4.py "$OUT"
ancestor=$(python3 -c 'import json; print("../../../q7-terminal/"+json.load(open("../../../q7-terminal/cases.json"))["odd4_delivery0"]["inputs"][-1])')
python3 -B guard4.py "$OUT" "$OUT" "$OMA/tools/oma_guard.lean" "$ancestor"
```

The nine directories can be compiled independently. Each donor uses only its own preceding modules. The measured largest generated source was 524,056 bytes. Fresh replay checks the source hashes and compiles all modules. Never accept prebuilt object files or resume markers from elsewhere. The verification run used separate private output directories for the first four and remaining five geometries, supported by the optional second path of finish4.py. Private proof data, binary caches and archives are excluded from this branch.

## Recorded output

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'bridge003456' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge003456' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge013446' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge013446' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge123444' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge123444' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge344456' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge344456' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge012456' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge012456' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge033455' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge033455' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge112446' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge112446' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge133445' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge133445' depends on axioms: [propext, Classical.choice, Quot.sound]
'bridge012447' depends on axioms: [propext, Classical.choice, Quot.sound]
'discharge012447' depends on axioms: [propext, Classical.choice, Quot.sound]
donor sources 713 bytes 361954170
'DonorProof.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'DonorProof.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 a88c99368890694b41b35e631ebb6a7d3ad22575dc51c47639ba90ef51002061
OMA guard: ok
02e4d986b1203fd45881c8e98bcfb9f1c32b682b0abcc9504c243498f7e9ff8d  proof4/SignedOdd.lean
89e2faef8f350eca8a54d4bcc3763fb875a0e495ea721df7be1ed5ac1e7ec89b  proof4/OriginalOdd.lean
83c4b0f9716d979adccda66606df0f8112d8c3a6ea1cf0421a6c526f43814661  proof4/GuardOdd.lean
66f90ca79829801e6ce729eb54fd3b76ae8747bcce90c0f5d2d1ea42a18a7916  proof4/GuardOdd.log
af941ee69dd7233461eab6de70b06fc5648471f014dc4ce4b1eb6f65ae9a5d5c  proof4/OriginalOdd.log
9dac12c562c79e5a784a81c184b6c0d64b9e2099bf9d42ac57d1d4514ad5bac9  stage/checkpoints/q7-derived/delivery17/portable/odd4.sha256
Sun Dec 27 04:49:47 UTC 2026
```
