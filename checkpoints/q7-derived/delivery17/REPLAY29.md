# Exact staged sources awaiting official results

The C5 square 21 subtree at 243 has 109 files in runs 51871918904 and 51875225056. Square243.json records the source paths, hashes and staged parents relative to checkpoints/q7-terminal. Every child extends the parent's input list by its reduction and has the matching numbered target. The sibling 244 is separate.

For C7, UOne29.lean is the local one-step resolution proof with ancestors inlined and two Mathlib imports. With the pinned project on LEAN_PATH run

    lean -j1 -M3600 -s65536 -o UOne29.olean UOne29.lean

UOne29.json records the measurement, axiom sets and standalone target. The replay store transition explicitly uses Replay.carry. The local file strips trailing spaces for Git. The standalone body after import Mathlib matches the locally checked body byte for byte before whitespace cleanup. Use run 51869792833 for official checks. The C4 even continuation for 001256 is in run 51871234894.

Only the official receipts for all children and their bridges can close a ledger entry. The staging manifests confer no credit.
