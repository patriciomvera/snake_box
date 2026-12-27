# Total 24, three-crossing reconstruction

Roll318 checks 318 of the 348 indexed packet exclusions. The 30 remaining
indices are in `pending.txt`. At the seal, 21 had all listed donors and
9 needed additional donor proofs. These scheduling categories in `ready.txt`
and `awaiting-donors.tsv` do not imply exclusion. The separate donor ledger
had 29 pending indices among 1,291 masks.

`C24Bank.covered318` proves each listed exclusion. `C24Bank.lengths318`
checks both list lengths. `C24Bank.of_pending30` still needs the 30 proofs
to derive `SnakeCross3Completion.LowerTotalBlocked 24`. This is a partial
result. No conclusion about the exact upstream H₂ follows from it alone.

## Verification

Use Linux x86-64 with the repository Lean toolchain, Python 3, Bash,
GNU coreutils, tar, xz, unzip, diff and cmp. Run from the repository root.

```bash
bash src/three/frontier/verify.sh /path/to/private-bank
```

The nine required external archives and their digests are listed in
[dependencies.sha256](dependencies.sha256). This snapshot shares Lean
source files with [Roll281](../roll281/), but its object restore does not
require the Roll281 archive. It uses the first eight inputs from the same
chain and the current roll. If the handoff is stored separately, add
`import /path/to/handoff.zip` to the command.

The default test checks hashes, compares the 1,613 module sources with
their sealed versions, imports the compiled dependencies in a fresh
directory and checks the output against `expected.txt`. It trusts those
compiled inputs. To recompile these modules in order, use
`bash src/three/frontier/verify.sh /path/to/private-bank source`.
This longer mode still requires the first eight archives. To reproduce
the public checksum list, run `python3 src/three/frontier/manifest.py`.
