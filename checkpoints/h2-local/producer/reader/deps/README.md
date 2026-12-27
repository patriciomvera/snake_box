# CheckedJoins private adapter dependencies

The private adapter imports 988 nonstandard modules including itself. This inventory follows the compiled Lean 4.33.1 ModuleData.imports fields in private mode. It excludes the Linux toolchain's own library and all case banks. It does not launch Lean or verify any theorem.

* `extra.sha256` lists every input beyond Higher-base and the pinned toolchain. Paths are relative to the integration root. It contains the following two groups.
  * `adapter.sha256` contains 11 compiled objects totaling 13,751,344 bytes. The optional corresponding sources are in `sources.sha256`.
  * `BoardMath.tar.zst` supplies 973 modules in 4,865 parts totaling 741,239,696 bytes. The compressed archive is 185,230,413 bytes. All required members were streamed and checked individually.
* `provided.sha256` lists the four matching objects in Higher-base.zip. AllCrossings, CrossingCaps, Glue and OneCrossing match the local copies byte for byte. The file named Bridge.olean in lts-counts/verified differs from the Higher-base member. It is outside the CheckedJoins closure and should be omitted. The pair-restore bank and NativeLeaves are outside this closure too.
* `closure.tsv` gives direct imports from the binaries, including direct Lean standard library references. `roots.txt` gives the relative search roots in order after the bank directory. See `UPSTREAM.lock` and `toolchain.txt` for pins.

## Package the adapter separately

Run from this directory, writing the archive to a new destination with room. Keep the two preexisting input archives separately.

```bash
set -euo pipefail
top=/workspace/integration-4e7
d=$PWD
(cd "$top"; sha256sum --quiet -c "$d/adapter.sha256"; sha256sum --quiet -c "$d/sources.sha256")
cut -c67- adapter.sha256 sources.sha256 | tar -C "$top" --zstd -cf "$DEST/adapter.tar.zst" -T -
```

## Check and restore to a fresh integration root

Run in this directory with Python 3.11+ and the Python zstandard package. Supply the absolute input directory, Lean toolchain root and a new restore path. The helper scripts do not invoke Lean. The base ZIP must have SHA-256 5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1.

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
python3 -B verify-board.py "$IN/BoardMath.tar.zst"
mkdir "$RESTORE"
mkdir -p "$RESTORE/lts-counts/local-base"
cp UPSTREAM.lock "$RESTORE/lts-counts/"
tar --zstd -xf "$IN/BoardMath.tar.zst" -C "$RESTORE/lts-counts/local-base"
tar --zstd -xf "$IN/adapter.tar.zst" -C "$RESTORE"
python3 -B deps.py --top "$RESTORE" --sysroot "$LEAN_ROOT" --base "$IN/Higher-base.zip" --only-listed
```

The original-machine validation checked hashes, import metadata and each required archive member. A clean Lean import from a restored copy remains a separate step. The adapter by itself supplies no proof of any crossing exclusion.
