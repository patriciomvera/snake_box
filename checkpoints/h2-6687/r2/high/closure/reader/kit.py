#!/usr/bin/env python3
"""Create a private reader ZIP in one pass, then verify it. Usage: python3 -B kit.py NEW.zip"""
from hashlib import file_digest, sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import os, sys

HERE = Path(__file__).resolve().parent
TOP = HERE.parents[3]  # integration-4e7
PIN = HERE / 'deps'
READER = HERE.relative_to(TOP).as_posix()
BOARD = '645982c45fcaf661bd6d1c09786af621ffc3e8b37b14c4a91f94175bc0fe29c6'
LEANTAR = '06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3'
README = """# Q7 private producer replay

This package rebuilds proof interfaces from matching, previously checked Linux
objects. It includes CheckedJoins with its 11 adapter objects and corresponding
sources. It does not include the large private bank, BoardMath or Lean. The
downstream assembly and its verification are in the separate audit package.
This is not an official submission. Keep the private inputs and this kit private.

Use an empty, persistent directory without spaces on x86-64 Linux.
Install the pinned Lean
4.33.1 Linux distribution with leantar, Python 3.11+, GCC, GNU tar, zstd,
OpenSSL and zstd development headers. The reader uses Linux /proc/self/maps,
4 KiB pages and a cgroup v2 memory guard. Run one case at a time in its own
cgroup with at least 16 GiB RAM. The guard rejects or stops an over-budget job.
Use an absolute private input path containing BoardMath.tar.zst and higher/.
EXTERNAL.sha256 pins the full set. To verify it in advance, run
`(cd "$Q7_PRIVATE_ROOT" && sha256sum --quiet -c "$MANIFEST")` with MANIFEST
set to the absolute path to EXTERNAL.sha256. For a partial bank the reader
checks just the compressed archives and uncompressed objects it uses. See
private-inputs.sha256, higher.tsv and each .names file in the reader directory.

After extracting into a new directory, run there with the pinned tools on PATH.

    export Q7_PRIVATE_ROOT=/absolute/private
    sha256sum --quiet -c SHA256SUMS
    bash resume.sh prepare

Then select only the necessary commands.

    bash resume.sh six
    for g in Y1 Y2 Y3 Y4 YJoin; do bash resume.sh "$g"; done
    bash resume.sh A
    bash resume.sh B1
    bash resume.sh B2
    bash resume.sh C
    bash resume.sh D
    bash resume.sh E1
    bash resume.sh E2
    bash resume.sh F1
    bash resume.sh F2
    bash resume.sh G
    bash resume.sh Join

Check the consumer package with its original attestations first. Use the producer outputs separately in a new work directory to test a rebuilt private proof chain.

A through G are separate five-crossing producers. B, E, F each use two disjoint inputs. Y1 through Y4 are the four seven-crossing groups. The old aggregate seven importer is retained for provenance only. Only run missing units.
BatchBase.olean is built when the first unit needs it. For Join, have all
seven unit outputs in the reader directory. Join and YJoin each prove a conditional lemma. Use bash resume.sh assemble /absolute/path/to/audit-package to test freshly compiled private producers against its verified source in an isolated worktree. Keep accepted outputs and their
full private facets in the audit package. Use @READER@ as the reader directory.
Outputs go there. Logs are unique per run.
Six uses the interpreted ReadPublic frontend with storage.c and seven uses the
native build with storageNative.c. ReadPublic imports the legacy private modules
using Lean's library, elaborates the new source and writes ordinary module
facets. The storage backend checks each compression round trip and the hash
of each restored block. Success requires a clean guard exit, all statement
and axiom checks, then a stock Lean downstream audit. Neither a digest nor an
unfinished import counts as a proof. Keep all produced facets and both logs.
The upstream banks remain necessary to reproduce the producer from source.
Use a new extraction to repeat a case. No existing output is replaced.
"""

RESUME = r"""#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
export TOP="$PWD" L="$PWD/lts-counts" D="$PWD/lts-counts/units/highmod" B="$PWD/@READER@"
: "${Q7_PRIVATE_ROOT:?set to an absolute directory containing higher/ and BoardMath.tar.zst}"
test "${Q7_PRIVATE_ROOT:0:1}" = /
test "$(getconf PAGESIZE)" = 4096
test "$(uname -m)" = x86_64
test -f /sys/fs/cgroup/memory.stat
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT OTHER_JOB RESULT PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$TOP/scratch" W="$Q7_PRIVATE_ROOT"
[[ "$TMPDIR" != *[[:space:]]* ]]
sha256sum --quiet -c SHA256SUMS
ulimit -s 65536
sys="$(lean --print-prefix)"
(cd "$sys"; sha256sum --quiet -c "$TOP/TOOLS.sha256")
export Q7_LEANTAR="$sys/bin/leantar"
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
case "${1:?prepare, six, seven or a batch}" in
  prepare)
    mkdir "$TMPDIR" "$L/local-base"
    (cd "$Q7_PRIVATE_ROOT"; head -1 "$TOP/EXTERNAL.sha256" | sha256sum --quiet -c -)
    awk '$2 ~ /^lts-counts\/local-base\/bobjs\// {sub("^lts-counts/local-base/","",$2);print $2}' "$B/deps/extra.sha256" |
        tar -C "$L/local-base" --zstd -xf "$Q7_PRIVATE_ROOT/BoardMath.tar.zst" --files-from=-
    sha256sum --quiet -c "$B/deps/extra.sha256"
    cd "$B"
    python3 -B deps/deps.py --top "$TOP" --base "$Q7_PRIVATE_ROOT/higher/Higher-base.zip" --sysroot "$sys" --only-listed
    python3 -B closure.py --index higher.tsv --from-graph
    gcc -fPIC -shared -O3 -o storage3.so storage.c -I"$sys/include" -lzstd -lcrypto -pthread
    bash build-reader.sh
    exit 0;;
esac
cd "$B"
test -d "$TMPDIR" && test -s storage3.so && test -x read-public || exit 1
(cd "$TOP"; sha256sum --quiet -c "$B/deps/extra.sha256")
tag="replay-$1-$(date +%s)-$$"
case "$1" in
  assemble)
    pkg=$(realpath "${2:?audit package directory}")
    (cd "$pkg";sha256sum -c --quiet SHA256SUMS)
    w=$(mktemp -d)
    python3 -B "$pkg/makeAssembly.py" "$w" "$pkg/source"
    for m in BatchBase BatchA BatchB1 BatchB2 BatchC BatchD BatchE1 BatchE2 BatchF1 BatchF2 BatchG BatchJoin BatchY1 BatchY2 BatchY3 BatchY4 BatchYJoin ApiSix;do
       cp "$m".olean* "$m".ir* "$w/"
    done
    cp JoinedFiveSplit.lean "$w/ApiFive.lean"
    cp JoinedSeven.lean "$w/ApiSeven.lean"
    cd "$w"
    bash "$pkg/stock.sh" Spec Minimum Five Six Seven Repeated Distinct Residual ApiFive ApiSeven AuditFive AuditSix AuditSeven HighClosed AuditUpper
    grep -F "'upperMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]" AuditUpper.log
    echo "$w";;
  six)   test ! -e ApiSix.olean; bash attempt.sh six "$tag";;
  seven) test ! -e ApiSeven.olean; bash single.sh seven "$tag";;
  B[12]|E[12]|F[12]) export LEAN_PATH="$PWD"; bash slice.sh "$1" "$tag"; bash batch-check.sh "$1" "$tag";;
  A|C|D|G|Y[1-4]) export LEAN_PATH="$PWD"; bash batch.sh "$1" "$tag"; bash batch-check.sh "$1" "$tag";;
  Join|YJoin) export LEAN_PATH="$PWD"; bash batch.sh "$1" "$tag";;
  *) echo 'Unknown target' >&2; exit 2;;
esac
"""

def pairs(path):
    for line in path.read_text().splitlines():
        pin, name = line.split('  ', 1)
        yield name, pin

def entries():
    files = {}
    def take(path, pin=None):
        rel = path.relative_to(TOP).as_posix()
        if not path.is_file() or path.is_symlink() or '..' in path.relative_to(TOP).parts:
            raise ValueError(path)
        if pin and sha256(path.read_bytes()).hexdigest() != pin:
            raise ValueError(f'mismatch: {path}')
        files[rel] = (path, pin)
    for f in ('adapter.sha256', 'sources.sha256'):
        for name, pin in pairs(PIN / f):
            take(TOP / name, pin)
    for name, pin in pairs(PIN / 'SHA256SUMS'):
        take(PIN / name, pin)
    take(PIN / 'SHA256SUMS')
    take(TOP / 'lts-counts/UPSTREAM.lock', sha256((PIN/'UPSTREAM.lock').read_bytes()).hexdigest())
    take(TOP / 'shared-counts/guard.py')
    for name in """kit.py native.py drive.py attempt.sh single.sh build-reader.sh
        ReadPublic.lean storage.c storageNative.c filter.c ratios/hash.c streambank.py
        imports.tsv higher.tsv private-inputs.sha256 closure.py six.names seven.names
        five.names ApiSix.lean ApiSeven.lean""".split():
        take(HERE / name)
    for pat in ['slices.py','slice.sh','slicedrun.py','Joined*.lean','batch-check.sh','collect.py','*.names', 'Batch*.lean', 'ApiFive.lean', 'altSeven.py', 'pairs.txt', 'batches.py', 'batchrun.py', 'batch.sh']:
        for path in HERE.glob(pat):
            take(path)
    for name, (path, pin) in sorted(files.items()):
        data = path.read_bytes()
        if pin and sha256(data).hexdigest() != pin:
            raise ValueError(path)
        yield name, data
    lean = (PIN/'toolchain.txt').read_text().splitlines()[1]
    yield 'TOOLS.sha256', f'{lean}\n{LEANTAR}  bin/leantar\n'.encode()
    yield 'EXTERNAL.sha256', f'{BOARD}  BoardMath.tar.zst\n'.encode() + (HERE/'private-inputs.sha256').read_bytes()
    yield 'resume.sh', RESUME.replace('@READER@', READER).encode()
    yield 'README.md', README.replace('@READER@', READER).encode()

def build(dest):
    hashes = {}
    with ZipFile(dest, 'x') as z:
        for name, data in entries():
            if name in hashes:
                raise ValueError(name)
            hashes[name] = sha256(data).hexdigest()
            z.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED, compresslevel=6)
        sums = ''.join(f'{v}  {k}\n' for k,v in hashes.items()).encode()
        z.writestr(ZipInfo('SHA256SUMS'), sums, compress_type=ZIP_DEFLATED)
    with ZipFile(dest) as z:
        if z.read('SHA256SUMS') != sums or len(z.infolist()) != len(hashes) + 1:
            raise ValueError('bad manifest')
        for name, pin in hashes.items():
            with z.open(name) as f:
                if file_digest(f,'sha256').hexdigest() != pin:
                    raise ValueError(name)
    with dest.open('rb') as f:
        print(file_digest(f,'sha256').hexdigest(), dest, dest.stat().st_size, 'bytes', len(hashes), 'files verified')

if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    os.umask(0o077)
    build(Path(sys.argv[1]))
