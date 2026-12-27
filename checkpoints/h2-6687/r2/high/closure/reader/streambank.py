"""Stream pinned Lean 4.33.1 proof objects, without invoking Lean.

Set Q7_PRIVATE_ROOT to the directory containing higher/ (default /workspace).
Set Q7_LEANTAR to the pinned Linux binary if it is not under that root or on PATH.
Use base() once for the shared bank, then objects(work, names) for a .names file.
Both iterators yield (module stem, verified .olean bytes); callers should consume
each value before requesting another. Hash checks are not Lean import checks.
"""
from contextlib import ExitStack
from hashlib import file_digest, sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Iterator
from zipfile import ZipFile
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
INDEX_SHA = '635b946751535aa53c17db70189ea4a03201b293088bead764b359cb21551c6b'
PINS_SHA = '023b9b17ab450c9bcb65ff8b8ff7a1864ee2638dc9ddb0dcdff21825135c8950'
LEANTAR_SHA = '06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3'
BASE = 'higher/Higher-base.zip'


def _root() -> Path:
    return Path(os.getenv('Q7_PRIVATE_ROOT', '/workspace')).resolve()


def _check(raw: bytes, digest: str, label: str, size: int | None = None) -> bytes:
    if size is not None and len(raw) != size:
        raise ValueError(f'{label}: expected {size} bytes, got {len(raw)}')
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f'{label}: SHA-256 mismatch')
    return raw


def _pins():
    data = _check((HERE/'private-inputs.sha256').read_bytes(), PINS_SHA, 'input manifest')
    return {name:h for h,name in map(str.split, data.decode().splitlines())}


def _leantar(root: Path) -> Path:
    default = root/'lean-4.33.1-linux/bin/leantar'
    exe = Path(os.getenv('Q7_LEANTAR') or (default if default.is_file() else
               shutil.which('leantar') or default)).resolve(strict=True)
    with exe.open('rb') as f:
        if file_digest(f, 'sha256').hexdigest() != LEANTAR_SHA:
            raise ValueError(f'{exe}: expected the pinned Linux leantar 0.1.20')
    return exe


def _zip(stack, path, digest):
    # Hash and read from the same descriptor. No member is extracted by ZipFile.
    fp = stack.enter_context(path.open('rb'))
    if file_digest(fp, 'sha256').hexdigest() != digest:
        raise ValueError(f'{path}: ZIP SHA-256 mismatch')
    fp.seek(0)
    return stack.enter_context(ZipFile(fp))


def base() -> Iterator[tuple[str, bytes]]:
    """Yield the 1948 objects listed by Higher-base.zip in manifest order."""
    with ExitStack() as stack:
        z = _zip(stack, _root()/BASE, _pins()[BASE])
        entries = [(Path(p).stem,h,p) for h,p in map(str.split, z.read('BASE.sha256').decode().splitlines())
                   if p.startswith('objects/') and p.endswith('.olean')]
        if len(entries) != 1948 or len({m for m,h,p in entries}) != 1948:
            raise ValueError('unexpected Higher-base inventory')
        for name, digest, member in entries:
            yield name, _check(z.read(member), digest, member)


def _unpack(exe: Path, work: Path, name: str, packed: bytes) -> bytes:
    # Only the new per-object temp tree is cleaned; the archive path is never
    # passed to leantar. All scratch is gone before the caller receives bytes.
    with TemporaryDirectory(dir=work, prefix='q7-one-') as tmp:
        d = Path(tmp)
        src = d/(name+'.ltar')
        src.write_bytes(packed)
        subprocess.run([str(exe), '--jobs', '1', '-x', src.name], cwd=d,
                       check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = d/(name+'.olean')
        if out.is_symlink() or not out.is_file():
            raise ValueError(f'{name}: missing regular .olean')
        return out.read_bytes()


def objects(work: Path, names: list[str]) -> Iterator[tuple[str, bytes]]:
    """Yield higher.tsv objects exactly in the requested order, including repeats."""
    data = _check((HERE/'higher.tsv').read_bytes(), INDEX_SHA, 'higher.tsv')
    index = {m:(int(n),h,p,member) for m,n,h,p,member in map(str.split,data.decode().splitlines())}
    pins = _pins()
    if len(index) != 4371 or {row[2] for row in index.values()} | {BASE} != pins.keys():
        raise ValueError('higher index and archive pins disagree')
    for m in names:
        if m not in index or not m.isidentifier():
            raise ValueError(f'unknown higher.tsv entry: {m!r}')
    root = _root()
    work = Path(work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    exe = None
    with ExitStack() as stack:
        archives = {}
        for name in names:
            n, expected, source, member = index[name]
            if member == '-':
                data = _check((root/source).read_bytes(), pins[source], source)
                kind = Path(source).suffix
            else:
                if source not in archives:
                    archives[source] = _zip(stack, root/source, pins[source])
                data = archives[source].read(member)
                kind = Path(member).suffix
            if kind == '.ltar':
                if exe is None:
                    exe = _leantar(root)
                data = _unpack(exe, work, name, data)
            elif kind != '.olean':
                raise ValueError(f'unsupported input: {source}, {member}')
            yield name, _check(data, expected, name, n)
            del data
