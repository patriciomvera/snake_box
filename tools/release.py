"""Split checked inputs for flat release storage, verify chunks or restore to new directories."""
import argparse, hashlib
from pathlib import Path
m = Path(__file__).resolve().parents[1] / 'manifests'
size = 18 * 1024**2

def verify(path, expected):
    with path.open('rb') as stream:
        if hashlib.file_digest(stream, 'sha256').hexdigest() != expected:
            raise ValueError(str(path))

def run(mode, source, dest):
    if dest:
        dest.mkdir(exist_ok=False)
    chunks = []
    files = (m/'available.sha256').read_text().splitlines()
    if mode == 'restore':
        for row in (m/'chunks.sha256').read_text().splitlines():
            h, n = row.split(maxsplit=1)
            verify(source/n, h)
    for row in files:
        digest, name = row.split(maxsplit=1)
        flat = name.replace('/', '--')
        if mode == 'restore':
            out = dest/name
            out.parent.mkdir(exist_ok=True)
            with out.open('xb') as g:
                for part in sorted(source.glob(flat + '.part????')):
                    g.write(part.read_bytes())
            verify(out, digest)
            continue
        verify(source/name, digest)
        with (source/name).open('rb') as stream:
            for i, data in enumerate(iter(lambda: stream.read(size), b''), 1):
                n = f'{flat}.part{i:04d}'
                h = hashlib.sha256(data).hexdigest()
                chunks.append(f'{h}  {n}\n')
                if dest:
                    (dest/n).write_bytes(data)
                    verify(dest/n, h)
    if mode != 'restore':
        plan = ''.join(chunks)
        if mode == 'plan':
            (m/'chunks.sha256').write_text(plan)
        elif plan != (m/'chunks.sha256').read_text():
            raise ValueError('chunk inventory mismatch')
    print(f'{len(files)} original files verified')

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode', choices=['plan','pack','restore','check'])
    ap.add_argument('source', type=Path)
    ap.add_argument('dest', type=Path, nargs='?')
    opts = ap.parse_args()
    if (opts.mode in ['pack','restore']) != bool(opts.dest):
        ap.error('only pack and restore require a new destination')
    run(opts.mode, opts.source, opts.dest)
