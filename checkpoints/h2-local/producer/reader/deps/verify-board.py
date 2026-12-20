"""Read the board archive once for its hash and once for every required file.
No extraction or subprocess. Requires Python >=3.11 with zstandard.
"""
from pathlib import Path
from hashlib import file_digest
import sys,tarfile,zstandard
here=Path(__file__).resolve().parent
required={n.removeprefix('lts-counts/local-base/'):h
          for h,n in map(str.split,(here/'extra.sha256').read_text().splitlines())
          if n.startswith('lts-counts/local-base/bobjs/')}
if len(required)!=4865:raise ValueError('wrong manifest')
path=Path(sys.argv[1] if len(sys.argv)>1 else '/workspace/BoardMath.tar.zst')
with path.open('rb') as f:
    if file_digest(f,'sha256').hexdigest()!='645982c45fcaf661bd6d1c09786af621ffc3e8b37b14c4a91f94175bc0fe29c6':
        raise ValueError(f'{path} digest mismatch')
    f.seek(0)
    with zstandard.ZstdDecompressor().stream_reader(f) as stream,tarfile.open(mode='r|',fileobj=stream) as t:
        for m in t:
            if m.name not in required:continue
            if not m.isfile():raise ValueError(m.name)
            with t.extractfile(m) as src:
                if file_digest(src,'sha256').hexdigest()!=required.pop(m.name):raise ValueError(m.name)
if required:raise ValueError(list(required)[:3])
print('Verified BoardMath.tar.zst and all 4,865 required parts')
