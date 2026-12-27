"""Run after convert.py to apply checked Store4 cuts and verify every source digest."""
from pathlib import Path
import hashlib,json
from split import split
initial=Path("stage")
m=json.loads((initial/"manifest.json").read_text())
root=min(m,key=len)
dst=Path("segmented")
dst.mkdir(exist_ok=False)
for k,v in m.items():
    f=initial/v['file']
    raw=f.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==v['sha256']
    if (v['resolutions'] or 0)>5100:
        raw=split(raw.decode(),5100).encode()
        v.update(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
                 blob=hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest())
    assert len(raw)<=524288
    p=dst/v['file']
    p.parent.mkdir(exist_ok=True)
    p.write_bytes(raw)
b=(json.dumps(m,sort_keys=True,indent=1)+'\n').encode()
(dst/'manifest.json').write_bytes(b)
digest=hashlib.sha256(b).hexdigest()
print(root,digest)
expected={'42221':'a64846c887def56f390aa769f7bbfd1efd8c4c17615073722e78cf31cfe66d7b',
          '422124':'68c7e81da0a6be30c2c842ed9b6e495d566f12aa8c5ba5c8d59116f4689bacb0'}
if root in expected:assert digest==expected[root]
