from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent
sums={f:h for h,f in (l.split(None,1) for l in (p/'SHA256SUMS').read_text().splitlines())}
for name,chunks in {'cases.json': ['cases.json.part000', 'cases.json.part001', 'cases.json.part002', 'cases.json.part003', 'cases.json.part004', 'cases.json.part005', 'cases.json.part006', 'cases.json.part007', 'cases.json.part008', 'cases.json.part009', 'cases.json.part010'], 'manifest.json': ['manifest.json.part000', 'manifest.json.part001', 'manifest.json.part002', 'manifest.json.part003', 'manifest.json.part004']}.items():
    data=b''.join((p/f).read_bytes() for f in chunks)
    if hashlib.sha256(data).hexdigest()!=sums[name]:raise ValueError(name)
    if (p/name).exists():
        if (p/name).read_bytes()!=data:raise ValueError('unexpected existing '+name)
    else:
        with (p/name).open('xb') as stream:stream.write(data)
    print(name,sums[name])
