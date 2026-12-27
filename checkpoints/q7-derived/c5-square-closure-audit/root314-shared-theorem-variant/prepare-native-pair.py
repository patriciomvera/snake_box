#!/usr/bin/env python3
"""Exact isolated native root314 shared-theorem and zero-replay leaf package. No checker changes."""
import pathlib,hashlib,json,sys,subprocess
here=pathlib.Path(__file__).resolve().parent
src=pathlib.Path(sys.argv[1]).resolve();dest=pathlib.Path(sys.argv[2]).resolve()
m=json.loads((here/'exact-native-pair-manifest.json').read_bytes());pin=m['v4Revision']
def H(b):return hashlib.sha256(b).hexdigest()
def original(p):
    if (src/'cases.json').is_file():return (src/p).read_bytes()
    return subprocess.check_output(['git','-C',str(src),'show',pin+':checkpoints/q7-sq3-direct/'+p])
raw=original('cases.json');assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()==m['caseBlob']
full=json.loads(raw);cases=m['cases']
assert all(full[k]==v for k,v in cases.items())
dest.mkdir(parents=True,exist_ok=False)
def write(p,b):
    f=dest/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
for p,h in m['files'].items():
    b=original(p);assert H(b)==h,p
    if p in m['overrides']:
        o=m['overrides'][p];b=(here/o['filename']).read_bytes();assert H(b)==o['sha']
    write(p,b)
for k,c in cases.items():
    c['sha256']=H((dest/c['file']).read_bytes())
    assert c['sha256']==m['overrides'][c['file']]['sha']
for z in m['orderedLeafActualInputs']:
    assert H((dest/z['path']).read_bytes())==z['actualSHA']
write('cases.json',(json.dumps(cases,indent=2)+'\n').encode())
write('candidates.sha256',''.join(c['sha256']+'  '+c['file']+'\n' for c in cases.values()).encode())
rows=[H(p.read_bytes())+'  '+p.relative_to(dest).as_posix() for p in sorted(dest.rglob('*')) if p.is_file()]
write('SHA256SUMS',(''.join(row+'\n' for row in rows)).encode())
print('Exact pair ready. Check GROUP=square5_delivery314 first; only after actual accepted check GROUP=square5_delivery3141112. Do not run all or mix old root314 lineage.')
