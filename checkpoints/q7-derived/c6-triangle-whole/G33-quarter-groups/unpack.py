import hashlib,pathlib,json,zipfile,sys,io
p=pathlib.Path(__file__).resolve().parent
o=pathlib.Path(sys.argv[1]).resolve()
assert not o.exists()
m=json.loads((p/'ARCHIVE.json').read_text())
assert len(m['parts'])==51 and m['archive_sha256']=='60bf300ca8cdb852bc368474d9667345081a5e37b4a02c23ab9ce232348a2706' and m['archive_bytes']==4835488
sha=lambda b:hashlib.sha256(b).hexdigest()
data=[]
for i,r in enumerate(m['parts']):
 assert r['name']==f'parts/part-{i:03}.bin'
 b=(p/r['name']).read_bytes();assert sha(b)==r['sha256']
 data.append(b)
b=b''.join(data);assert len(b)==m['archive_bytes'] and sha(b)==m['archive_sha256']
with zipfile.ZipFile(io.BytesIO(b)) as z:
 assert z.testzip() is None and len(z.namelist())==148
 for n in z.namelist():
  assert not pathlib.Path(n).is_absolute() and '..' not in pathlib.Path(n).parts
 z.extractall(o)
 for line in (o/'SHA256SUMS').read_text().splitlines():
  h,n=line.split('  ',1);assert sha((o/n).read_bytes())==h
 print('Q7 G33 exact source archive verified',sha(b),len(z.namelist()),flush=True)
