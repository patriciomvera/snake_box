import sys,pathlib,json,hashlib,base64,zipfile,io
p=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);m=json.loads((p/'PARTS-MANIFEST.json').read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
chunks=[]
for x in m['parts']:
 b=(p/x['file']).read_bytes();assert H(b)==x['textSHA256'];q=base64.b64decode(b,validate=True);assert len(q)==x['rawBytes'] and H(q)==x['rawSHA256'];chunks.append(q)
z=b''.join(chunks);assert len(z)==m['zipBytes'] and H(z)==m['zipSHA256']
with zipfile.ZipFile(io.BytesIO(z)) as q:
 assert q.testzip() is None and q.namelist()==[m['member']];b=q.read(m['member']);assert len(b)==m['sourceBytes'] and H(b)==m['sourceSHA256'];d=out/m['member'];d.parent.mkdir(parents=True,exist_ok=True);assert not d.exists();d.write_bytes(b)
print('EXACT_PUBLIC_SOURCE_MATERIALIZED',m['sourceSHA256'],len(b),m['member'])
