import pathlib,sys,io,tarfile,gzip,base64,hashlib,json
p=pathlib.Path(sys.argv[1]);want={'verdict.json','check.log','lint.log','checked.sha256','identifier','ancestors.json','lint.json','lineage.json','metrics.txt','candidate'}
files=sorted(f for f in p.rglob('*') if f.is_file() and f.name in want)
b=io.BytesIO()
with tarfile.open(fileobj=b,mode='w') as t:
 for f in files:
  z=f.read_bytes();info=tarfile.TarInfo(str(f.relative_to(p)));info.size=len(z);info.mtime=0;t.addfile(info,io.BytesIO(z))
z=gzip.compress(b.getvalue(),mtime=0);s=base64.b64encode(z).decode();chunks=[s[i:i+1600]for i in range(0,len(s),1600)]
print("Q7_C6_HF_BUNDLE",len(files),len(z),hashlib.sha256(z).hexdigest(),len(chunks),sys.argv[2],flush=True)
assert len(s)<65000, "receipt bundle exceeds retention safe size; preserve prior stages rather than infer"
for i,c in enumerate(chunks,1):print("Q7_C6_HF_CHUNK",i,len(chunks),c,flush=True)
