"""Split only oversized public JSON metadata. Original checker bytes remain pinned."""
from pathlib import Path
import subprocess,sys,json,hashlib
def git(*a,b=None):return subprocess.check_output(['git','-C','candidates.git',*a],input=b)
p=Path(sys.argv[1]);s=json.loads((p/'seal.json').read_text());out=p/'package'
records=git('ls-tree',s['tree']).decode().splitlines()
parts={}
for n in ['cases.json','manifest.json']:
 data=(out/n).read_bytes()
 if len(data)<=9300000:continue
 assert data.isascii()
 assert hashlib.sha256(data).hexdigest()==s[n[:-5]]
 records=[r for r in records if not r.endswith('\t'+n)]
 parts[n]=[]
 for i in range(0,len(data),4900000):
    f=n+'.part%03d'%(i//4900000);b=data[i:i+4900000];parts[n].append(f)
    (out/f).write_bytes(b)
    records.append('100644 blob '+git('hash-object','-w','--stdin',b=b).decode().strip()+'\t'+f)
assert parts
body="""from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent
sums={f:h for h,f in (l.split(None,1) for l in (p/'SHA256SUMS').read_text().splitlines())}
for name,chunks in %r.items():
    data=b''.join((p/f).read_bytes() for f in chunks)
    if hashlib.sha256(data).hexdigest()!=sums[name]:raise ValueError(name)
    if (p/name).exists():
        if (p/name).read_bytes()!=data:raise ValueError('unexpected existing '+name)
    else:
        with (p/name).open('xb') as stream:stream.write(data)
    print(name,sums[name])
"""%parts
(out/'restore-index.py').write_text(body)
records.append('100644 blob '+git('hash-object','-w','--stdin',b=body.encode()).decode().strip()+'\trestore-index.py')
s['unpackedTree']=s['tree'];s['parts']=parts
s['tree']=git('mktree',b=('\n'.join(records)+'\n').encode()).decode().strip()
(p/'transport.json').write_text(json.dumps(s,indent=2)+'\n')
print(s['tree'])

