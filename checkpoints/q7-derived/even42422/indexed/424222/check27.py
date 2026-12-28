"""Static preflight only. Requires a dedicated pinned OMA checkout with the plan's ancestors already staged."""
import json,re,hashlib,subprocess,sys,os
from pathlib import Path
from splice import toks
here=Path(__file__).resolve().parent
d,oma,pkg=map(Path,sys.argv[1:])
sha=lambda b:hashlib.sha256(b).hexdigest()
plan=json.loads((here/'plan.json').read_bytes());pin=plan['checker']
assert subprocess.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
for line in (pkg/'oma-objects.txt').read_text().splitlines():
 blob,h,f=line.split();assert sha((oma/f).read_bytes())==h
cases=json.loads((pkg/'cases.json').read_bytes())
original=json.loads((here/'lint.json').read_bytes())
rows={}
for k,v in json.loads((d/'bounded.json').read_bytes()).items():
 b=(d/(k+'.lean')).read_bytes();assert sha(b)==v['source'] and len(b)==v['bytes']<=524288
 s=b.decode()
 assert v['ancestors']==plan['nodes'][k]['ancestors']==[sha((oma/'reductions'/Path(q).name).read_bytes()) for q in cases['even4_delivery'+k]['inputs']]
 seq=[]
 for i,(n,res,live) in enumerate(v['blocks']):
  line=s.split(f'private def part{i} : Prog := ')[1].splitlines()[0]
  ts=[]
  for depth,h in re.findall(r'packedGroup (\d) (0x[0-9a-f]+)',line):
   x=int(h,16)
   for j in range(16<<int(depth)):
    ts.append(x%16384);x//=16384
   assert x==0
  assert n<=len(ts)<n+16 and not any(ts[n:]) and sum(x%4==2 for x in ts)==res
  if i:assert ts[0]%4==1
  seq.extend(ts[:n])
 assert sha(b''.join(x.to_bytes(2,'little') for x in seq))==v['tokens_sha256']
 parts=len(v['blocks'])
 assert 2<=parts<=5 and s.count('(splice4 (n:=217)')==parts-1 and s.count('private theorem check')==parts
 path=oma/v['file']
 with path.open('xb') as f:f.write(b)
 try:
  q=subprocess.run(['python3','-I','tools/lint.py',v['file'],'data/catalog.json'],cwd=oma,capture_output=True,env=dict(os.environ,OMA_LINT_BASE=pin))
  a=json.loads(q.stdout)
  assert a['ok'] and q.returncode==0 and a==original[k],(k,a.get('errors'))
  rows[k]=a
 finally:path.unlink()
(d/'bounded-lint.json').write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
print('Static checks passed',len(rows))
