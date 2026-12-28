from pathlib import Path
import sys,json,hashlib,subprocess,collections
d,oma,pkg=map(Path,sys.argv[1:])
a=json.load(open(d/'static.json'));cases=json.load(open(pkg/'cases.json'));pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
sha=lambda b:hashlib.sha256(b).hexdigest()
out=d/'kit';out.mkdir()
def add(f,b):
 p=out/f;p.parent.mkdir(exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
def dump(f,x):add(f,(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode())
rows={};cs={};levels=collections.defaultdict(list)
for k,v in sorted(a.items(),reverse=True):
 g='even4_delivery'+k;c=cases[g];f=c['file'];b=(oma/f).read_bytes()
 assert sha(b)==v['source'] and len(b)<=524288 and f==v['file']
 add(f,b);c['sha256']=v['source'];cs[g]=c
 for p,h in zip(c['inputs'],v['ancestors'],strict=True):
  b=(oma/'reductions'/Path(p).name).read_bytes();assert sha(b)==h;add(p,b)
 kids=[k+str(i+1) for i in range(c['subgoals'])]
 level=1+max([rows[x]['level'] for x in kids],default=-1)
 rows[k]=dict(v,target=c['target'],level=level,children=kids,bytes=(out/f).stat().st_size)
 levels[level].append(k)
shards={}
for i,keys in levels.items():
 keys.sort(key=lambda x:-rows[x]['bytes'])
 for j in range(0,len(keys),4):shards['l%02ds%02d'%(i,j//4+1)]=keys[j:j+4]
assert len(set(sum(shards.values(),[])))==len(a)==70
dump('scope.json',dict(shards=shards,rows=rows,checker=pin));dump('cases.json',cs)
for f in ['check-leaves.sh','fetch-inputs.py','oma-main.txt','oma-objects.txt','pins.py','validate.py']:add(f,(pkg/f).read_bytes())
add('SHA256SUMS',''.join(sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n' for p in sorted(out.rglob('*'))if p.is_file()).encode())
print(len(shards),sha((out/'SHA256SUMS').read_bytes()),max(x['bytes'] for x in rows.values()))
