"""Seal one complete, lint-checked candidate tree from the dedicated bare store."""
from pathlib import Path
import sys,json,hashlib,subprocess
def require(condition,msg):
 if not condition:raise ValueError(msg)
from convert import cases as known,holes
groups=holes("424222")+holes("424223")
g="membership";p=Path('build')/g;p.mkdir(exist_ok=True)
baseline=Path('em')
oma=Path('oma')
raw={}
with (p/'verified.jsonl').open('wb') as o:
 for k in groups:
  q=Path('build')/k
  assert (q/'checked').exists()
  meta={a:[b,int(c),d,None if e=='None' else int(e),int(f)] for a,b,c,d,e,f in (l.split() for l in (q/'done.log').read_text().splitlines())}
  (q/'out/manifest.json').write_text(json.dumps(meta,sort_keys=True))
  raw.update(meta)
  o.write((q/'verified.jsonl').read_bytes())
def git(*a,stdin=None):
 return subprocess.check_output(['git','-C','public.git',*a],input=stdin)
def sha(b):return hashlib.sha256(b).hexdigest()

rows=[json.loads(line) for line in (p/'verified.jsonl').read_text().splitlines()]
m={v['key']:v for v in rows}
require(len(m)==len(rows) and m.keys()==raw.keys(),'pending lint')
package=p/'package';package.mkdir(exist_ok=True)
files={};sums={};cases={}
def put(name,b,source=None):
 require(name not in files,name)
 if source is None:
    (package/name).parent.mkdir(exist_ok=True,parents=True)
    (package/name).write_bytes(b)
    source=git('hash-object','-w','--stdin',stdin=b).decode().strip()
 require(hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==source,name)
 files[name]=source
 sums[name]=sha(b)
for a in sorted({a for k in groups for a in known[k[:-1]]['inputs']+[known[k[:-1]]['file']]}):
 f=baseline/a
 if not f.exists():f=Path('../inputs/checkpoints/q7-terminal')/a
 b=f.read_bytes()
 require(b==(oma/'reductions'/f.name).read_bytes(),a)
 put(a,b)

for a in ['check-leaves.sh','oma-main.txt','oma-objects.txt','fetch-inputs.py','pins.py','validate.py']:
 put(a,(baseline/a).read_bytes())
seen=set()
def visit(k,target,inputs):
 require(k not in seen,'duplicate');seen.add(k)
 r=m[k]
 require(r['sha256']==raw[k][2] and r['lint']=='pass' and r['target']==target,k)
 require(r['ancestors']==[sums[a] for a in inputs[len(anc):]],k)
 name=r['file'];b=git('cat-file','blob',r['blob'])
 require(sha(b)==r['sha256'] and len(b)==r['bytes']<=524288,k)
 require(b.splitlines()[0]==('import OMAReductions.R_'+Path(inputs[-1]).stem.replace('.','_')).encode(),name)
 put(name,b,r['blob'])
 n=r['subgoals']
 require(n in (0,2,3,4) and (r['resolutions'] is None)==bool(n),k)
 cases['even4_delivery'+k]=dict(target=target,file=name,sha256=sha(b),inputs=inputs,subgoals=n)
 for i in range(1,n+1):visit(k+str(i),target+'.R1.H'+str(i),inputs+[name])
for g in groups:
 spec=known[g[:-1]]
 anc=spec['inputs']+[spec['file']]
 require(sums[anc[-1]]==spec['sha256'],'parent checksum')
 visit(g,spec['target']+'.R1.H'+g[-1],anc)
require(seen==m.keys(),'orphan')
for f,obj in [('cases.json',cases),('manifest.json',m)]:
 put(f,(json.dumps(obj,separators=(',',':'),sort_keys=True)+'\n').encode())
put('SHA256SUMS',''.join(h+'  '+s+'\n' for s,h in sorted(sums.items())).encode())
def tree(mapping):
 children={};records={}
 for name,oid in mapping.items():
    if '/' not in name:records[name]='100644 blob '+oid
    else:
        part,rest=name.split('/',1);children.setdefault(part,{})[rest]=oid
 for d,items in children.items():records[d]='040000 tree '+tree(items)
 return git('mktree',stdin=''.join(v+'\t'+name+'\n' for name,v in records.items()).encode()).decode().strip()
result={'group':'membership','roots':groups,'nodes':len(m),'tree':tree(files),'proofs':sum(v['resolutions'] is not None for v in rows),'size':sum(v['bytes'] for v in rows),'manifest':sums['manifest.json'],'cases':sums['cases.json'],'SHA256SUMS':sums['SHA256SUMS']}
print(json.dumps(result),flush=True)
(p/'seal.json').write_text(json.dumps(result,indent=2)+'\n')

