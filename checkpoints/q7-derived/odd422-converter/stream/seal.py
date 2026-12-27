"""Seal one complete, lint-checked candidate tree from the dedicated bare store."""
from pathlib import Path
import sys,json,hashlib,subprocess
def require(condition,msg):
 if not condition:raise ValueError(msg)
g=sys.argv[1];p=Path(g)
parents={"4221":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.lean","sha256":"138e7d65c3471ae4a1eab1e96e2820ada55e002db0cf39d3d6604cc29777b292","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":3},"4222":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"7611fc7af036d51a7d8a83689697960100355f9330404bdf3deecfbb62375f7c","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":4},"4223":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.lean","sha256":"aecc3dacb8255d05a9643c4140e0ac307cd417681fb8fca2d29536fe4b5d814f","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":4},"42241":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.lean","sha256":"e3e1b1546c273349463f0bf17c40d9529643cbf2f71c3bbb7d41e1d11e931e1b","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean"],"subgoals":4}}
spec=parents[g[:-1]]
anc=spec['inputs']+[spec['file']]
baseline=Path('../segmented')
oma=Path('../lintbase')
def git(*a,stdin=None):
 return subprocess.check_output(['git','-C','candidates.git',*a],input=stdin)
def sha(b):return hashlib.sha256(b).hexdigest()
raw=json.loads((p/'out/manifest.json').read_text())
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
for a in anc:
 f=baseline/a
 if not f.exists():f=Path('../inputs/checkpoints/q7-terminal')/a
 b=f.read_bytes()
 require(b==(oma/'reductions'/f.name).read_bytes(),a)
 put(a,b)
require(sums[anc[-1]]==spec['sha256'],'parent checksum')
for a in ['check-leaves.sh','oma-main.txt','oma-objects.txt','fetch-inputs.py','pins.py','validate.py']:
 put(a,(baseline/a).read_bytes())
seen=set()
def visit(k,target,inputs):
 require(k not in seen,'duplicate');seen.add(k)
 r=m[k]
 require(r['raw']==raw[k][2] and r['lint']=='pass' and r['target']==target,k)
 require(r['ancestors']==[sums[a] for a in inputs[len(anc):]],k)
 name=r['file'];b=git('cat-file','blob',r['blob'])
 require(sha(b)==r['sha256'] and len(b)==r['bytes']<=524288,k)
 require(b.splitlines()[0]==('import OMAReductions.R_'+Path(inputs[-1]).stem.replace('.','_')).encode(),name)
 put(name,b,r['blob'])
 n=r['subgoals']
 require(n in (0,2,3,4) and (r['resolutions'] is None)==bool(n),k)
 cases['odd4_delivery'+k]=dict(target=target,file=name,sha256=sha(b),inputs=inputs,subgoals=n)
 for i in range(1,n+1):visit(k+str(i),target+'.R1.H'+str(i),inputs+[name])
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
result={'group':g,'nodes':len(m),'tree':tree(files),'proofs':sum(v['resolutions'] is not None for v in rows),'size':sum(v['bytes'] for v in rows),'manifest':sums['manifest.json'],'cases':sums['cases.json'],'SHA256SUMS':sums['SHA256SUMS']}
print(json.dumps(result),flush=True)
(p/'seal.json').write_text(json.dumps(result,indent=2)+'\n')
