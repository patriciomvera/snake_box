"""Select and reproduce public C4 even candidates from pinned package directories."""
import sys,json,hashlib,subprocess,tempfile,os
from pathlib import Path
from splice import cut
home=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def chain(hashes):
 a,*rest=hashes
 for h in rest:a=sha(bytes.fromhex(a+h))
 return a
def dump(f,x):f.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
def run(pkg,em,keys,out,expected=None):
 cases={};meta={};files={};nodes={};roots={}
 for d,h in [(pkg,'c36ecc81e4a78f6ced33d29c7d41b4d6919f201e6e26797693d259f336a8e34a'),(em,'a2ce946db20c6e47ac38bb87350dfe371afe895fb965d0e27d609c758994818d')]:
  if d==em and not any(k.startswith('4242221111') for k in keys):continue
  assert sha((d/'SHA256SUMS').read_bytes())==h
  pins={p:a for a,p in (l.split() for l in (d/'SHA256SUMS').read_text().splitlines())}
  assert sha((d/'cases.json').read_bytes())==pins['cases.json']
  for g,c in json.loads((d/'cases.json').read_bytes()).items():
   if g.startswith('even4_delivery424222'):meta[g[14:]]=d,c,pins
 m=json.loads((pkg/'manifest.json').read_bytes())
 for k in keys:
  r=k
  while r[:-1] in m:r=r[:-1]
  if r in m and m[r]['subgoals']:roots[r]=out/r
 for r,tmp in roots.items():
  subprocess.run([sys.executable,'-I',home/'emit.py',pkg,tmp,r],check=True)
 for k in sorted(keys):
  d,c,pins=meta[k];p=c['file'];a=c['inputs']
  def data(q):
   b=(d/q).read_bytes();assert sha(b)==pins[q],q
   for r,tmp in roots.items():
    if q.startswith('reductions/') and q==m[r]['file'] or q==p and k.startswith(r):
     f=tmp/((r if q==m[r]['file'] else k)+'.lean')
     if f.exists():return f.read_bytes()
   return b
  assert c['sha256']==pins[p]
  target=c['target']
  assert Path(a[-1]).stem==target[:-3] and p==('reductions/'+target+'.R1.lean' if c['subgoals'] else 'proofs/'+target+'.lean'),p
  anc=[]
  for q in a:
   b=data(q);h=sha(b);anc.append(h);assert files.setdefault(q,h)==h
   f=out/q;f.parent.mkdir(exist_ok=True)
   if not f.exists():f.write_bytes(b)
  b=data(p);ops=m.get(k,{}).get('resolutions') or 0
  if ops>=30000:
   new=cut(b.decode()).encode()
   assert not c['subgoals'] and new.split(b'theorem OMA.solution :')[1].split(b' := by')[0]==b.split(b'theorem OMA.solution :')[1].split(b' := by')[0]
   if len(new)<=524288:b=new
  assert len(b)<=524288,(k,len(b))
  h=sha(b);assert files.setdefault(p,h)==h
  (out/p).parent.mkdir(exist_ok=True);(out/p).write_bytes(b)
  v=dict(original=c['sha256'],original_chain=chain([pins[q] for q in a+[p]]),source=h,ordered_chain=chain(anc+[h]),ancestors=anc,bytes=len(b),file=p,target=target,subgoals=c['subgoals'],resolutions=ops)
  if expected:assert expected[k]==v,k
  nodes[k]=v;cases['even4_delivery'+k]=dict(c,sha256=h)
 dump(out/'cases.json',cases);dump(out/'nodes.json',nodes);dump(out/'order.json',['even4_delivery'+k for k in keys])
 for q,h in files.items():assert sha((out/q).read_bytes())==h
 return nodes
if __name__=='__main__':
 group,p,e,d=sys.argv[1:]
 x=json.loads((home/'plan.json').read_bytes());keys=x['groups'][group]
 assert len(set(keys))==len(keys) and not set(keys)&set(x['accepted'])
 out=Path(d);out.mkdir()
 run(Path(p),Path(e),keys,out,x['nodes'])
 print(group,len(keys),'source and ancestry verified')
