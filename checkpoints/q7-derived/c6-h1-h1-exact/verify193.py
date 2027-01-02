"""Offline structural audit only. Never runs Lean, a checker or a worker."""
from pathlib import Path
import base64,gzip,json,hashlib,sys,re
D=Path(__file__).resolve().parent
J=lambda f:json.loads((D/f).read_bytes())
H=lambda b:hashlib.sha256(b).hexdigest()
dec=lambda s:gzip.decompress(base64.b64decode(s,validate=True))
assert __debug__
F=J('FRONTIER-187.json')
dag=J('DAG-148.json')
m=J('CHRONO-PLAN-190.json')
assert F['state']=='open' and len(F['root']['holes'])==14
A={k:v for c in 'LR' for k,v in J('G7-D6-V17-'+c+'.json').items()}
spec=J('G11-D6-SPLIT-183-SPEC.json')
q=json.loads(next(l[10:] for l in spec['command'][2].splitlines() if l.startswith('assert q==')))
assert H(json.dumps(q).encode())=='0a5175285cf676651dba374b56cd4019abf75c7d06f27af48c5a10e6c7ec2e55'
assert len(q)==3 and len(A)==15
reserved=dict(zip(['','L','R'],q))
claimed=set()
hashes=set()
done={v[0] for v in F['additionalReceipts']}
prior={v[1] for v in F['additionalReceipts']}
roots=set()
total=0
for row in m['roots']:
 g,d=row['g'],row['d']
 x=dag[g]['intervals'][d-1]
 if d>1:assert x['hi']==dag[g]['intervals'][d-2]['lo']
 assert H(row['plan'].encode())==row['compressed']
 p=json.loads(dec(row['plan']))
 proofs=json.loads(dec(row['proofs']))
 t=p['tree']
 root=p['target']
 assert root==x['target'] and root in F['root']['holes'] and root not in roots
 roots.add(root)
 assert p['ancestors'][-1]==x['parent']
 assert t[''][:3]==[x['lo'],x['hi'],x['ops']]
 frozen=g=='G11' and d==6
 seen=set()
 sizes=[]
 def visit(k,target,a,b,anc):
  seen.add(k)
  v=t[k]
  assert len(v) in (8,13) and v[:2]==[a,b] and a<b
  assert all(re.fullmatch('[0-9a-f]{64}',s) for s in v[6:8])
  if len(v)==13:
   cut,h,size=v[8:11]
   name=target+'.R1'
   assert 0<size<=524288 and a<cut<b
   assert visit(k+'L',name+'.H1',a,cut,anc+[h])+visit(k+'R',name+'.H2',cut,b,anc+[h])==v[2]
  else:
   name=target
   if frozen:h,size=reserved[k]['sha256'],reserved[k]['bytes']
   else:
    h,size,program=proofs[k]
    assert len(program)==64 and v[3]<=2850 and v[4]<=1150 and v[5]<=1150 and b-a+v[3]<=12000 and v[2]<=79000
   assert 0<size<=1850*1024
   sizes.append(size)
  assert target not in claimed and name not in done and h not in prior and h not in hashes
  claimed.add(target)
  hashes.add(h)
  if frozen:
   u=reserved[k]
   assert Path(u['file']).stem==name and [i[1] for i in u['inputs']]==anc and (h,size)==(u['sha256'],u['bytes'])
  if g=='G7' and d==6:
   z=dec(A[k][-1])
   assert A[k][:-1]==[name,anc,2 if len(v)==13 else 0,h,size] and H(z)==h and len(z)==size
  if '--claims' in sys.argv:print(json.dumps([g,d,k,name,anc,h,size,v],separators=(',',':')))
  return v[2]
 total+=visit('',root,x['lo'],x['hi'],p['ancestors'])
 assert seen==set(t) and len(sizes)==row['leaves']
 assert set(proofs)==(set() if frozen else {k for k,v in t.items() if len(v)==8})
 print('AUDIT',g,d,x['ops'],len(sizes),max(sizes),sum(sizes),max(v[10] for v in t.values() if len(v)==13),file=sys.stderr)
assert len(roots)==12 and len(claimed)==3150 and total==24078955
print('OFFLINE',len(roots),len(claimed),total,'zero verdicts',file=sys.stderr)
