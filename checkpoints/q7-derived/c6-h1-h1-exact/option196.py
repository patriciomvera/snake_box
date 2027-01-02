from pathlib import Path
import sys,json,hashlib,gzip,base64
from collections import Counter
g=sys.argv[1]
assert g in ['G7','G11']
D=Path(__file__).resolve().parent
dag=json.loads((D/'DAG-148.json').read_text())[g]
H=lambda b:hashlib.sha256(b).hexdigest()
for f,h in {"make123.py":"880e86400cf4df6044eb9e2c049e1ff83152f554481b96d71181894b8a564dd5","r2.py":"ba22dbbb2a134b9206bf0d812ad5cc447195e2ad4b6a1e21b22b3c1d2a5eb8da","helper.py":"09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c","v5.py":"2d1c4852706923b5aa875cf673a2b269295edaf29b3e801f99b757feee47ab7b","right.lean":"8515c714dc0f89557224a846a55581eb189cc1786da59236e79b65ab275c3aeb","physical.json":"7b7c745dc77405a81f4223c312da60c090fd7eb2c4b92e8f9549f85d28f1678f"}.items():assert H(Path(f).read_bytes())==h
for key,digest in dag['files'].items():assert H(Path(g+'.'+key).read_bytes())==digest
# Preserve the historical generator for the first six authenticated ancestors.
source=Path('make123.py').read_text().split("info=json.load(open('lineage123.json'))")[0]
source=source.replace("g='G7'","g="+repr(g))
source=source.replace("if target.startswith(selected):Path('bundle123',key+'.lean').write_bytes(z)","if target.startswith(selected):globals()['lastSource']=z")
source=source.replace(" cross=[i for i in range(a,m)", " if target.startswith(selected):m=midpoint[target]\n cross=[i for i in range(a,m)")
source=source.replace("if len(key)>=len(g+'cLL'):", "if target.startswith(selected) or len(key)>=len(g+'cLL'):")
source=source.replace("and len(key)-len(g+'c')-2>=(6 if g=='G7' else 2):","and (target.startswith(selected) or len(key)-len(g+'c')-2>=(6 if g=='G7' else 2)):")
source=source.replace("and (g=='G11' or len(key)-len(g+'c')-2>=7)","and (target.startswith(selected) or g=='G11' or len(key)-len(g+'c')-2>=7)")
# Never change the source limit. Report violations in the offline inventory.
source=source.replace("assert len(z)<=524288,(key,len(z))","assert len(z)<=524288 or target.startswith(selected)")
exec(source)
selected='unused';leaves={};checks={};midpoint={};roots=[]
for x in dag['intervals'][:6]:
 node,r=cut(*node)
 assert (x['target'],x['lo'],x['hi'],x['parent'])==(r[0],r[1],r[2],r[7][-1])
 roots.append(r)
def weight(seeds,outputs,ops):
 return 55+(29*seeds+36*outputs)//100+(38*ops)//10000
def op(a,b):return starts[b-B]-starts[a-B]-2*(b-a)
def row(i):return t[starts[i-B]+1:starts[i-B+1]]
def choose(a,b,outs):
 # extLast is local to this interval. Include all carried inputs, independent of mask coincidences.
 first={};extLast={}
 for i in range(a,b):
  for j in row(i):
   if j<a:first.setdefault(j,i)
   extLast[j]=i
 n=len(first);count=weight(n,len(outs),op(a,b))
 if count<=1150 and n<=2850 and len(outs)<=1150 and op(a,b)<=79000 and b-a+n<=12000:
  return n,count,None
 add=Counter(first.values());drop=Counter(extLast.values())
 expires=Counter(last[j] for j in range(a,b))
 best=None;left=0;right=n;carry=0;tail=len(outs)
 for i in range(a,b-1):
  m=i+1
  left+=add[i];right+=int(i in extLast)-drop[i]
  carry+=int(last[i]>=m)-expires[i]
  tail-=int(last[i]>=b)
  if tail<=0:continue
  l=weight(left,carry,op(a,m));r=weight(right,tail,op(m,b))
  key=(max(l,r),l+r,m)
  if best is None or key<best:best=key
 assert best
 return n,count,best[2]
def hlist(v):return H(array('I',v).tobytes())
def packrecord(v):return base64.b64encode(gzip.compress(json.dumps(v,separators=(',',':')).encode(),mtime=0)).decode()
def plan(root,x):
 global selected
 selected=root[0]
 result={}
 todo=[(root,'')]
 while todo:
  nd,code=todo.pop()
  target,a,b,ins,outs,P,Q,anc,key=nd
  assert len(ins)==len(set(ins))
  assert set(outs)=={j for j in range(a,b) if last[j]>=b or j==len(masks)-1}
  trueSeeds={j for i in range(a,b)for j in row(i) if j<a}
  assert trueSeeds<=set(ins)
  n,cost,m=choose(a,b,outs)
  assert n==len(trueSeeds)
  if g=='G11' and x['depth']==6:m=21561 if not code else None
  tag=[a,b,op(a,b),n,len(outs),cost,hlist(ins),hlist(outs)]
  if m is None:
   ext=[j for j in trueSeeds if j<root[1]]
   inherited.update(ext)
   produced.update(trueSeeds-set(ext))
   result[code]=tag
   continue
  midpoint[target]=m
  l,r=cut(*nd)
  _,key,sha,q,arity,pins,size=cases[target]
  assert arity==2 and pins==anc and q==target+'.R1'
  assert l[7]==r[7]==anc+[sha] and l[0]==q+'.H1' and r[0]==q+'.H2'
  assert (a,m,b)==(l[1],l[2],r[2]) and r[1]==m
  assert r[3]==ins+l[4] and l[3]==ins
  assert l[4]==[i for i in outs if i<m]+[i for i in range(a,m) if m<=last[i]<b]
  assert r[4]==[i for i in outs if i>=m]
  if not code:globals()["rootBytes"]=lastSource
  assert size==len(lastSource) and sha==H(lastSource)
  if g=='G11' and x['depth']==6:assert sha=='cbc72b7e9023838b0f3ea5da07e0ccc51c89fbcccd0fdb19a6e494536586f17a'
  result[code]=tag+[m,sha,size,checks[target][-2],checks[target][-1]]
  todo.extend([(r,code+'R'),(l,code+'L')])
 leaves1=sorted(v for v in result.values() if len(v)==8)
 assert leaves1[0][0]==root[1] and leaves1[-1][1]==root[2]
 assert all(y[1]==z[0] for y,z in zip(leaves1,leaves1[1:]))
 assert sum(y[2] for y in leaves1)==x['ops'] and len(result)==2*len(leaves1)-1
 return dict(target=selected,ancestors=root[7],tree=result)

for x,root in zip(dag['intervals'][:2],roots):
 inherited=Counter();produced=Counter()
 a=plan(root,x)
 def stat(c):
  return [len(c),sum(c.values()),max(c.values()),*[sum(n for _,n in c.most_common(i)) for i in [64,512,2048,4096]]]
 print("ACCESS",x["depth"],stat(inherited),stat(produced),H(packrecord(a).encode()),flush=True)

 def table(values):
  w=max(1,max(values).bit_length())
  e=hex(sum(x<<(w*j) for j,x in enumerate(values)))
  return f'(fun i : Nat => ({e} >>> ({w}*i)) &&& {hex((1<<w)-1)})'
 lit='(Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ r v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| r (v >>> 13)) 64)'
 pos={x:i for i,x in enumerate(root[3])}
 ranked=sorted(inherited,key=lambda x:(-inherited[x],x))[:1024]
 assert len(ranked)==1024
 hot=''
 for start in range(0,1024,64):
  page=ranked[start:start+64]
  keys=[pos[i] for i in page]
  codes=[]
  for i in page:
   bits=indices(masks[i])
   assert 2<=min(bits) and max(bits)<8192 and len(bits)<=64
   c=sum(k<<(13*j) for j,k in enumerate(bits))
   assert sum(1<<((c>>(13*j))&8191) for j in range(len(bits)))==masks[i]
   codes.append(c)
  hot+=f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Shared{start} : ∀ j : Fin 64, (Classical.choose {root[5]}) ({table(keys)} j.val) = {lit} ({table(codes)} j.val) := by
  rw [{rwpath(root[5])}]
  decide +kernel
"""
 end=('end '+R(root[0]+'.R1')+'\n').encode()
 assert rootBytes.endswith(end)
 zz=rootBytes[:-len(end)]+hot.encode()+end
 assert len(zz)<=524288
 assert [g,x['depth'],root[0]+'.R1',root[7],H(rootBytes),len(rootBytes),H(zz),len(zz),sum(inherited[j] for j in ranked),base64.b64encode(gzip.compress(zz,mtime=0)).decode()]==next(v for v in json.loads((D/'OPTION-196.json').read_text()) if v[0:2]==[g,x['depth']])
 print('MATCH',g,x['depth'],H(zz),len(zz))
