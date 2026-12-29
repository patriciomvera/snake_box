"""Offline C4 even pilot. Run in candidate directory with original kit/ subdirectory."""
import sys,re,hashlib,collections,json
from pathlib import Path
assert __debug__
r='424224423234'
ports=[0,42,44,48]
sha=lambda b:hashlib.sha256(b).hexdigest()
src=Path('kit')
assert sha((src/'SHA256SUMS').read_bytes())=='16e327b04904ff9f4cbae74d116e3f6d35bd800279dbcf910673d7592dca3e6e'
rows=json.load(open(src/'scope.json'))['rows']
cases=json.load(open(src/'cases.json'))
data={}
for k,v in rows.items():
 if not k.startswith(r):continue
 s=(src/v['file']).read_bytes()
 assert sha(s)==v['source']
 data[k]=s.decode()
# Only use the three inherited occupancy literals with identical proof signatures.
units={'64','78','126'}
pat=re.compile(r'\(R u(\d+) (Z\d+|\((?:zu|m\.upC|U) \d+ [01] \[[\d, ]+\] \(by decide\)\)) (\d+)\)')
def parts(s):
 a,b=s.split('  have good : Claims4')
 assert 'def ports : List Nat := [0,42,44,48]' in a
 assert units<=set(re.findall(r'  have u(\d+) := posOk ',a))
 assert 'theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat)' in a
 aliases=['m.upC']+re.findall(r'  have (\w+) := m\.upC\n',a)
 z=dict(re.findall(r'  have (Z\d+)\s*:=\s*\(?((?:zu|m\.upC|U) \d+ [01] \[[\d, ]+\] \(by decide\))\)?\n',a))
 def key(m):
  i,y,j=m.groups()
  if i!=j or i not in units:return
  v=z.get(y) if y.startswith('Z') else y[1:-1]
  if not v or v.split()[0] not in aliases:return
  x,s,ns=v.split(' ',1)[1].split(' (by decide)')[0].split(' ',2)
  x=int(x);s=int(s);ns=json.loads(ns)
  assert 0<=x<64 and s in (0,1) and len(set(ns))==len(ns)==(2 if x in ports else 3)
  assert all(x^t in (1,2,4,8,16,32)for t in ns)
  return i,f'{x} {s} '+json.dumps(ns,separators=(',',':'))
 return a,b,key
hits=collections.Counter();across=collections.Counter()
for k,s in data.items():
 if rows[k]['children']:continue
 a,b,key=parts(s)
 matches=[v for m in pat.finditer(b) if (v:=key(m))]
 hits.update(matches);across.update(set(matches))
keys=collections.defaultdict(set)
for (i,v),n in across.items():
 if n>=4:keys[i].add(v)
assert keys
def pair(vals,kind):
 if len(vals)==1:return vals[0]
 j=len(vals)//2
 a,b=pair(vals[:j],kind),pair(vals[j:],kind)
 return ('('+a+' ∧ '+b+')') if kind else ('⟨'+a+','+b+'⟩')
def addr(xs,p=''):
 if len(xs)==1:return {xs[0]:p}
 j=len(xs)//2
 return {**addr(xs[:j],p+'.1'),**addr(xs[j:],p+'.2')}
head='';ids={};cost=0
for i in sorted(keys,key=int):
 zs=sorted(keys[i])
 if not zs:continue
 name='C4Bank'+r+'x'+i
 head+=f"""
set_option maxHeartbeats 8000000 in
theorem {name} (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*{i})))
    (resolve : ∀ {{a b : Nat}}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if {ports}.contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*{i}) ^^^ 2^(2*{i})) ||| (mask x s ns ^^^ 2^(2*{i}+1)))
    """+pair(['D '+z for z in zs],True)+' := by\n  exact '+pair(['resolve unit (up '+z+' (by decide)) '+i for z in zs],False)+'\n'
 ids[i]=addr(zs)


out=Path(sys.argv[1]);out.mkdir()
newfiles={};index={};calls=0
for k,s in sorted(data.items()):
 v=rows[k];c=cases['even4_delivery'+k]
 result=s
 if k==r:result+=head
 if not v['children']:
  a,b,key=parts(s);active=set();back={}
  def replace(m):
   global calls
   kv=key(m)
   if not kv or kv[1] not in keys[kv[0]]:return m[0]
   i,arg=kv;active.add(i);calls+=1
   return 'qv'+i+ids[i][arg]
  new=pat.sub(replace,b)
  for i in sorted(active,key=int):
   assert not re.search(r'\bqv'+i+r'\b',s)
   a+=f'  have cb{i} := C4Bank{r}x{i} (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u{i} (@R f) m.upC\n'
   for arg,at in ids[i].items():back['qv'+i+at]=(i,arg)
  # Expand every projection and compare canonical resolution terms exactly.
  def canonical(m):
   q=key(m)
   return repr(q) if q and q[1] in keys[q[0]] else m[0]
  assert re.sub(r'qv\d+(?:\.[12])*',lambda m:repr(back[m[0]]),new)==pat.sub(canonical,b)
  needed=set(re.findall(r'\bZ\d+\b',re.sub(r'  have Z\d+\s*:=\s*','',a+new)))
  a=re.sub(r'  have (Z\d+)\s*:=.*\n',lambda m:'' if m[1]not in needed and re.search(r'\b'+m[1]+r'\b',b)else m[0],a)
  result=a+'  have good : Claims4'+new
  assert result.split('theorem OMA.solution')[0]==s.split('theorem OMA.solution')[0]
 d=result.encode();assert len(d)<=524288
 if result!=s:(out/(k+'.lean')).write_bytes(d)
 h=sha(d);newfiles[c['file']]=h
 anc=[newfiles.get(p,y)for p,y in zip(c['inputs'],v['ancestors'],strict=True)]
 chain=anc[0]
 for t in anc[1:]+[h]:chain=sha(bytes.fromhex(chain+t))
 index[k]=dict(prior=v['source'],source=h,bytes=len(d),chain=chain,children=v['children'])
assert len(index)==24 and sorted(x for v in index.values() for x in v['children'])==sorted(set(index)-{r})
stats=dict(root=r,keys=sum(map(len,keys.values())),uses=calls,added=len(head.encode()),net_saved=sum(len(s.encode())-index[k]['bytes'] for k,s in data.items()),max_bytes=max(x['bytes']for x in index.values()))
(out/'index.json').write_text(json.dumps(dict(stats=stats,rows=index),sort_keys=True,separators=(',',':'))+'\n')
print(stats)
