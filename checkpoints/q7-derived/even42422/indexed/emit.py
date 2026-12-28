"""C4 even 112256. Read public source files only. Never replace the base."""
import json,re,sys,hashlib,collections
from pathlib import Path
pkg,dest=map(Path,sys.argv[1:3]);r=sys.argv[3]
assert r in ('4242233','4242232')
cases=json.loads((pkg/'cases.json').read_bytes())
manifest=json.loads((pkg/'manifest.json').read_bytes())
assert hashlib.sha256((pkg/'SHA256SUMS').read_bytes()).hexdigest()=='c36ecc81e4a78f6ced33d29c7d41b4d6919f201e6e26797693d259f336a8e34a'
pins={p:h for h,p in (l.split() for l in (pkg/'SHA256SUMS').read_text().splitlines())}
def sha(b):return hashlib.sha256(b).hexdigest()
for p in ['manifest.json','cases.json']:assert sha((pkg/p).read_bytes())==pins[p]
keys=sorted(k for k in manifest if k.startswith(r))
def read(k):
 v=manifest[k];b=(pkg/v['file']).read_bytes()
 assert sha(b)==pins[v['file']]==v['sha256']
 return b.decode()
data={k:read(k) for k in keys}
pat=r'\(R u(\d+) Z(\d+) (\d+)\)'
args={};use=collections.Counter()
for k,s in data.items():
 if '  have good : Claims4' not in s:continue
 for z,a in re.findall(r'  have Z(\d+) := \(m.upC (.*?) \(by decide\)\)',s):
  a=a.replace(', ',',')
  assert args.setdefault(z,a)==a
 for i,z,j in set(re.findall(pat,s.split('  have good : Claims4')[1])):
  if i==j and i in {'1','65','20','84','45','109','49','113','76'} and z in args:
   assert re.search('  have u'+i+r' := (?:Z\d+\n|posOk )',s)
   use[i,z]+=1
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
for i in sorted(set(i for i,z in use),key=int):
 zs=sorted([z for j,z in use if i==j and use[i,z]>=4],key=int)
 if not zs:continue
 name='C4Bank'+r+'x'+i
 head+=f"""
set_option maxHeartbeats 8000000 in
theorem {name} (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*{i})))
    (resolve : ∀ {{a b : Nat}}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*{i}) ^^^ 2^(2*{i})) ||| (mask x s ns ^^^ 2^(2*{i}+1)))
    """+pair(['D '+args[z] for z in zs],True)+' := by\n  exact '+pair(['resolve unit (up '+args[z]+' (by decide)) '+i for z in zs],False)+'\n'
 ids[i]=addr(zs)
out=data.copy();out[r]+=head
assert len(out[r].encode())<=524288
for k,s in data.items():
 if '  have good : Claims4' not in s:continue
 pre,post=s.split('  have good : Claims4')
 active=set()
 def repl(m):
  global cost
  i,z,j=m.groups()
  if i!=j or z not in ids.get(i,{}):return m[0]
  assert '  have Z'+z+' := (m.upC ' in pre
  active.add(i);cost+=1
  return 'b'+i+ids[i][z]
 post=re.sub(pat,repl,post)
 for i in sorted(active,key=int):
  pre+=f'  have b{i} := C4Bank{r}x{i} (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u{i} (@R f) m.upC\n'
 s=pre+'  have good : Claims4'+post
 needed=set(re.findall(r'\bZ(\d+)\b',re.sub(r'  have Z\d+ := ','',s)))
 s=re.sub(r'  have Z(\d+) := .*?\n',lambda m:m[0] if m[1] in needed else '',s)
 assert s.split('theorem OMA.solution')[0]==data[k].split('theorem OMA.solution')[0]
 assert len(s.encode())<=524288,(k,len(s.encode()))
 out[k]=s
dest.mkdir(exist_ok=True,parents=True)
delta={};new={}
for k,s in out.items():
 v=manifest[k];c=cases['even4_delivery'+k]
 assert [k+str(i+1) for i in range(v['subgoals'])]==[t for t in keys if t[:-1]==k]
 ancestors=[new.get(p,pins[p]) for p in c['inputs']]
 b=s.encode();h=sha(b);new[c['file']]=h
 delta[k]=dict(original=v['sha256'],source=h,ancestors=ancestors,bytes=len(b),file=c['file'],target=c['target'],subgoals=c['subgoals'])
 if h!=v['sha256']:(dest/(k+'.lean')).write_bytes(b)
index=dict(root=r,projections=ids,applications=cost,nodes=delta,bytes_saved=sum(len(data[k].encode())-len(out[k].encode()) for k in keys))
(dest/'index.json').write_text(json.dumps(index,sort_keys=True,separators=(',',':'))+'\n')
print(r,cost,sum(map(len,ids.values())),index['bytes_saved'])

