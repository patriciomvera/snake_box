"""Generate a prospective donor-local theorem bank. Do not replace any accepted reduction."""
import sys,json,re,hashlib,collections,gzip
from pathlib import Path
assert __debug__
plan,base,dest=map(Path,sys.argv[1:4]);r=sys.argv[4]
v=next(row for row in map(json.loads,plan.read_text().splitlines()) if row['root']==r)
ports=v['ports']
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(json.dumps(v['pairs'],sort_keys=True).encode())==v['pair_map_sha256']
keys=collections.defaultdict(set)
for item in v['pairs']:
 i,arg=item.split(' ',1)
 assert int(i) in {1+x+64*s for x in ports for s in range(2)}
 x,s,ns=arg.split(' ',2);x=int(x);s=int(s);ns=json.loads(ns)
 assert x in range(64) and s in range(2) and len(ns)==len(set(ns))==(2 if x in ports else 3)
 assert all((x^y)in [1,2,4,8,16,32] for y in ns)
 keys[i].add(arg)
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

# An explicitly requested materialization can only write a fresh output directory.
dest.mkdir(parents=True,exist_ok=False)
pkg=base/r[:-1]/'package'
m=json.load(open(pkg/'manifest.json'))
def read(k):
 p=base/r[:-1]/'out'/(k+'.lean.gz')
 b=gzip.decompress(p.read_bytes()) if p.exists() else (pkg/m[k]['file']).read_bytes()
 assert sha(b)==m[k]['sha256']
 return b.decode()
delta={}
def write(k,s):
 b=s.encode();assert len(b)<=524288
 delta[k]=[sha(b),len(b)]
 if '--emit' in sys.argv or k==r:(dest/(k+'.lean')).write_bytes(b)
s=read(r);assert m[r]['subgoals'] in (2,3,4) and len(s.encode())==v['stats']['ancestor_bytes']
write(r,s+head)
if '--ancestor-only' in sys.argv:sys.exit(0)
stats=dict(bank_bytes=len(head.encode()),ancestor_bytes=len((s+head).encode()),changed=0,skipped=0,distinct_local_uses=0,saved=-len(head.encode()))
for k in sorted(x for x in m if x.startswith(r) and not m[x]['subgoals']):
 s=read(k)
 if '  have good : Claims4' not in s:continue
 pre,post=s.split('  have good : Claims4')
 assert json.loads(re.search(r'def ports : List Nat := (\[.*\])',pre)[1])==ports
 args={z:a.replace(', ',',') for z,a in re.findall(r'  have Z(\d+) := \(m.upC (.*?) \(by decide\)\)',pre)}
 active=set();uses=set();units=set(re.findall(r'  have u(\d+) := (?:Z\d+\n|posOk )',pre))
 def repl(match):
  i,z,j=match.groups()
  if i!=j or args.get(z) not in ids.get(i,{}):return match[0]
  assert i in units
  active.add(i);uses.add(z)
  return 'bk'+i+ids[i][args[z]]
 post=re.sub(r'\(R u(\d+) Z(\d+) (\d+)\)',repl,post)
 if not active:continue
 for i in sorted(active,key=int):
  assert not re.search(r'\bbk'+i+r'\b',pre)
  pre+=f'  have bk{i} := C4Bank{r}x{i} (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u{i} (@R f) m.upC\n'
 b=pre+'  have good : Claims4'+post
 needed=set(re.findall(r'\bZ(\d+)\b',re.sub(r'  have Z\d+ := ','',b)))
 b=re.sub(r'  have Z(\d+) := .*?\n',lambda t:'' if t[1] in uses and t[1] not in needed else t[0],b)
 assert s.split('theorem OMA.solution')[0]==b.split('theorem OMA.solution')[0]
 savings=len(s.encode())-len(b.encode())
 if savings<=0:stats['skipped']+=1;continue
 write(k,b);stats['changed']+=1;stats['distinct_local_uses']+=len(uses);stats['saved']+=savings
print(json.dumps(dict(root=r,**stats)))

pins={p:h for h,p in (line.split() for line in (pkg/'SHA256SUMS').read_text().splitlines())}
cases=json.load(open(pkg/'cases.json'))
assert sha((pkg/'cases.json').read_bytes())==pins['cases.json']
rows={}; updated={}
for k in sorted(k for k in m if k.startswith(r)):
 a=m[k];c=cases['even4_delivery'+k];f=a['file']
 assert pins[f]==a['sha256']==c['sha256'] and a['subgoals']==c['subgoals'] and f==c['file']
 assert k==r or (k[:-1] in rows and 1<=int(k[-1])<=rows[k[:-1]][3] and c['inputs']==cases['even4_delivery'+k[:-1]]['inputs']+[m[k[:-1]]['file']])
 if k not in delta:read(k)
 h,l=delta.get(k,[pins[f],a['bytes']]);updated[f]=h
 chain,*tail=[updated.get(p,pins[p])for p in c['inputs']]
 for val in tail+[h]:chain=sha(bytes.fromhex(chain+val))
 rows[k]=[h,chain,l,a['subgoals']]
assert len(rows)==4407==1+sum(x[3]for x in rows.values())
dumps=lambda v:json.dumps(v,separators=(',',':'),sort_keys=True)+'\n'
chunks={}
for n in range(0,len(rows),500):
 f='route-%02d.json'%(n//500)
 b=dumps(dict(list(rows.items())[n:n+500])).encode()
 (dest/f).write_bytes(b);chunks[f]=sha(b)
(dest/'route.json').write_text(dumps(dict(root=r,columns=['source','ordered_chain','bytes','arity'],files=chunks,kit_sha256=sha((pkg/'SHA256SUMS').read_bytes()),stats=stats,verified=False)))
