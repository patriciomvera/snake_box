import collections,gzip
"""Repack existing indexed 012347 programs only. No search or discretionary root changes."""
from pathlib import Path
import re,json,sys,hashlib,subprocess,os
import re,sys,json,hashlib
from pathlib import Path
def toks(s):
 t=[]
 for d,n in re.findall(r'packedGroup (\d) (0x[\da-f]+)',s):
  x=int(n,16)
  for i in range(16<<int(d)):t.append(x&32767);x>>=15
  assert x==0
 return t

sha=lambda b:hashlib.sha256(b).hexdigest()
def decode(x,width):
 bits=[]
 while x:
  bits.append(x%2**width);x>>=width
 assert len(bits)<=64 and all(0<i<434 for i in bits)
 return bits
def encode(ns,width):
 assert all(x<2**width for x in ns)
 return sum(x<<(width*i)for i,x in enumerate(ns))
def rewire(m):
 a=decode(int(m[1]),13);v=encode(a,9);assert decode(v,9)==a
 return 'lf '+str(v)
def cuts(s,n):
 t=toks(s);l=len(t);E=(4**217-1)//3
 a=iter(re.findall(r'node|lf \d+',re.search(r'private def s\d+ : Store4 := (.+)',s)[1]))
 def parse():
  v=next(a)
  if v=='node':return [parse() for _ in range(4)]
  return sum(1<<x for x in set(decode(int(v.split()[1]),13)))
 init=parse()
 def get(i):
  v=init
  while isinstance(v,list):v=v[i%4];i//=4
  return v
 start={i:get(i)for i in range(max(t)//4+1)}
 live=set();at={}
 for i in reversed(range(l)):
  j=t[i]>>2;op=t[i]%4
  if op==3:live.discard(j)
  if op in (1,2):live.add(j)
  if op==1 and 0<i<l:
   h=round(i*n/l)
   if 0<h<n and abs(i-h*l/n)<l/n*.12 and (not at.get(h) or min(at[h])-i>30):at.setdefault(h,{})[i]=live.copy()
 def run(st,p):
  acc=st[0]
  for v in p:
   j=v>>2;op=v%4
   if op==1:acc=st[j]
   if op==2:
    x,y=acc,st[j];m=x&(y>>1)&E
    if not m:x,y=y,x;m=x&(y>>1)&E
    assert m
    q=m&-m;acc=(x^q)|(y^(q*2))
   if op==3:st[j]=acc
  return acc
 result=[];last=0;state=start.copy();base=start.copy()
 for h in range(1,n):
  i=last;best=None
  for j,active in sorted(at[h].items()):
   run(state,t[i:j]);i=j
   carry={u:state[u]for u in sorted(active)if state[u]!=base[u]}
   score=sum(6+2.25*x.bit_count() for x in carry.values())+abs(i-h*l/n)*.40
   if best is None or score<best[0]:best=score,i,carry
  _,i,carry=best
  state=base.copy();run(state,t[last:i]);base.update(carry)
  assert all(base[u]==state[u] for u in at[h][i]) and t[i]%4==1
  result.append((t[last:i],carry));last=i
 assert run(base,t[last:])==0
 result.append((t[last:],{}))
 return result
def pack(t):
 v=t+[0]*(-len(t)%16);a=[];back=[]
 for j in range(0,len(v),1024):
  b=v[j:j+1024]
  while b:
   d=len(b).bit_length()-5;count=16<<d;x=encode(b[:count],14)
   a.append('(ReplayFast.packedGroup %d 0x%x)'%(d,x));b=b[count:]
   for _ in range(count):back.append(x&16383);x>>=14
 assert back==v
 while len(a)>1:a=['(q '+a[j]+' '+a[j+1]+')' if j+1<len(a) else a[j] for j in range(0,len(a),2)]
 return a[0]
def emit(s,n):
 z=re.search(r'private def s(\d+) : Store4',s)[1];depth=int(re.search(r'runProg (\d+) \(evenMask 217\)',s)[1])
 pre='set_option maxRecDepth 524288 in\n';big=pre+'set_option maxHeartbeats 2000000000 in\n'
 a=s.index(pre+'private def p'+z);b=s.index('\n',s.index('private theorem ok'+z,a))
 src=s[:a];tail=s[b:];state='s'+z;proof='(init4 good)';info=[]
 src=src.replace('v &&& 8191','v &&& 511').replace('v >>> 13','v >>> 9')
 src=re.sub(r'lf (\d+)',rewire,src)
 i=src.index('def stepWord ');j=src.index('end ReplayFast',i)
 src=src[:i]+src[i:j].replace('32767','16383').replace('>>> 15','>>> 14').replace('1152921504606846975',str(2**56-1)).replace('>>> 60','>>> 56').replace('>>> 120','>>> 112').replace('>>> 180','>>> 168').replace('240 * 2 ^ d','224 * 2 ^ d')+src[j:]
 for i,(t,h) in enumerate(cuts(s,n)):
  info.append([len(t),sum(x%4==2 for x in t),len(h)])
  p=f'part{i}';a=f'tab{i}';ok=f'check{i}'
  src+=pre+f'private def {p} : Prog := {pack(t)}\n'
  run=f'runProg {depth} (evenMask 217) ({state},get4 {state} 0) {p}'
  if i<n-1:
   pairs=[]
   for u,m in h.items():
    ns=[b for b in range(m.bit_length()) if m>>b&1];x=encode(ns,9);assert decode(x,9)==ns
    pairs.append(f'({u},{x})')
   src+=pre+f'private def {a} : List (Nat × Nat) := ['+','.join(pairs)+']\n'
   src+=big+f'private theorem {ok} : fits4 ({run}).1 {a} = true := by rfl\n'
   src+=pre+f'private def after{i} : Store4 := carry4 {depth} {state} {a}\n'
   proof=f'(splice4 (n:=217) (p:={p}) (a:={a}) (depth:={depth}) {proof} {ok})';state=f'after{i}'
  else:
   src+=big+f'private theorem {ok} : ({run}).2 = 0 := by rfl\n'
   term=f'(init4 good) p{z} ok{z}';assert tail.count(term)==1
   tail=tail.replace(term,f'{proof} {p} {ok}')
 out=src+tail
 out=re.sub(r'(?m)^  have (Z\d+) := \((m\.\w+ .* \(by decide\))\)$',lambda m:'  have '+m[1]+':='+m[2].replace(', ',','),out)
 import collections
 cnt=collections.Counter(re.findall(r'\bZ\d+',out))
 ins={}
 def short(m):
  if cnt[m[1]]!=2:return m[0]
  ins[m[1]]='('+m[2]+')'
  return ''
 out=re.sub(r'(?m)^  have (Z\d+):=(m\.\w+ .* \(by decide\))\n',short,out)
 out=re.sub(r'\bZ\d+',lambda m:ins.get(m[0],m[0]),out)
 a,b=out.split('  have m := witness.model cut\n')
 binds=''
 for rule,alias in [('upC','zu'),('poolC','zp'),('lowC','zl'),('bitC','zb')]:
  if "m."+rule+" " not in b:continue
  assert not re.search(r'\b'+alias+r'\b',b)
  binds+='  have '+alias+' := m.'+rule+'\n'
  b=b.replace('m.'+rule+' ',alias+' ')
 out=a+'  have m := witness.model cut\n'+binds+b

 if len(out.encode())>524288:
  anchor=pre+'private def s'+z
  assert out.count(anchor)==1
  out=out.replace(anchor,'private abbrev J := ReplayFast.Store4.node\nprivate abbrev L := ReplayFast.lf\n'+anchor)
  a,b=out.split(anchor);tree,b=b.split('\n',1)
  out=a+anchor+tree.replace('(node ','(J ').replace('(lf ','(L ')+'\n'+b
  a,b=out.split('  have m := witness.model cut\n')
  for old,name in [('zp','W'),('zu','U'),('zl','V'),('zb','B')]:
   assert not re.search(r'\b'+name+r'\b',b)
   b=re.sub(r'\b'+old+r'\b',name,b)
  out=a+'  have m := witness.model cut\n'+b
 return out.encode(),info

def bounded(k,s):
 ts=toks(s);steps=sum(x%4==2 for x in ts)
 if steps<=16500:return s.encode()
 for n in range((steps+12999)//13000,1,-1):
  b,info=emit(s,n)
  if len(b)<=524288:break
 assert len(b)<=524288 and sum(t[1]for t in info)==steps
 assert b.decode().split('theorem OMA.solution :')[1].split(' := by')[0]==s.split('theorem OMA.solution :')[1].split(' := by')[0]
 v=dict(source=sha(b),blocks=info,tokens_sha256=sha(b''.join(x.to_bytes(2,'little')for x in ts)))
 s=b.decode()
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
 meta[k]=v
 parts=len(v['blocks'])
 assert 2<=parts<=6 and s.count('(splice4 (n:=217)')==parts-1 and s.count('private theorem check')==parts


 return b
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
delta={};meta={};prior={};issues={};sel=sys.argv[5]
assert sel.startswith(r) and r in ['424224422','424224423']
omit=('4242244234',)
def selected(k):
 return k.startswith(sel) and not k.startswith(omit)

def write(k,s):
 b=s.encode();assert len(b)<=524288
 delta[k]=[sha(b),len(b)]
 prior[k]=sha(b)
 if not m[k]['subgoals'] and '  have good : Claims4' in s:
  try:b=bounded(k,s)
  except (ValueError,KeyError,AssertionError,IndexError,TypeError) as err:
   import traceback
   issues[k]=[type(err).__name__,traceback.extract_tb(err.__traceback__)[-1].lineno]
   meta.pop(k,None)
 delta[k]=[sha(b),len(b)]
 if '--emit' in sys.argv:(dest/(k+'.lean')).write_bytes(b)
s=read(r);assert m[r]['subgoals'] in (2,3,4) and len(s.encode())==v['stats']['ancestor_bytes']
write(r,s+head)
if '--ancestor-only' in sys.argv:sys.exit(0)
stats=dict(bank_bytes=len(head.encode()),ancestor_bytes=len((s+head).encode()),changed=0,skipped=0,distinct_local_uses=0,saved=-len(head.encode()))
for k in sorted(x for x in m if selected(x) and not m[x]['subgoals']):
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



cases=json.load(open(pkg/'cases.json'))
pins={p:h for h,p in (l.split()for l in (pkg/'SHA256SUMS').read_text().splitlines())}
updated={}
rows={}
for k in sorted(m):
 if not(selected(k) or (sel.startswith(k) and k.startswith(r))):continue
 if k not in delta:write(k,read(k))
 c=cases['even4_delivery'+k]
 h,l=delta[k]
 updated[c['file']]=h
 chain,*tail=[updated.get(p,pins[p])for p in c['inputs']]
 for val in tail+[h]:chain=sha(bytes.fromhex(chain+val))
 rows[k]=[h,chain,l,c['subgoals'],prior[k]]
assert sum(selected(k) for k in rows)==1+sum(x[3] for k,x in rows.items()if selected(k))
for name,x in [('rows',rows),('meta',meta),('issues',issues)]:
 (dest/(name+'.json')).write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
print(len(rows),len(meta),len(issues),max(v[2] for v in rows.values()),collections.Counter(str(t)for t in issues.values()).most_common(5))
