"""Repack existing indexed 000356 programs only. No search or discretionary root changes."""
from pathlib import Path
import re,json,sys,hashlib,subprocess,os
from splice import toks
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
 assert 'm.poolC' not in out
 if len(out.encode())>524288:
  anchor=pre+'private def s'+z
  assert out.count(anchor)==1
  out=out.replace(anchor,'private abbrev J := ReplayFast.Store4.node\nprivate abbrev L := ReplayFast.lf\n'+anchor)
  a,b=out.split(anchor);tree,b=b.split('\n',1)
  out=a+anchor+tree.replace('(node ','(J ').replace('(lf ','(L ')+'\n'+b
  a,b=out.split('  have m := witness.model cut\n')
  for old,name in [('zu','U'),('zl','V'),('zb','B')]:
   assert not re.search(r'\b'+name+r'\b',b)
   b=re.sub(r'\b'+old+r'\b',name,b)
  out=a+'  have m := witness.model cut\n'+b
 return out.encode(),info
def main():
 from tempfile import TemporaryDirectory
 home=Path(__file__).resolve().parent
 pkg,d=map(Path,sys.argv[1:3]);d.mkdir(exist_ok=True,parents=True)
 plan=json.loads((home/'plan.json').read_bytes())
 assert sha((home/'plan.json').read_bytes())=='e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665'
 assert sha((home/'emit.py').read_bytes())=='1f21dd7b89db7ad523f4ec9efba512fccc3fd304359658075c75f0c2905e4de4'
 assert sha((home/'splice.py').read_bytes())=='c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a'
 manifest=json.loads((pkg/'manifest.json').read_bytes())
 scope='424222112113 424222113112 42422212113 424222131111 4242221311131 4242221311132 4242221311142 4242221312 424222141114'.split()
 rows={}
 with TemporaryDirectory(dir=d) as temp:
  for k in scope:
   r=k
   while r[:-1] in manifest:r=r[:-1]
   folder=Path(temp)/r
   if not folder.exists():subprocess.run([sys.executable,'-I',home/'emit.py',pkg,folder,r],check=True)
   idx=json.loads((folder/'index.json').read_bytes())['nodes'][k]
   v=plan['nodes'][k]
   assert all(idx[name]==v[name]for name in ('target','file','original','ancestors','subgoals')) and not v['subgoals']
   f=folder/(k+'.lean')
   s=(f if f.exists()else pkg/v['file']).read_text()
   assert sha(s.encode())==idx['source']
   b,info=emit(s,4)
   assert len(b)<=524288,(k,len(b))
   assert sum(x[1]for x in info)==v['resolutions']
   assert s.split('theorem OMA.solution :')[1].split(' := by')[0]==b.decode().split('theorem OMA.solution :')[1].split(' := by')[0]
   h=sha(b)
   assert h!=v['source']
   chain=v['ancestors'][0]
   for x in v['ancestors'][1:]+[h]:chain=sha(bytes.fromhex(chain+x))
   tokens=b''.join(x.to_bytes(2,'little')for x in toks(s))
   rows[k]=dict(target=v['target'],file=v['file'],ordered_chain=chain,ancestors=v['ancestors'],source=h,indexed_input=idx['source'],bytes=len(b),blocks=info,tokens_sha256=sha(tokens))
   (d/(k+'.lean')).write_bytes(b)
   print(k,len(b),max(x[1]for x in info),flush=True)
 (d/'bounded.json').write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
