import json,re,hashlib
from pathlib import Path
p=json.load(open('packed-pair6_common411_r3_h1-6.json'));words=[int(w,16)for w in p['root_words']]
def decode(w):
 m=0
 while w:m|=1<<(w&2047);w>>=11
 return m
def mks(xs,d):return decode(xs[0]) if d==0 or len(xs)<=1 else (mks(xs[::2],d-1),mks(xs[1::2],d-1))
def conv(t):
 if isinstance(t,int):return t
 a,b=t
 if isinstance(a,int) and isinstance(b,int):return a,b,a,b
 if isinstance(a,int):return a,conv(b[0]),a,conv(b[1])
 if isinstance(b,int):return conv(a[0]),b,conv(a[1]),b
 return conv(a[0]),conv(b[0]),conv(a[1]),conv(b[1])
def get(s,i):return s if isinstance(s,int) else get(s[i%4],i//4)
def put(s,i,x,d):
 if d==0:return x
 a=[s]*4 if isinstance(s,int) else list(s);a[i%4]=put(a[i%4],i//4,x,d-1);return tuple(a)
def enc(x):
 bits=[i for i in range(x.bit_length())if x>>i&1];y=0
 for i in reversed(bits):y=(y<<11)+i
 assert decode(y)==x;return y,len(bits)
def pr(s):
 if isinstance(s,int):
  n,l=enc(s);t='(.tip '+hex(s)+')';v='(.tip (Replay.readBits '+str(l)+' '+hex(n)+'))'
  return min([t,v],key=len)
 return '(.node '+' '.join(map(pr,s))+')'
def join(xs):
 if len(xs)==1:return xs[0]
 i=len(xs)//2;return f"(.seq ({join(xs[:i])}) ({join(xs[i:])}))"
s=conv(mks(words,10));a=get(s,0);n=0;even=sum(1<<(2*i)for i in range(1024));groups=[];segments=[];snaps=[]
for j,(dep,h) in enumerate(re.findall(r'packedGroup (\d+) (0x[0-9a-f]+)',p['program'])):
 groups.append('ReplayFast.packedGroup '+dep+' '+h)
 w=int(h,16);total=16*2**int(dep)
 for k in range(total):
  t=w&32767;w>>=15;n+=1;tag=t&3;i=t>>2
  if tag==1:a=get(s,i)
  elif tag==2:
   b=get(s,i);m=a&(b>>1)&even
   if m:q=m&-m;a=(a^q)|(b^(q*2))
   else:
    m=(a>>1)&b&even
    if m:q=m&-m;a=(b^q)|(a^(q*2))
    else:a|=b
  elif tag==3:s=put(s,i,a,6)
 if n in (4096,8192):
  segments.append(join(groups));groups=[];snaps.append((pr(s),hex(a)))
assert n==13312 and a==0 and len(snaps)==2
segments.append(join(groups))
new=[]
for i,g in enumerate(segments,1):new.append(f'private def prog{i} : ReplayFast.Prog := '+g)
for i,(st,ac) in enumerate(snaps,1):new.append(f'set_option maxRecDepth 65536 in\nprivate def state{i} : ReplayFast.Store4 × Nat := ('+st+', '+ac+')')
new.append('private def prog : ReplayFast.Prog := .seq prog1 (.seq prog2 prog3)')
opts='set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n'
initial='(ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0)'
run='ReplayFast.runProg 6 (ReplayFast.evenMask 16)'
new.append(opts+'private theorem cert1 : '+run+' '+initial+' prog1 = state1 := by decide +kernel')
new.append(opts+'private theorem cert2 : '+run+' state1 prog2 = state2 := by decide +kernel')
new.append(opts+'private theorem cert3 : ('+run+' state2 prog3).2 = 0 := by decide +kernel')
new.append(opts+'private theorem cert : ('+run+' '+initial+' prog).2 = 0 := by\n  change ('+run+' ('+run+' ('+run+' '+initial+' prog1) prog2) prog3).2 = 0\n  rw [cert1,cert2]\n  exact cert3')
new='\n'.join(new)+'\n'
for stem in ['stock','official']:
 s=Path('projected-H1-part2-'+stem+'.lean').read_text()
 orig='  | node : Store4 → Store4 → Store4 → Store4 → Store4\n'
 assert s.count(orig)==1;s=s.replace(orig,orig+'  deriving DecidableEq\n')
 start=s.index('private def prog : ReplayFast.Prog');end=s.index('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\ntheorem close',start)
 s=s[:start]+new+s[end:]
 out=Path('projected-H1-part2-checkpoints-'+stem+'.lean');out.write_text(s)
 print(stem,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
 assert len(s.encode())<=524288
print('checkpoints',[len(x[0])for x in snaps],'exact operation words',n)
