import re,sys,json,hashlib
from pathlib import Path
def toks(s):
 t=[]
 for d,n in re.findall(r'packedGroup (\d) (0x[\da-f]+)',s):
  x=int(n,16)
  for i in range(16<<int(d)):t.append(x&32767);x>>=15
  assert x==0
 return t
def cut(s):
 t=toks(s); l=len(t); E=(4**217-1)//3
 a=iter(re.findall(r'node|lf \d+',re.search(r'private def s\d+ : Store4 := (.+)',s)[1]))
 def parse():
  v=next(a)
  if v=='node':return [parse() for i in range(4)]
  x=int(v.split()[1]);m=0
  while x:m|=1<<(x&8191);x>>=13
  return m
 init=parse()
 def get(i):
  v=init
  while isinstance(v,list):v=v[i%4];i//=4
  return v
 st={};acc=get(0);seen={};best=None;front=[];live=set()
 for i in reversed(range(l)):
  j=t[i]>>2;op=t[i]%4
  if op==3:live.discard(j)
  if op in (1,2):live.add(j)
  if op==1 and l*0.45<i<l*0.55:seen[i]=live.copy()
 for i,v in enumerate(t):
  j=v>>2;op=v%4
  if i in seen:
   h={k:st[k] for k in sorted(st.keys()&seen[i]) if st[k]!=get(k)}
   front.append((sum(6+3.25*m.bit_count() for m in h.values()),i,len(h)))
   score=abs(i-l//2)/8+front[-1][0]
   if best is None or score<best[0]:best=(score,i,h)
  if op==1:acc=st.get(j,get(j))
  if op==2:
   x,y=acc,st.get(j,get(j));m=x&(y>>1)&E
   if not m:x,y=y,x;m=x&(y>>1)&E
   assert m
   p=m&-m;acc=(x^p)|(y^(p*2))
  if op==3:st[j]=acc
 assert acc==0
 _,i,h=best
 def encode(m):
  assert m.bit_count()<=64 and m%2==0
  r=[i for i in range(m.bit_length()) if m>>i&1]
  return sum(x<<(13*j) for j,x in enumerate(r))
 table='['+','.join('(%d,%s)'%(k,min(str(encode(m)),hex(encode(m)),key=len)) for k,m in h.items())+']'
 def pack(t):
  v=t+[0]*(-len(t)%16)
  a=[]
  for j in range(0,len(v),1024):
   b=v[j:j+1024]
   while b:
    d=len(b).bit_length()-5;count=16<<d
    a.append('(ReplayFast.packedGroup %d 0x%x)'%(d,sum(x<<(15*k) for k,x in enumerate(b[:count]))));b=b[count:]
  while len(a)>1:a=['(q '+a[j]+' '+a[j+1]+')' if j+1<len(a) else a[j] for j in range(0,len(a),2)]
  assert toks(a[0])==v
  return a[0]
 z=re.search(r'private def s(\d+) : Store4',s)[1]
 depth=int(re.search(r'runProg (\d+) \(evenMask 217\)',s)[1])
 pre='set_option maxRecDepth 524288 in\n';big=pre+'set_option maxHeartbeats 2000000000 in\n'
 a=s.index(pre+'private def p'+z);b=s.index('\n',s.index('private theorem ok'+z,a))
 defs=f"""{pre}private def fstP : Prog := {pack(t[:i])}
{pre}private def cutA : List (Nat × Nat) := {table}
{big}private theorem fstOK : fits4 (runProg {depth} (evenMask 217) (s{z},get4 s{z} 0) fstP).1 cutA = true := by rfl
{pre}private def nextS : Store4 := carry4 {depth} s{z} cutA
{pre}private def p{z} : Prog := {pack(t[i:])}
{big}private theorem ok{z} : (runProg {depth} (evenMask 217) (nextS,get4 nextS 0) p{z}).2 = 0 := by rfl"""
 out=s[:a]+defs+s[b:]
 term=f'(init4 good) p{z} ok{z}'
 assert out.count(term)==1
 out=out.replace(term,f'(splice4 (n:=217) (p:=fstP) (a:=cutA) (depth:={depth}) (init4 good) fstOK) p{z} ok{z}')
 if len(out.encode())>524288:
  out=re.sub(r'(?m)^  have (Z\d+) := \((m\.\w+ .* \(by decide\))\)$',lambda m:'  have '+m[1]+':='+m[2].replace(', ',','),out)
 if len(out.encode())>524288:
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
   assert not re.search(r'\b'+alias+r'\b',b)
   binds+='  have '+alias+' := m.'+rule+'\n'
   b=b.replace('m.'+rule+' ',alias+' ')
  out=a+'  have m := witness.model cut\n'+binds+b
 print(len(out.encode()),len(table),i,len(h),l)
 return out

if __name__=='__main__':
 src=Path(sys.argv[1]).read_bytes()
 assert hashlib.sha256(src).hexdigest()==sys.argv[2]
 out=cut(src.decode()).encode()
 assert len(out)<=524288
 with Path(sys.argv[3]).open('xb') as fp:fp.write(out)

