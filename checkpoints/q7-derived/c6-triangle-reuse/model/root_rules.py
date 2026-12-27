"""Generate exact root rule descriptors in the archived CNF line order."""
from pathlib import Path
import sys,os,itertools as it,re,json
def constructors(g):
 cwd=Path.cwd();directory=(cwd/'private/source/tools').resolve();sys.path.insert(0,str(directory))
 from groups import group
 from losses import rows
 n=int(g[1:]);r=[0,40,48,n];out=[];descriptors=[]
 def add(tag,*args):
  def render(z):return str(z).lower()if isinstance(z,bool) else str(z)
  out.append('(.%s %s)'%(tag,' '.join(render(z)for z in args)));descriptors.append((tag,args))
 for x in r:
  for s in range(2):add('pin',x,s)
 for i in range(128):
  a=i+1;ns=[(i^1<<j)+1 for j in range(7)]
  for t in it.combinations(ns,3):add('up',a,list(t))
  for j in ns:add('low',a,[u for u in ns if u!=j])
  for j,l in it.combinations(range(7),2):
   if i&(1<<j|1<<l)==0:add('cycle',[a,ns[j],ns[l],1+(i^1<<j^1<<l)])
  if i<64:
   for j in range(i):
    if i.bit_count()%2==j.bit_count()%2:add('endpt',i,j)
 os.chdir(directory)
 allowed,ps,clauses=group(r)
 for x in range(64):
  if x not in r and x not in allowed:add('gone',x)
 for x in allowed:
  for s in range(2):add('dbl',x,s)
 pick=json.load(open(f'pick{n}.json'))
 edges=pick[4];lhs=sorted({x for x,y in edges});add('pick',lhs)
 for x in lhs:add('link',x,sorted([y for e in edges if x in e for y in e if y!=x]))
 for a,b,c in it.combinations(allowed,3):add('nth',a,b,c)
 for clause,pr in rows(r):
  m=re.fullmatch(r'(one|two|three) h \(lim h sub\) ([0-9 ]+) \(by decide\)',pr);assert m,pr
  add('loss'+str({'one':1,'two':2,'three':3}[m[1]]),*map(int,m[2].split()))
 os.chdir(cwd)
 for s in range(2):
  b=bool(s)
  for i,x in enumerate([x for x in range(64) if x.bit_count()%2==s]):
   add('hole',x)
   for j in range(1,11):
    add('stayc',b,i,j)
    if j==1:add('firstc',b,i,x)
    else:add('incc',b,i,j,x)
  add('capc',b)
 for i in range(128):
  for x,z in it.combinations([1+(i^1<<j)for j in range(7)],2):
   for b in [False,True]:add('phasec',x,i+1,z,b)
 for m in [3,5]:
  for x in range(1,129):
   add('choose'+str(m),x)
   nn=[1+((x-1)^1<<j) for j in range(7)]
   for y in nn:
    if x<y:
     for i,j in it.product(range(m),repeat=2):
      if (i-j)%m not in [1,m-1]:add('adj'+str(m),x,y,i,j)
   for y,z in it.combinations(nn,2):
    for i in range(m):add('diff'+str(m),y,x,z,i)
 C=[list(map(int,l.split()[:-1]))for l in Path(f'private/{g}/p.cnf').read_text().splitlines()[1:]]
 assert len(out)==len(C),(len(out),len(C))
 support=[x for x in r if x.bit_count()%2==0]
 def D(x):return 193+x
 def E(x):return 129+x
 def H(x):return 257+x
 def slot(x,s):return 1+x+64*s
 def T(b,i,j):return 320+330*int(b)+10*i+j
 def lit(x,a):
  if sum((x^y).bit_count()==1 for y in support)==0:return [slot(x,0),slot(x,1)]
  return [-slot(x,a)]
 def value(tag,args):
  a=args
  if tag=='pin':return [slot(*a)]
  if tag=='up':return [-a[0]]+[-x for x in a[1]]
  if tag=='low':return [-a[0]]+a[1]+([E(a[0]-1)]if a[0]<=64 else [])
  if tag=='cycle':return [-x for x in a[0]]
  if tag=='endpt':return [-E(x)for x in a]
  if tag=='gone':return [-slot(a[0],s)for s in [0,1]]
  if tag=='dbl':return [-D(a[0]),slot(*a)]
  if tag=='pick':return [D(x)for x in a[0]]
  if tag=='link':return [-D(a[0])]+[D(x)for x in a[1]]
  if tag=='nth':return [-slot(x,s)for x in a for s in [0,1]]
  if tag.startswith('loss'):return [v for j in range(0,len(a),2) for v in lit(a[j],a[j+1])]
  if tag=='hole':return [slot(a[0],0),slot(a[0],1),H(a[0])]
  if tag=='stayc':b,i,j=a;return [-T(b,i,j),T(b,i+1,j)]
  if tag=='firstc':b,i,x=a;return [-H(x),T(b,i+1,1)]
  if tag=='incc':b,i,j,x=a;return [-H(x),-T(b,i,j-1),T(b,i+1,j)]
  if tag=='capc':return [-T(a[0],32,10)]
  if tag=='phasec':x,y,z,sgn=a;return [-x,-y,-z,(980+x)*(1 if sgn else -1),(980+z)*(1 if sgn else -1)]
  if tag.startswith(('choose','adj','diff')):
   m=int(tag[-1]);start=1108 if m==3 else 1492
   def idx(x,i):return start+128*i+x
   if tag.startswith('choose'):return [-a[0]]+[idx(a[0],i)for i in range(m)]
   if tag.startswith('adj'):return [-idx(a[0],a[2]),-idx(a[1],a[3])]
   return [-idx(a[0],a[3]),-a[1],-idx(a[2],a[3])]
  raise ValueError(tag)
 for i,((t,a),c)in enumerate(zip(descriptors,C),1):
  v=value(t,a)
  assert set(v)==set(c),(g,i,t,a,v,c)
 return out,C
if __name__=='__main__':
 for g in sys.argv[1:]:
  rules,C=constructors(g);print(g,len(rules))
