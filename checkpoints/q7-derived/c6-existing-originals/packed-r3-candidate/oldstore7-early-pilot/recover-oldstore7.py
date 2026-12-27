# Deterministic exact old proof source recovery; no solver, no new search.
import re,json,collections,hashlib
from pathlib import Path
s=Path('../packed-H1.lean').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='84ff261f04c85fdb351dc0920a08531a1c3dd624bfe85b801592cbec5eda5204'
i=s.rindex('have packedClaims : Replay.Claims');refs=re.findall(r'\bv\d+\b',s[i:].split('\n',1)[0].split(':=',1)[1]);vv={}
for l in s[:i].split('\n'):
 m=re.match(r'\s*have (v\d+)\s*:= L(\d+) F ((?:\d+ )+)(.*)$',l)
 if m:
  k,n,b,t=m.groups();ids=list(map(int,b.split()));assert len(ids)==int(n);ps=re.findall(r'\bp(\d+)\b',t);vv[k]=(sum(1<<j for j in ids),list(map(int,ps)))
def mask(xs):return sum(1<<(2*abs(x)+(x<0))for x in set(xs))
def lit(i):return i//2*(-1 if i%2 else 1)
def decode(w):
 m=0
 while w:m|=1<<(w&2047);w>>=11
 return m
assert hashlib.sha256(Path('exactR7.cnf').read_bytes()).hexdigest()=='b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5'
roots=[[]]+[list(map(int,l.split()[:-1]))for l in open('exactR7.cnf').readlines()[1:]];rm=[mask(c)for c in roots]
r=json.load(open('h1-projections-audit.json'))[-1];false=mask(r['target']);extra=set();lookup=collections.defaultdict(list)
m=re.search(r'private def oldStore7 : Replay.Store := mkStore (\d+) \[([^\]]+)\]',s);depth=int(m[1]);ws=[int(x,16)for x in m[2].split(',')]
for k in refs:
 v,ps=vv[k];assert len(ps)==1;orig=rm[ps[0]];assert not(v&~orig);cut=(orig&~v)&~false
 extra.update(i for i in range(cut.bit_length())if cut>>i&1);lookup[v].append(ps[0])
assert len(refs)==len(ws)==846
assert collections.Counter(map(decode,ws))==collections.Counter(vv[k][0]for k in refs)
need={-lit(x)for x in extra};known=set(-x for x in r['target']);provs={};p=0
while not need<=known:
 p+=1;before=len(known)
 for j,c in enumerate(roots[1:],1):
  if any(x in known for x in c):continue
  live=[x for x in c if -x not in known]
  if len(live)==1:
   x=live[0];known.add(x);provs[x]=(j,[-v for v in c if v!=x])
  elif not live:raise ValueError('unexpected conflict')
 assert len(known)>before
used=set();todo=list(need)
while todo:
 x=todo.pop()
 if x in used or x not in provs:continue
 used.add(x);todo.extend(provs[x][1])
units=[dict(lit=x,root=j,antecedents=deps,mask=str(rm[j]),cut=str(rm[j]^mask([x])))for x,(j,deps)in provs.items()if x in used]
assert len(units)==34
known0=set(-x for x in r['target'])
for a in units:
 assert set(a['antecedents'])<=known0
 assert rm[a['root']]^int(a['cut'])==mask([a['lit']])
 known0.add(a['lit'])
assert need<=known0
fullcut=mask([-x for x in known0]);ids=[]
for w in ws:
 v=decode(w);valid=[j for j in lookup[v]if ((rm[j]^v)&~fullcut)==0];assert valid
 j=valid[0];assert rm[j]^(rm[j]& (rm[j]^v))==v;ids.append(j)
prog=re.search(r'private def oldProg7 : ReplayFast.Prog := ([^\n]+)',s)[1]
# Replay the original packed token stream independently, exact decoder semantics including padded noops.
store=[decode(w)for w in ws];store.extend([0]*(4**6-len(store)));a=store[0];even=(4**(128*15//2)-1)//3;ops=0;nt=0
for dep,h in re.findall(r'packedGroup (\d+) (0x[0-9a-f]+)',prog):
 w=int(h,16)
 for k in range(16*2**int(dep)):
  t=w&32767;w>>=15;nt+=1;tag=t&3;j=t>>2
  if tag==1:a=store[j]
  elif tag==2:
   b=store[j];m=a&(b>>1)&even
   if m:q=m&-m;a=(a^q)|(b^(q*2))
   else:
    m=(a>>1)&b&even
    if m:q=m&-m;a=(b^q)|(a^(q*2))
    else:a|=b
   ops+=1
  elif tag==3:store[j]=a
assert a==0
out=dict(target=r['target'],packedWord=r['packed_word'],units=units,rootIds=ids,rootWords=[hex(w)for w in ws],fullCut=str(fullcut),program=prog,depth2=depth,depth4=6,width=15,steps=ops,tokens=nt,source='packed-H1.lean',sourceSHA='84ff261f04c85fdb351dc0920a08531a1c3dd624bfe85b801592cbec5eda5204',CNF_SHA='b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5')
Path('oldstore7-exact-recovery.json').write_text(json.dumps(out,separators=(',',':')))
print('exact units',len(units),'root claims',len(ids),'resolutions',ops,'tokens',nt,'program chars',len(prog),'final',a)
