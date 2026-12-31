import zipfile,hashlib,subprocess,json,glob,sys,time
from pathlib import Path
from array import array
g=sys.argv[1];start=time.time()
m=json.loads(subprocess.check_output(['tar','xOf',glob.glob('../five32/*patch.tar.zst')[0],'root32-manifests/'+g+'.json']))
z=zipfile.ZipFile('../private32/'+g+'-inputs.zip')
cnf=z.read('p.cnf');lrat=z.read('p.lrat')
for ext,b in [('cnf',cnf),('lrat',lrat)]:assert hashlib.sha256(b).hexdigest()==m[ext+'_sha256']
def mask(ls):return sum(1<<(2*abs(x)+(x<0))for x in set(ls))
roots=[0]+[mask(map(int,l.split()[:-1]))for l in cnf.splitlines()[1:]]
offset={};p=0
while p<len(lrat):
 i=lrat.index(b' ',p);j=lrat.index(b'\n',i)
 if lrat[i+1]!=100:
  k=int(lrat[p:i]);offset[k]=i+1
 p=j+1
assert lrat[offset[k]:].startswith(b'0 ')
def hints(i):
 a=offset[i];b=lrat.index(b'\n',a);c=lrat.index(b'0 ',a) if lrat[a:a+2]==b'0 ' else lrat.index(b' 0 ',a)+1
 return list(map(int,lrat[c+2:b].split()[:-1]))
used={k};nh=0
for i in reversed(offset):
 if i in used:
  t=hints(i);nh+=len(t);assert 0<min(t)<=max(t)<i
  used.update(t)
assert nh==m['ordered_hints'] and len(used)==m['root_count']+m['reachable_additions']
rr=sorted(j for j in used if j<len(roots));assert len(rr)==m['root_count']
print(g,nh,len(rr),time.time()-start,flush=True)
orig={j:roots[j] for j in rr};strong=dict(orig)
ids={j:u for u,j in enumerate(rr)}
even=((1<<4352)-1)//3
def flip(b):return ((b&even)<<1)|((b>>1)&even)
ops=0;lines=0;maxwidth=0
with open(g+'.chains','wb') as f:
 for i in offset:
  if i not in used:continue
  a=offset[i];b=lrat.index(b'\n',a)
  t=list(map(int,lrat[a:b].split()));n=t.index(0);r=t[n+1:-1];goal=mask(t[:n]);orig[i]=goal
  pivots=[];false=goal
  for j in r[:-1]:
   w=orig[j]&~false
   assert w and not w&(w-1),(i,j)
   pivots.append(flip(w));false|=pivots[-1]
  assert not orig[r[-1]]&~false
  v=strong[r[-1]];seq=[ids[r[-1]]]
  for j,u in zip(reversed(r[:-1]),reversed(pivots)):
   if v&u:
    y=strong[j];up=flip(u)
    if y&up:
     assert (flip(v)&y)==up
     v=(v^u)|(y^up);seq.append(ids[j])
    else:v=y;seq=[ids[j]]
  assert v&~goal==0
  strong[i]=v
  if len(seq)==1:ids[i]=seq[0];continue
  ids[i]=len(rr)+lines;lines+=1;ops+=len(seq)-1
  maxwidth=max(maxwidth,v.bit_count())
  f.write(array('I',[len(seq)]+seq).tobytes())
assert strong[k]==0 and ids[k]==lines+len(rr)-1
print(g,'verified',lines,ops,maxwidth,time.time()-start)
Path(g+'.roots').write_text(json.dumps([hex(roots[i])for i in rr]))
