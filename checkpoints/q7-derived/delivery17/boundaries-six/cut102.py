import sys,json,hashlib
from pathlib import Path
exec(Path('six97.py').read_text().replace("open('/dev/shm/d25/Six57.json')","open('Six57.json')"))
from array import array
last=array('I',[0])*n
for i in range(len(base),n):
 if not active[i]:continue
 last[A[i]]=i
 if B[i]:last[B[i]]=i
assigned=array('I',range(len(base)))
assigned.extend(array('I',[0])*(n-len(base)))
live=set()
def enc(k):
 m=masks[k];v=0;j=0
 while m:
  x=m&-m
  v|=(x.bit_length()-1)<<(13*j)
  j+=1;m-=x
 assert j<=7128
 return v
def snapshot(k):
 words=[enc(i) for i in sorted(live)]
 text='['+','.join(str(a) for a in words)+']'
 print(k,len(words),len(text))
 return dict(step=k,clauses=len(words),characters=len(text),sha256=hashlib.sha256(text.encode()).hexdigest())
fronts=[];total=0
for i in range(len(base),n):
 if not active[i]:continue
 for z in (A[i],B[i]):
  if z and last[z]==i:live.discard(z)
 if B[i]:
  total+=1
  live.add(i)
 else:live.add(i)
 if total and B[i] and (total==512 or total%24576==0):fronts.append(snapshot(total))
assert total==steps
Path(group+'.boundary.json').write_text(json.dumps(dict(port=group,resolutions=total,frontiers=fronts),indent=2)+'\n')
