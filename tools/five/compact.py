from pathlib import Path
p=Path('trim.py')
s=p.read_text()
a=s.index('D={}')
b=s.index('def neg(')
s=s[:a]+'''from array import array
pos=array('Q',[0])*len(base)
f=open('p.lrat','rb')
while l:=f.readline():
 a=l.split(None,2)
 if a[1]==b'd':continue
 i=int(a[0]);pos.extend([0]*(1+i-len(pos)));pos[i]=f.tell()-len(l)+1
goal=i
use=bytearray(len(pos));use[i]=1
count=0
for i in range(goal,len(base)-1,-1):
 if not use[i]:continue
 f.seek(pos[i]-1);a=f.readline().split();j=a.index(b'0')
 for v in a[j+1:-1]:use[int(v)]=1;count+=1
print(sum(use),count,flush=True)
D=None
def todoRows():
 for i in range(len(base),goal+1):
  if not use[i]:continue
  f.seek(pos[i]-1);a=f.readline().split();j=a.index(b'0')
  yield i,(bm(map(int,a[1:j])),map(int,a[j+1:-1]))
'''+s[b:]
s=s.replace("out={i:i for i in range(len(base))}", "out=array('I',range(len(base)))+array('I',[0])*(len(pos)-len(base))")
s=s.replace("in D.items():\n if i not in use:continue","in todoRows():")
s=s.replace("idx=len(masks);", "if len(cache)>1800000:cache.clear()\n  idx=len(masks);")
p.write_text(s)
