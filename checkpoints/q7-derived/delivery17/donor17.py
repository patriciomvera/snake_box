import glob,re,collections
from pathlib import Path as P
r=lambda s:P(s+'.lean').read_text()
def read(d,h,i,c):
 out=set()
 def step(a,b,c):
  k=c%128;c>>=7
  if k<32:
   t=step(a|1<<k,b^1<<(32+k),c)
   return step(a|1<<(32+k),b^1<<k,t)
  if k<96:return c
  if k==96:assert a==b;out.add(a);return c
  return c>>(30 if k==97 else 64)
 assert step(d|d<<32|1<<i,((1<<64)-1)^(h|h<<32|1<<(32+i)),c)==0
 return out
groups=collections.defaultdict(set)
for f in sorted(glob.glob('Tab?.lean')):
 for d,h,i,c in re.findall(r'\((\d+),(\d+),(\d+),0x([0-9a-fA-F]+)',P(f).read_text()):
  groups[int(d).bit_count()]|=read(int(d),int(h),int(i),int(c,16))
def clean(s):return re.sub('^(?:import |#print |#check ).*\n','',s,flags=re.M).strip()+'\n'
if __name__=='__main__':
 print([(k,len(v)) for k,v in groups.items()])
 print(sum(len(clean(r(f)).encode()) for f in P('order.txt').read_text().split() if f not in ['ZCert','ZProof','Tab5']))
 print(len(set.union(*groups.values())))
