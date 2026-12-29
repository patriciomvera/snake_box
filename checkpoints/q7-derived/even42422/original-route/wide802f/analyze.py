from pathlib import Path
import json,subprocess as sp,sys
r=json.load(open('index.json'))['nodes']
cost={}
for z in ('4242244312','4242244423'):
 keys=[k for k in r if k.startswith(z)]
 for k in sorted(keys,key=len,reverse=True):
  size=sum(j.startswith(k) for j in keys)
  if size==1:cost[k]=(1,'archive');continue
  fallback=sum(cost[k+str(i+1)][0]for i in range(r[k][3]))+1
  if size>16:cost[k]=(fallback,'retain');continue
  if size<=4:cost[k]=(fallback,'unchanged');continue
  p=sp.run([sys.executable,'-I','-B','wide/side.py',k],capture_output=True,text=True)
  if p.returncode:cost[k]=(fallback,'unsupported');continue
  values=list(map(int,p.stdout.strip().split()[1:4]))
  assert values[0]==size
  cost[k]=(1 if values[1]<=1894400 else fallback,'fit' if values[1]<=1894400 else 'over',*values)
 print(z,len(keys),cost[z],sorted([(cost[k][2],k,cost[k][3])for k in keys if cost[k][1]=='fit'],reverse=True)[:3],flush=True)
Path('wide/side-report.json').write_text(json.dumps(cost,sort_keys=True,separators=(',',':'))+'\n')

