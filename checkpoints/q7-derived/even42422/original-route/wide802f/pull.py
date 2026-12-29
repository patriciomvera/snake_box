from pathlib import Path
import json,hashlib,subprocess,concurrent.futures
sha=lambda b:hashlib.sha256(b).hexdigest()
d=Path('collective/parallel')
i=json.load(open('index.json'));r=i['nodes']
assert sha(Path('index.json').read_bytes())=='4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450'
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+i['revision']+'/'
roots=['4242244312','4242244423']
def fetch(z):
 k,f,h,url=z
 p=d/'kit'/f;p.parent.mkdir(exist_ok=True,parents=True)
 if not p.exists():
  b=subprocess.check_output(['curl','-q','-fsSL','--max-time','65','--retry','2',url+f]);assert sha(b)==h;p.write_bytes(b)
 assert sha(p.read_bytes())==h
 return p.stat().st_size
todo=[]
for root in roots:
 pkg=i['packages'][root[:8]]
 path=d/root[:8]/'SHA256SUMS'
 assert sha(path.read_bytes())==pkg['checksums']
 hashes={f:h for h,f in (l.split()for l in path.read_text().splitlines())}
 for k,(_,h,ch,n) in r.items():
  if not k.startswith(root):continue
  t=i['target']+''.join('.R1.H'+a for a in k)
  f='reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'
  assert hashes[f]==h and sha(bytes.fromhex(r[k[:-1]][2]+h))==ch
  todo.append((k,f,h,base+pkg['path']+'/'))
if __name__=='__main__':
 with concurrent.futures.ThreadPoolExecutor(7)as pool:
  sizes=list(pool.map(fetch,todo))
 print(sum(sizes),max(sizes))
