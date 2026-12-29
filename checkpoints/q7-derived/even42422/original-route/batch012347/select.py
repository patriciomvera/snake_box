from pathlib import Path
import json,hashlib,subprocess,concurrent.futures,sys
d=Path('build/42422442/package')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((d/'SHA256SUMS').read_bytes())=='135d7342070493a3abdafb8ca518b75e609676348b0a6c2f50bbb70941a28702'
pins={p:h for h,p in (l.split()for l in (d/'SHA256SUMS').read_text().splitlines())}
m=json.load(open(d/'manifest.json')); c=json.load(open(d/'cases.json'))
s=json.load(open('rows.json'))
prior=['424224423'+t for t in ('14424','143121','1132223','123123')]
donor='424224423'
def children(k):return [k+str(i+1)for i in range(m[k]['subgoals'])]
def walk(k):
 yield k
 for j in children(k):yield from walk(j)
tree=list(walk(donor))
assert set(tree)=={k for k in m if k.startswith(donor)}
sealed=[donor+t for t in ('3','4','23','24')]
pending=[k for k in tree if not k.startswith(tuple(sealed))]
assert len(pending)==3361
rank=[]
for k in pending:
 if not k.startswith(donor+'1') or not children(k) or any(k.startswith(p) or p.startswith(k) for p in prior):continue
 l=children(k)
 if not all(m[j]['resolutions'] for j in l):continue
 cost=sum(s[j][2]for j in l)
 rank.append((-len(l),cost,k))
selected=[k for n,b,k in sorted(rank)if b<=646000][:32]
files=set()
for k in selected:
 for j in walk(k):
  v=c['even4_delivery'+j];files.update(v['inputs']+[v['file']])
print(len(tree),len(pending),len(rank),len(selected),len(files))
if '--fetch' in sys.argv:
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8/checkpoints/q7-even-42422-42422442/'
 def get(p):
  f=d/p
  if not f.exists():
   b=subprocess.check_output(['curl','-q','--max-time','75','--retry','3','-fsSL',url+p])
   assert sha(b)==pins[p]
   f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
  assert sha(f.read_bytes())==pins[p]
 with concurrent.futures.ThreadPoolExecutor(6)as pool:list(pool.map(get,sorted(files)))
