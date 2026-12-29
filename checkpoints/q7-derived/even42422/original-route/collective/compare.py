"""Read only published 012347 packed programs. Count structural sharing, without computing resolvents."""
import json,re,hashlib,collections
from pathlib import Path
d=Path('collective/whole22')
h=lambda b:hashlib.sha256(b).hexdigest()
assert h(Path('batch012347/sibling.json').read_bytes())=='91fdddf7f2d2230160e11649999ca5738e685a30f72a5ce0d356b063a3058e38'
rows=json.load(open('batch012347/sibling.json'))['rows']
m=json.load(open('build/42422442/package/manifest.json'))
root='42422442322'
ids={};roots={};byfile=collections.Counter();groups=collections.Counter()
def get(a,i):
 while isinstance(a,list):a=a[i%4];i>>=2
 return a
def parse(it):
 a=next(it)
 if a=='node':return [parse(it)for i in range(4)]
 v=int(a.split()[1]);mask=0
 while v:
  mask|=1<<(v&((1<<width)-1));v>>=width
 return -roots.setdefault(mask,len(roots)+1)
def collect(k):
 b=(d/(k+'.lean')).read_bytes()
 assert h(b)==rows[k]['source']
 if rows[k]['children']:return
 global width
 s=b.decode();width,n=(9,14) if 'w &&& 16383' in s else (13,15)
 assert 'w &&& '+str((1<<n)-1) in s and 'v &&& '+str((1<<width)-1) in s
 it=iter(re.findall(r'node|lf \d+',re.search(r'private def s\d+ : Store4 := (.+)',s)[1]))
 a=parse(it);assert next(it,None)==None
 slots={};acc=get(a,0);r=0;seen=set()
 for depth,bits in re.findall(r'packedGroup (\d+) (0x[\da-f]+)',s):
  groups[(n,depth,bits)]+=1
  x=int(bits,16)
  for _ in range(16<<int(depth)):
   op=x%4;i=(x&((1<<n)-1))>>2;x>>=n
   if op in (1,2):
    if i not in slots:slots[i]=get(a,i)
    z=slots[i]
    if op==1:acc=z
    else:
     r+=1;acc=ids.setdefault((acc,z),len(ids)+1);seen.add(acc)
   elif op==3:slots[i]=acc
  assert not x
 assert r==m[k]['resolutions'],(k,r,m[k]['resolutions'])
 byfile.update(seen)
keys=[k for k in rows if k.startswith(root)]
assert set(keys)=={k for k in m if k.startswith(root)}
for k in sorted(keys):collect(k)
total=sum(m[k]['resolutions'] or 0 for k in keys)
print(json.dumps(dict(root=root,bytes=sum(rows[k]['bytes']for k in keys),operations=total,distinct_ordered_expressions=len(ids),shared_multiple_files=sum(x>1 for x in byfile.values()),distinct_input_masks=len(roots),packed_groups=sum(groups.values()),distinct_packed_groups=len(groups),identical_expression_saving_upper_bound=total-len(ids),one_existing_14bit_token_per_expression_binary_bytes=(len(ids)*14+7)//8,scope='Symbolic Store4 comparison only. Identical input masks treated as shareable even across different premises. Actual theorem reuse requires matching hypotheses. No general lower bound on other representations.'),indent=2))

