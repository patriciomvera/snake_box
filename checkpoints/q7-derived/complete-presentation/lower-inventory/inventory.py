from pathlib import Path as P
import hashlib,json,zipfile,re,sys
if not __debug__: raise RuntimeError("Use a standard Python interpreter with assertions enabled")
source,lower,extra=map(P,sys.argv[1:4])
def sha(b):return hashlib.sha256(b).hexdigest()
for a,h in zip([source,lower,extra],['73ad785a0de03098439858fbf430b1b9d02bbe5de1743808bc9822c44efa8268','171e87a7fd9925ea7da4cf46872fdfced824c2be06e81e01e44b773fc6bef371','87cc4d7d5ea1a20ddb7e56a42b67d5114c6ae6a505f6a77c3d893f41911efdd3']):
 with a.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
z,l,e=map(zipfile.ZipFile,[source,lower,extra])
assert z.testzip() is None
order=z.read('build-order.txt').decode().splitlines()
man=json.loads(z.read('manifest.json'))
assert set(order)==set(man) and len(order)==len(man)
def imports(b):return re.findall(r'(?m)^[ \t]*(?:(?:public|meta|private) +)*import +([\w.]+)',b.decode('utf-8-sig'))
g=json.loads(e.read('merged-graph.json'))
pins={};variants={};urls={}
for m in g:
 a,p=(l,'lower/src/') if 'lower/src/'+m+'.lean' in l.NameToInfo else (e,'src/')
 b=a.read(p+m+'.lean')
 assert imports(b)==g[m],m
 pins[m]=sha(b);urls[m]=('lower' if a is l else 'extra')+'/'+p
seen={'Lean','Std','Init'}
for m in order:
 b=z.read('src/'+m+'.lean')
 assert sha(b)==man[m]['sha256'],m
 ds=imports(b)
 assert set(ds)<=seen,(m,set(ds)-seen)
 seen.add(m)
 if m in g:
  if pins[m]!=sha(b):variants[m]=[pins[m],sha(b),g[m]==ds]
 else:
  g[m]=ds;pins[m]=sha(b);urls[m]='c2/src/'
lowergraph=g.copy(); lowpins=pins.copy(); lowurls=urls.copy()
for m in ['PinnedSlice','Parent','Root','Children','Bridge','ApiParent']:
 b=l.read('join/'+m+'.lean')
 if m in pins and pins[m]!=sha(b):
  assert m=="Bridge"
  print("Separate module paths required for",m,pins[m],sha(b))
 pins[m]=sha(b);urls[m]='lower/join/';g[m]=imports(b)
print('source',len(order),'variants',len(variants),'import differences',sum(not x[2] for x in variants.values()))
print('identical C2 overlaps',len(set(man)&set(lowergraph))-sum(1 for p in lowurls.values() if p=='c2/src/'))
P('variants.json').write_text(json.dumps(variants))
def closure(roots):
 ans={};active=set();missing=set()
 def go(m):
  if m in ans or m.split('.')[0] in ['Init','Lean','Std','Mathlib']:return
  if m not in g:missing.add(m);return
  assert m not in active,m
  active.add(m)
  for n in g[m]:go(n)
  active.remove(m);ans[m]=[urls[m]+m+'.lean',pins[m],g[m]]
 for m in roots:go(m)
 print(roots,len(ans),'missing',len(missing),sorted(missing)[:10])
 if missing:raise ValueError(sorted(missing))
 return ans
def write(name,roots):
 data=closure(roots)
 P(name+'.json').write_text(json.dumps(data))
 P(name+'.sha256').write_text(''.join(h+'  '+p+'\n' for p,h,_ in data.values()))
 return set(data)
for n,need in [('Bridge',['pairing_of_exclusions CertifiedCrossings.q6Cap noUnfoldedPair26 noUnfoldedPair25']),('ApiParent',['Q7PairAdapter.pairing']),('ParentCheck',['parentFromMinimum lo hi']),('Bound',['fromMinimumClasses lowerChecked upperMinimum'])]:
 b=l.read('join/'+n+'.lean').decode()
 assert all(word in b for word in need),n
print('Q7PairAdapter.pairing -> parentFromMinimum -> fromMinimumClasses -> verifiedH2')
shared=write('pairing',['ApiParent'])
for m in ['Bridge','CertifiedCrossings','Final25','Final26','Final27']:closure([m])
g,pins,urls=lowergraph,lowpins,lowurls
assert not variants
for m in ['Q7TwoCrossingsFinal','ThreeClosed','ApiFour']:closure([m])
branch=write('lower',['ApiThree','ApiFour'])
print('shared producer overlap excluding Bridge',len((shared&branch)-{'Bridge'}))
print('distinct module versions',len(shared|branch)+1)

assert set(man)<=branch
assert {m for m in branch&shared if lowpins[m]!=json.loads(P('pairing.json').read_text())[m][1]}=={'Bridge'}
assert len(branch)==47707 and len(shared)==384
