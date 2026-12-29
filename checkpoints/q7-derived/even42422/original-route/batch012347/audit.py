# Static reconstruction only. No Lean invocation.
import re,json,hashlib
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
root=Path('batch012347')
old=json.loads((root/'input.json').read_text())['rows']
def prog(s,w):
 for d,v in re.findall(r'packedGroup (\d) (0x[0-9a-f]+)',s):
  x=int(v,16)
  for _ in range(16<<int(d)):
   if x%(1<<w):yield x%(1<<w)
   x>>=w
  assert not x
def shape(s,w):
 s=re.sub(r'\(L (\d+) (\d+) (\d+) (\d+)\)',r'(node (lf \1) (lf \2) (lf \3) (lf \4))',s.replace('(N ','(node '))
 def lits(m):
  x=int(m[1]);a=[]
  while x:
   a.append(x%(1<<w));x>>=w
  return str(a)
 return re.sub(r'lf (\d+)',lits,s)
def norm(s):
 for k,v in {'upC':'zu','lowC':'zl','poolC':'zp','bitC':'zb','pinC':'zi','sepC':'zs','conC':'zc'}.items():s=s.replace('m.'+k+' ',v+' ')
 return s.replace(', ',',').strip()
def source(s):
 z={}
 for k,t in re.findall(r'^  have (Z\d+)\s*:=\s*(.*)$',s,re.M):
  z[k]=t if t.startswith('(') else '('+t+')'
 return norm(re.sub(r'\bZ\d+\b',lambda m:z[m[0]],s))
stats={}
base=Path('build/42422442/package')
man=json.load(open(base/'manifest.json'))
for k,v in json.loads((root/'kit/scope.json').read_text())['rows'].items():
 b=(root/'kit'/v['file']).read_bytes()
 assert sha(b)==v['source']
 s=b.decode()
 t=s.split('theorem OMA.solution : ')[1]
 assert 'Z' not in re.sub(r'X[A-Za-z]{2}','',t.split(':= by')[1])
 aliases=dict(re.findall(r'^  have (X[A-Za-z]{2}):=(.*)$',t,re.M))
 def alias(m):
  a=aliases[m[0]]
  return a if a.startswith('bk') else '('+a+')'
 expanded=re.sub(r'\bX[A-Za-z]{2}\b',alias,t)
 stores=re.findall(r'private def s\d+ : Store4 := (.+)',s)
 inst=[];claims=[];children=[];banks=set();allroots=0
 for j in range(1,old[k][3][3]+1):
  key=k+str(j);p=Path('ready'+k[9:])/(key+'.lean')
  chart=p.read_bytes();assert sha(chart)==old[key][3][0]
  a=chart.decode()
  w=15 if 'v &&& 8191' in a else 14
  st=re.search(r'private def s\d+ : Store4 := (.+)',a)[1]
  assert shape(st,13 if w==15 else 9)==shape(stores[j-1],9)
  stream=list(prog(a,w));inst.extend(stream)
  base=Path('build/42422442/package')
  raw=(base/man[key]['file']).read_bytes()
  assert sha(raw)==old[key][0]
  assert stream==list(prog(raw.decode(),15))
  assert sum(x%4==2 for x in stream)==old[key][2]
  assert shape(re.search(r'private def s\d+ : Store4 := (.+)',raw.decode())[1],13)==shape(stores[j-1],9)
  unit=source(a if j==1 else re.sub(r'\b(part|check|tab|after)(\d+)\b',lambda mm:'branch'+str(j-1)+mm[0],a)).split('  intro h')[-1].splitlines()[1:]
  goal=next(norm(z) for z in unit if 'have good : Claims4' in z)
  assert expanded.count(goal)==1
  for z in unit:
   if z.strip():assert norm(z) in expanded,norm(z)[:60]
   if ' := C4Bank' in z:banks.add(norm(z));allroots+=1
  claims.append(sha(goal.encode()))
  children.append(dict(id=key,resolutions=sum(x%4==2 for x in stream),archive=old[key][0],bankSource=sha(chart)))
 assert list(prog(s,14))==inst
 assert len(stores)==len(children)
 stats[k]=dict(oldBytes=sum(row[3][2] for name,row in old.items() if name.startswith(k)),archiveBytes=sum((Path('build/42422442/package')/man[name]['file']).stat().st_size for name in old if name.startswith(k)),newBytes=len(b),sha256=sha(b),sharedAliases=len(aliases),inheritedApplicationsBefore=allroots,inheritedApplicationsAfter=t.count(' := C4Bank'),normalizedClaims=claims,nonzeroProgram=sha(json.dumps(inst).encode()),children=children)
(root/'audit.json').write_text(json.dumps(stats,indent=2)+'\n')
