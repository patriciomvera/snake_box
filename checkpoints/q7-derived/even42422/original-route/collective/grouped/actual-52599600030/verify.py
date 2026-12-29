"""Verify the ordered 012347 public raw records against the pinned external and internal lineage."""
from pathlib import Path
import sys,subprocess,json,base64,re,gzip,hashlib
assert __debug__
root=Path(__file__).resolve().parent
kit=root.parents[1]/'kit'
prev=root.parents[2]/'children4/actual-52595907716'
result=subprocess.check_output([sys.executable,'-I','-B',str(prev/'verify.py'),'42422442'])
assert result==(prev/'42422442.json').read_bytes()
parent=json.loads(result)
sha=lambda x:hashlib.sha256(x).hexdigest()
load=lambda f:json.loads(f.read_bytes())
job=162761757258
pin=parent['checker']
assert sha((kit/'SHA256SUMS').read_bytes())=='8cb0ad54fe6f8164f44a601d1ef59b8f5feca5f29f07edf691aa83be5cc1e8b3'
pins={p:h for h,p in (l.split() for l in (kit/'SHA256SUMS').read_text().splitlines())}
for f in ['cases.json','scope.json']:assert sha((kit/f).read_bytes())==pins[f]
plan=(root.parent/'spine.plan').read_bytes()
assert sha(plan)=='115ab948d7f3b6ea5a2bd532fd567f31e8a4bd8201f9538ca0c0e8a4203c57df'
e=(root/'markers.txt').read_text().splitlines()
assert e[0]==plan.decode().splitlines()[-2] and e[1:5]==plan.decode().splitlines()[:-1]
pos=5
out={}
for ix,k0 in enumerate(['424224423','4242244232']):
 key='even4_delivery'+k0
 if ix==0:
  c=load(kit/'cases.json')[key];v=load(kit/'scope.json')['rows'][k0]
  for f in c['inputs']+[c['file']]:assert sha((kit/f).read_bytes())==pins[f]
  assert c['sha256']==v['source']==pins[c['file']]=='825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d'
  lp=kit.parent/(k0+'.lint.json')
  assert sha(lp.read_bytes())==v['lint']
 else:
  lp=root/(k0+'.lint.json')
  assert sha(lp.read_bytes())=='46a6c140c1d5e9ee869de0fb2c1b47a5587ac437c30a5b034b81c1c370e3a59d'
  t=c['target']+'.R1.H2'
  c=dict(inputs=c['inputs']+[c['file']],file='reductions/'+t+'.R1.lean',target=t,subgoals=4)
  h=sha((root/(k0+'.lean')).read_bytes());assert h=='57babbceb12b507c272e5ebd913d67e558aa83d9f5ff14e77fc6c39e50218f81'
  v=dict(file=c['file'],source=h,target=t,ancestors=parent['inputs']+[parent['source']],ordered_chain='b2989bf0cfcf61d0a424d90926367ab23912addad990b63ce68fb88da6163a25',children=[k0+x for x in '1234'])
 assert [sha((kit/p).read_bytes())for p in c['inputs']]==v['ancestors']==parent['inputs']+[parent['source']]
 assert k0 in parent['children']
 assert e[2+ix].split()==['Q7_LINEAGE',key,v['source'],*v['ancestors']]
 end=e.index('Q7_HF_ACCEPTED '+key,pos)
 lines=[l.split() for l in e[pos:end]]
 pos=end+1
 f={}
 for tag,k,*fields in lines:
  assert k==key
  if tag=='Q7_HF_HASH':
   p,size,h=fields
   assert p not in f
   f[p]=[int(size),h,[],None]
  else:
   assert tag=='Q7_HF_RECEIPT'
   p,i,n,x=fields
   t=f[p]
   assert int(i)==len(t[2])+1 and t[3] in (None,int(n))
   t[2].append(x);t[3]=int(n)
 assert set(f)=={'verdict.json','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json','check.log','lint.log'}
 b={}
 for p,(size,h,x,n) in f.items():
  assert len(x)==n
  z=gzip.decompress(base64.b64decode(''.join(x),validate=True))
  assert len(z)==size and sha(z)==h
  b[p]=z
 assert {p:h for h,p in (l.split()for l in b['checked.sha256'].decode().splitlines())}=={p:sha(z)for p,z in b.items()if p!='checked.sha256'}
 y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
 assert y['file']==c['file']==v['file'] and y['ok'] and not y.get('errors') and y['verdict']=='accepted'
 assert y['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
 assert len(y.get('hypotheses') or [])==c['subgoals'] and y['type']==('reduction' if c['subgoals'] else 'step')
 assert lint['ok'] and all(y.get(k)==lint.get(k)==load(lp).get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
 anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
 assert anc['ok'] and len(anc['checked'])==15+ix and lin['rev']==pin and lin['sha256']==v['source']
 assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
 matches=re.findall(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
 assert len(matches)==1
 axes=re.split(r',\s*',matches[0].strip())
 assert set(axes)<={'propext','Classical.choice','Quot.sound'}
 assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
 assert [l.split()[2:]for l in b['lint.log'].decode().splitlines()if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(c['inputs'],v['ancestors'],strict=True)]
 chain=v['ancestors'][0]
 for h in v['ancestors'][1:]+[v['source']]:chain=sha(bytes.fromhex(chain+h))
 assert chain==v['ordered_chain']
 
 parent=out[k0]=dict(case=key,run=52599600030,job=job,head='ed320fc8ccdaac420ff5633b945c8cc680d2026f',stage='80673f728b751289847a581a4c1c1ac4a5a6a029',checker=pin,source=v['source'],inputs=v['ancestors'],chain=chain,target=y['target'],theorem=y['theorem'],verdict=y['verdict'],guard='ok',axioms=axes,hashes={p:sha(z)for p,z in b.items()},children=v['children'],recursiveClosure=False)
assert pos==len(e)
print(json.dumps(out,indent=2))

