"""Verify complete or fail-stop partial 802f lanes, with no proof rechecks."""
from pathlib import Path
import sys,json,hashlib,gzip,subprocess,re,base64
assert __debug__
root=Path(__file__).resolve().parent
base=root.parent
lane=sys.argv[1]
load=lambda p:json.loads(p.read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
reg={"run":52602606599,"head":"4f3c9882295c50673559a5e69cf63f427731caf9","runner":"8cafa9874d22aa4fa6159383a8657e41ce1aee81","pin":"802f9f5af5322212e4719d7f482b750c29cf6ea6","stage":"807a399ab2581e55ed61b97d4ea5c9b6b73dfe34","jobs":{"333356":162772086508,"012347":162772085953},"plans":{"333356":"c2e931d6340aa4f96b90501004d06e3954a7d2516938ed685d09b6cfb90c925e","012347":"2c7de323aeb8cb805e0df606ac3bf082283af8e81e6a3178a5d313c19c20900d"},"status":"admitted"}
job=reg['jobs'][lane]
pin=reg['pin']
assert subprocess.check_output([sys.executable,'-I','-B',str(base/'allocation.py'),lane])==(base/(lane+'.plan')).read_bytes()
kit=base/('kit' if lane=='012347' else 'sidekit')
audit=base/('audit' if lane=='012347' else 'sideaudit')
plan=(base/(lane+'.runtime')).read_bytes()
assert sha(plan)==reg['plans'][lane]
terminal=next(iter(load(kit/'cases.json')))
a=load(base/'preflight'/(terminal+'.json'))
cases={}
for t in a['ordered_reductions']:
 lp=base/'preflight'/(t['scope']+'.json')
 cases['even4_delivery'+t['scope']]=dict(file=t['file'],target=Path(t['file']).name[:-8],inputs=a['step']['inputs'][:len(t['ancestors'])],sha256=t['source'],subgoals=len(load(lp)['hypotheses']))
cases[terminal]=a['step']
expected=['Q7_PLAN '+lane+' '+' '.join(cases)]
lines=plan.decode().splitlines()
assert lines[-2]==expected[0] and lines[-1]=='PLAN_ONLY_OK '+lane
e=(root/(lane+'.txt')).read_text().splitlines()
assert e[:len(lines)]==expected+lines[:-1]
pos=len(lines)
out={};failed=None
for key,c in cases.items():
 if pos==len(e):break
 k0=key.split('delivery')[1]
 lp=audit/'lint.json' if key==terminal else base/'preflight'/(k0+'.json')
 v=dict(source=c['sha256'],file=c['file'],target=c['target'],ancestors=[sha((kit/f).read_bytes())for f in c['inputs']])
 assert sha((kit/c['file']).read_bytes())==v['source']
 assert ' '.join(['Q7_LINEAGE',key,v['source'],*v['ancestors']]) in lines
 if out:
  prev=list(out.values())[-1]
  assert prev['inputs']+[prev['source']]==v['ancestors'] and k0 in prev['children']
 end=next((i for i in range(pos,len(e))if e[i].startswith(('Q7_HF_ACCEPTED ','Q7_HF_UNVERIFIED '))),None)
 if end is None or e[end]!='Q7_HF_ACCEPTED '+key:
  failed=key
  assert not any(l.startswith('Q7_HF_ACCEPTED ')for l in e[pos:])
  break
 lines0=[l.split() for l in e[pos:end]]
 pos=end+1
 f={}
 for tag,k,*fields in lines0:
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
 assert anc['ok'] and len(anc['checked'])==3+len(c["inputs"]) and lin['rev']==pin and lin['sha256']==v['source']
 assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
 matches=re.findall(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
 assert len(matches)==1
 axes=re.split(r',\s*',matches[0].strip())
 assert set(axes)<={'propext','Classical.choice','Quot.sound'}
 assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
 assert [l.split()[2:]for l in b['lint.log'].decode().splitlines()if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(c['inputs'],v['ancestors'],strict=True)]
 chain=v['ancestors'][0]
 for h in v['ancestors'][1:]+[v['source']]:chain=sha(bytes.fromhex(chain+h))

 assert lin['present']==[] and not y.get('errors')
 tim=re.findall(rb'Q7_TIME '+key.encode()+rb' elapsed=([0-9.]+) peak_kb=(\d+) exit=0',b['check.log'])
 assert tim
 out[k0]=dict(case=key,run=reg['run'],job=job,head=reg['head'],stage=reg['stage'],checker=pin,source=v['source'],inputs=v['ancestors'],chain802f=chain,target=y['target'],theorem=y['theorem'],verdict=y['verdict'],guard='ok',axioms=axes,seconds=float(tim[0][0]),peak_kb=int(tim[0][1]),hashes={p:sha(z)for p,z in b.items()},children=[k0+str(i+1)for i in range(c['subgoals'])],directClosure=(key==terminal))
failure=None
if failed is None:assert pos==len(e)
else:
 assert failed==terminal and e[-1].startswith('Q7_HF_UNVERIFIED '+key+' exit=')
 lines0=[l.split()for l in e[pos:-1]]
 f={}
 for tag,k,*fields in lines0:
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
 b={}
 for p,(size,h,x,n) in f.items():
  assert len(x)==n
  z=gzip.decompress(base64.b64decode(''.join(x),validate=True))
  assert len(z)==size and sha(z)==h
  b[p]=z

 assert set(b)=={'verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json'}
 y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
 assert y['verdict']=='rejected' and y['file']==v['file'] and y['target']==load(lp)['target']==lint['target'] and y['theorem']=='OMA.solution'
 assert dict(json.loads(b['tests/lineage.json']),inputs=c['inputs'],ancestors=v['ancestors'])==load(audit/'lineage.json')
 assert json.loads(b['tests/ancestors.json'])['ok'] and lint['ok'] and b['tests/identifier'].decode().strip()==c['target']
 assert [l.split()[2:]for l in b['lint.log'].decode().splitlines()if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(c['inputs'],v['ancestors'],strict=True)]
 tm=re.findall(rb'Q7_TIME '+key.encode()+rb' elapsed=([0-9.]+) peak_kb=(\d+) exit=1',b['check.log'])
 assert tm and b'Client exit 1' in b['check.log']
 failure=dict(job=job,case=key,source=v['source'],inputs=v['ancestors'],reason=y['reason'],target=y['target'],hashes={p:sha(z)for p,z in b.items()},seconds=float(tm[0][0]),peak_kb=int(tm[0][1]),guardCredit=False,axiomCredit=False)
print(json.dumps(dict(lane=lane,accepted=out,failed=failed,failure=failure,completeTerminal=len(cases)==len(out),originalClosed=False),indent=2))

