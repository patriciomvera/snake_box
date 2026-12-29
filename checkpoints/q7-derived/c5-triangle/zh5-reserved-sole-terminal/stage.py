#!/usr/bin/env python3
"""Exact reserved ZH5 current-source terminal. No checker runtime in staging."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:];plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scope,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scope.read_bytes();assert H(raw)=='cb3e18b4a54fe993b9cc2bc6a4f8d87e9f32c6fb53d11eae20e2f34416e26289';m=json.loads(raw)
assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and m['selector']==['zh5_h1_missing']
c=m['cases']['zh5_h1_missing'];assert c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and c['requires']==[]
assert len(m['ordered_ancestors'])==10 and c['inputs']==[a['staged'] for a in m['ordered_ancestors'] if not a['official']] and len(c['inputs'])==8
assert list(m['cases'])==m['selector']
payload={}
def add(rel,path,h):
 b=path.read_bytes();assert H(b)==h,(rel,h,H(b));payload[rel]=b
for f,h in m['tools'].items():add(f,old/f,h)
res=m['reservation'];add('reservation.json',new/res['path'],res['sha256']);R=json.loads(payload['reservation.json'])
assert R['current_source']['sha256']==c['sha256'] and R['target']==c['target'] and R['stale_receipt']['receipt_source_sha256']!=c['sha256']
assert R['checker_pin']==m['checker']
assert 'Kai standard-free worker' in R['reserved_for']
for a in m['ordered_ancestors']:
 b=(new/a['path']).read_bytes();assert H(b)==a['sha'] and len(b)==a['bytes']
 if a['official']:
  assert any(line.split()[1:]==[a['sha'],a['staged']] for line in payload['oma-objects.txt'].decode().splitlines())
  payload['BASE-AUDIT/'+a['staged'].split('/')[-1]]=b
 else:payload[a['staged']]=b
for i,a in enumerate(R['ordered_ancestor_chain'][4:]):
 label=a['label'];base=a['accepted_receipt_path'].rsplit('/',1)[0]
 for f in ('metrics.json','verdict.json','lint.json','check.log','lint.log'):
  p=base+'/'+f;add('PRIOR/'+str(i)+'/'+f,new/p,m['prior_raw'][p])
 mr=json.loads(payload['PRIOR/'+str(i)+'/metrics.json']);v=json.loads(payload['PRIOR/'+str(i)+'/verdict.json']);l=json.loads(payload['PRIOR/'+str(i)+'/lint.json'])
 assert mr['sha256']==a['source_sha256'] and mr['target']==a['node'] and mr['checker_pin']==m['checker'] and mr['verdict']=='accepted' and mr['axioms_ok']
 assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log'] and all(v[k]==z for k,z in l.items()) and set(mr['axioms'])<={'propext','Classical.choice','Quot.sound'}
for p,h in m['wrapper_pins'].items():add('WRAPPER-AUDIT/'+p.rsplit('/',1)[1],new/p,h)
add(c['file'],new/c['path'],c['sha256']);assert (new/c['copy']).read_bytes()==payload[c['file']] and len(payload[c['file']])==243949
print('EXACT_ZH5_MISSING_SCOPE',c['target'],c['sha256'],flush=True)
print('EXACT_ANCESTORS',*[a['sha'] for a in m['ordered_ancestors']],flush=True)
if plan:sys.exit(0)
for p,ref in [(old,m['previous_ref']),(new,m['source_ref'])]:
 assert subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()==ref
 assert not subprocess.check_output(['git','-C',str(p),'status','--porcelain'],text=True).strip()
assert not dst.exists();dst.mkdir()
payload['PILOT-SCOPE.json']=raw;payload['cases.json']=(json.dumps(m['cases'],indent=2)+'\n').encode()
for rel,b in payload.items():
 p=dst/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
(dst/'SHA256SUMS').write_text(''.join(H(b)+'  '+rel+'\n' for rel,b in sorted(payload.items())))
print('EXACT_STAGE',len(payload),'files')
