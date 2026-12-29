#!/usr/bin/env python3
"""Source-only stage exact one genuine U19 midpoint4251 gate, no Lean/SAT."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:]; plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes();assert H(raw)=='a78a86dc520441d59b0e1bf1a098127fd92bb0ff207eaa624afbfbd9e737a01b'
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
k='u19_mid4251_root';assert m['selector']==[k] and list(m['cases'])==[k]
c=m['cases'][k];assert c['requires']==[] and c['subgoals']==2 and len(c['inputs'])==13
assert c['file']=='reductions/'+c['target']+'.R1.lean'
assert c['inputs']==[a['path'] for a in m['ordered_ancestors']]
payload={}
def add(rel,path,h):
 b=path.read_bytes();assert H(b)==h,(rel,h,H(b));payload[rel]=b
for a in m['ordered_ancestors']:add(a['path'],old/a['path'],a['sha'])
for name,h in m['tools'].items():add(name,old/name,h)
add(c['file'],new/c['file'],c['sha256'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
assert m['sourceSHA']==c['sha256']
print('EXACT_SINGLE_SCOPE',k,c['target'],c['sha256'],flush=True)
print('EXACT_ANCESTORS',*[v['sha'] for v in m['ordered_ancestors']],flush=True)
if plan:sys.exit(0)
# Git checkout roots are distinct immutable source pins.
for path,ref in [(old,m['previous_ref']),(new,m['source_ref'])]:
 assert subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()==ref
 assert not subprocess.check_output(['git','-C',str(path),'status','--porcelain'],text=True).strip()
assert not dst.exists();dst.mkdir()
payload['PILOT-SCOPE.json']=raw;payload['cases.json']=(json.dumps(m['cases'],indent=2)+'\n').encode()
for rel,b in payload.items():
 p=dst/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
(dst/'SHA256SUMS').write_text(''.join(H(b)+'  '+rel+'\n' for rel,b in sorted(payload.items())))
print('EXACT_STAGE',len(payload),'files')
