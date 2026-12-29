#!/usr/bin/env python3
"""Stage exact fourth midpoint4862 root after full third closure. No Lean/SAT."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:]; plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes();assert H(raw)=='270890d77c4b86c4761c05a8de4b76045c1cc6b88475296b118bed9273249c44'
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
ks=["u19_mid4862_root"];assert m['selector']==ks and list(m['cases'])==ks
c=m['cases'][ks[0]];assert c['requires']==[] and c['subgoals']==2 and len(c['inputs'])==14
assert c['file']=='reductions/'+c['target']+'.R1.lean'
assert c['inputs']==[a['path'] for a in m['ordered_ancestors']]+[m['midpoint_seal']['file']]
payload={}
def add(rel,path,h):
 b=path.read_bytes();assert H(b)==h,(rel,h,H(b));payload[rel]=b
for a in m['ordered_ancestors']:add(a['path'],old/a['path'],a['sha'])
for name,h in m['tools'].items():add(name,old/name,h)
mid=m['midpoint_seal'];add(mid['file'],new/mid['file'],mid['sourceSHA'])
add('ACTUAL-MID4251-AUDIT.json',new/mid['path'],mid['sha256'])
a0=json.loads(payload['ACTUAL-MID4251-AUDIT.json']);assert a0['actual'] and a0['guard'] and a0['hashes']['verdict.json']==mid['verdictSHA'] and a0['scope']['sourceSHA']==mid['sourceSHA'] and a0['proposedOrderedCount']==13
for name,dig in mid['rawHashes'].items():add('MID-RAW/'+name,new/mid['rawDir']/name,dig)
v=json.loads(payload['MID-RAW/verdict.json']);assert v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
t=m['third_seal'];add('EXACT-FULL-THIRD-TRANSITION-AUDIT.json',new/t['path'],t['sha256'])
a3=json.loads(payload['EXACT-FULL-THIRD-TRANSITION-AUDIT.json']);assert a3['actual'] and a3['all40RawBytesReadback'] and a3['transition']==[2826,4251] and a3['rows']==1425 and a3['hints']==15984 and a3['outputRows']==3486 and a3['missing']==[]
assert a3['actualGenuineRoots']==12 and a3['actualPackets']==10 and a3['actualMaps']==4
for k,r in t['raw'].items():
 add('THIRD-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['THIRD-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items())
 assert json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k in ks:
 c=m['cases'][k];add(c['file'],new/'fourth-mid4862'/c['file'],c['sha256'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
for k in ks:
 c=m['cases'][k];print('EXACT_FOURTH_MIDPOINT_SCOPE',k,c['target'],c['sha256'],flush=True)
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
