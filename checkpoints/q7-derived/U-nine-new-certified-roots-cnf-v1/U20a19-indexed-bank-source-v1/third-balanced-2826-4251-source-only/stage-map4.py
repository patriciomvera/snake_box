#!/usr/bin/env python3
"""Stage four exact final-index maps after all ten actual chronological packets."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:];plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes();assert H(raw)=='79e8ee0aca66b4e01c543353363e244d1c1256bcafa640b09cc2ee52a15572a5'
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
ks=["u19_third_map1","u19_third_map2","u19_third_map3","u19_third_map4"];assert m['selector']==ks and list(m['cases'])==ks
assert m['root7_seal'] is not None and m['root7_run']==52454632626
assert sorted(x for xs in m['groups'].values() for x in xs)==sorted(ks)
assert all(c['subgoals']==0 and not c['requires'] and c['file']=='proofs/'+c['target']+'.lean' for c in m['cases'].values())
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
rep=m['rep_seal'];add('ACTUAL-REPRESENTATIVE5-AUDIT.json',new/rep['path'],rep['sha256'])
audit=json.loads(payload['ACTUAL-REPRESENTATIVE5-AUDIT.json']);assert audit['actual'] and audit['all50RawBytesReadback'] and set(audit['accepted'])==set(m['accepted_rep'])
for k,r in rep['raw'].items():
 add('REP-RAW/'+k+'.json',new/r['path'],r['sha256'])
 v=json.loads(payload['REP-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['accepted_rep'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items())
 assert json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for c in m['accepted_rep'].values():
 if c['file'].startswith('reductions/'):add(c['file'],new/'representative'/c['file'],c['sha256'])
r7=m['root7_seal'];add('ACTUAL-ROOT7-AUDIT.json',new/r7['path'],r7['sha256']);a7=json.loads(payload['ACTUAL-ROOT7-AUDIT.json']);assert a7['actual'] and a7['all70RawBytesReadback'] and set(a7['accepted'])==set(m['root7_cases'])
for k,r in r7['raw'].items():
 add('ROOT7-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['ROOT7-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['root7_cases'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items())
 assert json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k,c in m['root7_cases'].items():add(c['file'],new/'representative'/c['file'],c['sha256'])
p10=m['packet10_seal'];add('ACTUAL-FULL10-PACKETS-AUDIT.json',new/p10['path'],p10['sha256']);a10=json.loads(payload['ACTUAL-FULL10-PACKETS-AUDIT.json'])
assert a10['actual'] and a10['all90RawBytesReadback'] and a10['transition']==[2826,4251] and a10['rows']==1425 and a10['hints']==15984 and a10['outputRows']==3486
assert set(a10['actualPackets'])==set(m['packet9_cases'])|{'u19_third_packet1'}
assert a10['actualPackets']['u19_third_packet1']['sourceSHA']==m['accepted_rep']['u19_third_packet1']['sha256']
for k,r in p10['raw'].items():
 add('PACKET9-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['PACKET9-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['packet9_cases'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items())
 assert json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k in ks:
 c=m['cases'][k];add(c['file'],new/'representative'/c['file'],c['sha256'])
 assert all(x in payload for x in c['inputs'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
for k in ks:
 c=m['cases'][k];print('EXACT_FINAL_MAP_SCOPE',k,c['target'],c['sha256'],flush=True)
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

