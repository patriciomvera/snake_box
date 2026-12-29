#!/usr/bin/env python3
"""Stage exact fifth final maps after all nine actual packets. No Lean/SAT."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:]; plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes();assert H(raw)=='ed5fa03c836c332a45a0b3b63c4fbc05b0d0725e51a9511cc3338eebca3dec00'
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
ks=["u19_fifth_map1","u19_fifth_map2","u19_fifth_map3","u19_fifth_map4"];assert m['selector']==ks and list(m['cases'])==ks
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
t=m['third_seal'];add('EXACT-FULL-THIRD-TRANSITION-AUDIT.json',new/t['path'],t['sha256'])
a3=json.loads(payload['EXACT-FULL-THIRD-TRANSITION-AUDIT.json']);assert a3['actual'] and a3['all40RawBytesReadback'] and a3['transition']==[2826,4251] and a3['rows']==1425 and a3['hints']==15984 and a3['outputRows']==3486 and a3['missing']==[]
assert a3['actualGenuineRoots']==12 and a3['actualPackets']==10 and a3['actualMaps']==4
for k,r in t['raw'].items():
 add('THIRD-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['THIRD-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items())
 assert json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
b=m['mid4862_seal'];add(b['file'],new/'fourth-mid4862'/b['file'],b['sourceSHA']);add('ACTUAL-MID4862-AUDIT.json',new/b['path'],b['sha256']);a4=json.loads(payload['ACTUAL-MID4862-AUDIT.json'])
assert a4['actual'] and a4['all10RawBytesReadback'] and a4['accepted']['u19_mid4862_root']['sourceSHA']==b['sourceSHA']
add('MID4862-RAW.json',new/b['rawPath'],b['rawSHA']);v=json.loads(payload['MID4862-RAW.json'])
assert v['sourceSHA']==b['sourceSHA'] and v['hashes']['verdict.json']==b['verdictSHA'] and v['guard']
assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
f4=m['fourth_seal'];add('EXACT-FULL-FOURTH-TRANSITION-AUDIT.json',new/f4['path'],f4['sha256']);a4=json.loads(payload['EXACT-FULL-FOURTH-TRANSITION-AUDIT.json'])
assert a4['actual'] and a4['all40RawBytesReadback'] and a4['transition']==[4251,4862] and a4['rows']==611 and a4['hints']==15999 and a4['outputRows']==3579 and a4['missing']==[]
assert a4['actualGenuineRoots']==11 and a4['actualPackets']==9 and a4['actualMaps']==4
for k,r in f4['raw'].items():
 add('FOURTH-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['FOURTH-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
rep=m['rep_seal'];add('ACTUAL-REPRESENTATIVE5-AUDIT.json',new/rep['path'],rep['sha256'])
audit=json.loads(payload['ACTUAL-REPRESENTATIVE5-AUDIT.json']);assert audit['actual'] and audit['all50RawBytesReadback'] and set(audit['accepted'])==set(m['accepted_rep'])
for k,r in rep['raw'].items():
 add('REP-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['REP-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['accepted_rep'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for c in m['accepted_rep'].values():
 if c['file'].startswith('reductions/'):add(c['file'],new/'fifth-4862-5412/representative'/c['file'],c['sha256'])
r6=m['root6_seal'];add('ACTUAL-ROOT6-AUDIT.json',new/r6['path'],r6['sha256']);a6=json.loads(payload['ACTUAL-ROOT6-AUDIT.json']);assert a6['actual'] and a6['all60RawBytesReadback'] and set(a6['accepted'])==set(m['root6_cases'])
for k,r in r6['raw'].items():
 add('ROOT6-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['ROOT6-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['root6_cases'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k,c in m['root6_cases'].items():add(c['file'],new/'fifth-4862-5412/representative'/c['file'],c['sha256'])
p9=m['packet9_seal'];add('ACTUAL-FULL9-PACKETS-AUDIT.json',new/p9['path'],p9['sha256']);a9=json.loads(payload['ACTUAL-FULL9-PACKETS-AUDIT.json'])
assert a9['actual'] and a9['all80RawBytesReadback'] and a9['transition']==[4862,5412] and a9['rows']==550 and a9['hints']==15953 and a9['outputRows']==3666
assert set(a9['actualPackets'])==set(m['packet8_cases'])|{'u19_fifth_packet1'}
assert a9['actualPackets']['u19_fifth_packet1']['sourceSHA']==m['accepted_rep']['u19_fifth_packet1']['sha256']
for k,r in p9['raw'].items():
 add('PACKET8-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['PACKET8-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['sourceSHA']==m['packet8_cases'][k]['sha256'] and v['guard']
 assert all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k in ks:
 c=m['cases'][k];add(c['file'],new/'fifth-4862-5412/representative'/c['file'],c['sha256'])
 assert all(x in payload for x in c['inputs'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
for k in ks:
 c=m['cases'][k];print('EXACT_FIFTH_FINAL_MAP_SCOPE',k,c['target'],c['sha256'],flush=True)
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
