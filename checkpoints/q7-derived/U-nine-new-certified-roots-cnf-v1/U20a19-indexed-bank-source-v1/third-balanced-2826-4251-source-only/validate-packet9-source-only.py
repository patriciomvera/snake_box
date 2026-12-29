#!/usr/bin/env python3
"""DORMANT nine exact packet static validation ONLY. No write or checker execution."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:]; assert argv[0]=='--source-only-plan';argv=argv[1:];plan=True
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes()
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
ks=["u19_third_packet2","u19_third_packet3","u19_third_packet4","u19_third_packet5","u19_third_packet6","u19_third_packet7","u19_third_packet8","u19_third_packet9","u19_third_packet10"];assert m['selector']==ks and list(m['cases'])==ks
assert m['root7_seal'] is None and m['root7_run']==52454632626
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
for k,c in m['root7_cases'].items():add(c['file'],new/'representative'/c['file'],c['sha256'])
for k in ks:
 c=m['cases'][k];add(c['file'],new/'representative'/c['file'],c['sha256'])
 assert all(x in payload for x in c['inputs'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
for k in ks:
 c=m['cases'][k];print('EXACT_HELD_PACKET_SCOPE',k,c['target'],c['sha256'],flush=True)
print('EXACT_ANCESTORS',*[v['sha'] for v in m['ordered_ancestors']],flush=True)
print('SOURCE_ONLY_PLAN_PASS: NO RUNTIME, ROOT7 VERIFIED RECEIPTS REQUIRED')
