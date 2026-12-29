#!/usr/bin/env python3
"""Stage exact fifth representative five gates after full fourth transition. No Lean/SAT."""
import pathlib,json,sys,hashlib,subprocess
argv=sys.argv[1:]; plan=argv[0]=='--plan'
if plan:argv=argv[1:]
assert len(argv)==4
scopePath,old,new,dst=map(pathlib.Path,argv)
H=lambda b:hashlib.sha256(b).hexdigest()
raw=scopePath.read_bytes();assert H(raw)=='e60c330c3ac06cc35785634a0e2a71b0fb7ea804c52a4d2bd3c0356823eb97e2'
m=json.loads(raw);assert m['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
ks=["u19_eighth_packet1","u19_eighth_packet2","u19_eighth_packet3","u19_eighth_packet4","u19_eighth_packet5","u19_eighth_packet6","u19_eighth_packet7","u19_eighth_packet8","u19_eighth_packet9"];assert m['selector']==ks and list(m['cases'])==ks
for i,k in enumerate(ks):
 c=m['cases'][k];assert c['subgoals']==0 and c['file']=='proofs/'+c['target']+'.lean'
 allanc=[a['path'] for a in m['ordered_ancestors'][:12]]+[x['file'] for x in m['sixth_mid2']['raw'].values()]+[x['file'] for x in m['previous_actual']['raw'].values()]+[x['file'] for x in m['eighth_root8']['raw'].values()]+[m['cases'][x]['file'] for x in ks[:i]]
 assert c['inputs']==[a for a in allanc if c['target'].startswith(a[11:-5]+'.H')]
 assert c['requires']==[x for x in ks[:i] if m['cases'][x]['file'] in c['inputs']]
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
f5=m['fifth_seal'];add('EXACT-FULL-FIFTH-TRANSITION-AUDIT.json',new/f5['path'],f5['sha256']);a5=json.loads(payload['EXACT-FULL-FIFTH-TRANSITION-AUDIT.json'])
assert a5['actual'] and a5['all40RawBytesReadback'] and a5['transition']==[4862,5412] and a5['rows']==550 and a5['hints']==15953 and a5['outputRows']==3666 and a5['missing']==[]
assert a5['actualGenuineRoots']==10 and a5['actualPackets']==9 and a5['actualMaps']==4
for k,r in f5['raw'].items():
 add('FIFTH-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['FIFTH-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
mid2=m['sixth_mid2'];add('EXACT-MID2-ACTUAL-AUDIT.json',new/mid2['path'],mid2['sha256']);a6=json.loads(payload['EXACT-MID2-ACTUAL-AUDIT.json'])
assert a6['actual'] and a6['all20RawBytesReadback'] and len(a6['accepted'])==2
for k,r in mid2['raw'].items():
 add(r['file'],new/'sixth-5412-5986'/r['file'],r['sourceSHA'])
 add('SIXTH-MID-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['SIXTH-MID-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
rep=m['sixth_rep'];add('EXACT-REP5-ACTUAL-AUDIT.json',new/rep['path'],rep['sha256']);ar=json.loads(payload['EXACT-REP5-ACTUAL-AUDIT.json'])
assert ar['actual'] and ar['all50RawBytesReadback'] and len(ar['accepted'])==5
for k,r in rep['raw'].items():
 add(r['file'],new/'sixth-5412-5986/representative'/r['file'],r['sourceSHA'])
 add('SIXTH-REP-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['SIXTH-REP-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
root6=m['sixth_root6'];add('EXACT-ROOT6-ACTUAL-AUDIT.json',new/root6['path'],root6['sha256']);ar=json.loads(payload['EXACT-ROOT6-ACTUAL-AUDIT.json'])
assert ar['actual'] and ar['all60RawBytesReadback'] and len(ar['accepted'])==6
for k,r in root6['raw'].items():
 add(r['file'],new/'sixth-5412-5986/complete'/r['file'],r['sourceSHA'])
 add('SIXTH-ROOT6-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['SIXTH-ROOT6-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
pkt=m['sixth_packet9'];add('EXACT-ALL9-PACKETS-ACTUAL-AUDIT.json',new/pkt['path'],pkt['sha256']);ap=json.loads(payload['EXACT-ALL9-PACKETS-ACTUAL-AUDIT.json'])
assert ap['actual'] and ap['all80RawBytesReadback'] and len(ap['accepted'])==8 and ap['missing']==[]
for k,r in pkt['raw'].items():
 add(r['file'],new/'sixth-5412-5986/complete'/r['file'],r['sourceSHA'])
 add('SIXTH-PACKET8-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['SIXTH-PACKET8-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
f6=m['sixth_seal'];add('EXACT-FULL-SIXTH-TRANSITION-AUDIT.json',new/f6['path'],f6['sha256']);z=json.loads(payload['EXACT-FULL-SIXTH-TRANSITION-AUDIT.json'])
assert z['actual'] and z['all40RawBytesReadback'] and z['transition']==[5412,5986] and z['rows']==574 and z['hints']==15953 and z['outputRows']==3744 and z['missing']==[]
assert z['actualGenuineRoots']==12 and z['actualPackets']==9 and z['actualMaps']==4
for k,r in f6['raw'].items():
 add('SIXTH-MAP-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['SIXTH-MAP-RAW/'+k+'.json'])
 assert v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
pr=m['previous_actual'];add('ACTUAL-PREV-GROUP.json',new/pr['path'],pr['sha256']);ar=json.loads(payload['ACTUAL-PREV-GROUP.json']);assert ar['accepted']==1 and ar['raw']==pr['raw'] and ar['all_guard']
for k,r in pr['raw'].items():
 add(r['file'],new/pr['sourceDir']/r['file'],r['sourceSHA'])
 add('PREV-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['PREV-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
pr=m['eighth_root8'];add('ACTUAL-EIGHTH-ROOT8.json',new/pr['path'],pr['sha256']);ar=json.loads(payload['ACTUAL-EIGHTH-ROOT8.json']);assert ar['accepted']==8 and ar['raw']==pr['raw'] and ar['all_guard']
for k,r in pr['raw'].items():
 add(r['file'],new/pr['sourceDir']/r['file'],r['sourceSHA'])
 add('EIGHTH-ROOT8-RAW/'+k+'.json',new/r['path'],r['sha256']);v=json.loads(payload['EIGHTH-ROOT8-RAW/'+k+'.json'])
 assert v['sourceSHA']==r['sourceSHA'] and v['hashes']['verdict.json']==r['verdictSHA'] and v['guard'] and all(H(x.encode())==v['hashes'][f] for f,x in v['raw'].items()) and json.loads(v['raw']['verdict.json'])['verdict']=='accepted'
for k in ks:
 c=m['cases'][k];add(c['file'],new/'eighth-gather-6520-7101'/c['file'],c['sha256'])
seal=m['prior_second_seal'];add('EXACT-FULL-SECOND-TRANSITION-AUDIT.json',old/seal['path'],seal['sha256'])
a=json.loads(payload['EXACT-FULL-SECOND-TRANSITION-AUDIT.json'])
assert a['transition']==seal['transition']==[2176,2826] and a['checker']==m['checker'] and a['rows']==650 and a['hints']==15986 and a['outputRows']==3501 and len(a['actual_maps'])==4
assert all(len(v['ordered_ancestors'])==16 for v in a['actual_maps'])
assert [list(x) for x in a['actual_maps'][0]['ordered_ancestors'][:13]]==[[p.rsplit('/',1)[1],h] for p,h in [(v['path'],v['sha']) for v in m['ordered_ancestors']]]
for k in ks:
 c=m['cases'][k];print('EXACT_EIGHTH_GATHER_SCOPE',k,c['target'],c['sha256'],flush=True)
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
