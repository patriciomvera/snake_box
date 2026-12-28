import json,hashlib,pathlib,urllib.request,re
from pathlib import Path
parent=json.load(open('activation-plan.json'));ref='407ba737bc10b478d1bd1271ab196539ac1f037d';prefix='checkpoints/q7-derived/triplea-free-receiver/H3H1-bounded/';claimsref='6c87b00b5d457f763ff7b7f42a2bcfeb4c6415e1';claimspath='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/LOCAL_CLAIMS.json'
raw=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+claimsref+'/'+claimspath,timeout=90).read();cl=json.loads(raw);reserved=[x['target']if isinstance(x,dict)else x for x in cl['local_active_or_reserved']]
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
p={k:parent[k]for k in ['checker','fc','lean','root']};p.update(schema='q7-triplea-H3H1-bounded-hf15-v1',source_ref=ref,manifest_ref=ref,claims_ref=claimsref,claims_path=claimspath,claims_sha256=sha(raw),excluded_accepted=cl['accepted'],excluded_reserved=reserved,dependency_policy='Cross-shard ancestor source kernel compiled by unchanged checker; all exact separate receipts required for whole parent.',thread_transport_policy=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy'])
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'];pins={f:parent['pins'][f]for f in tools};cases={};shards={};groups={}
for k,cuts in [('0131',[7]),('0133',[7]),('0140',[9]),('0141',[7]),('0145',[9]),('0156',[17])]:
 a=json.load(open('sole'+k+'-bounded.json'));g='tripa_'+k; c0=parent['cases'][g];assert a['complete'] and c0['target'] not in set(cl['accepted'])|set(reserved);pins.update({f:parent['pins'][f]for f in c0['inputs']});keys=[]
 for i,x in enumerate(a['nodes']):
  t=x['target'];key='repair_%s_%02d_00'%(k,i);keys.append(key);isred=x['kind']=='reduction';f='reductions/'+t+'.R1.lean' if isred else 'proofs/'+t+'.lean';b=(Path('sole'+k+'-bounded')/f).read_bytes();assert sha(b)==x['sha256']
  inputs=list(c0['inputs']);other=t;extra=[]
  while other!=c0['target']:
   other=other.rsplit('.R1.H',1)[0];extra.append('reductions/'+other+'.R1.lean')
  inputs+=list(reversed(extra));assert all(f0 in pins for f0 in inputs)
  pins[f]={'ref':ref,'path':prefix+'sole'+k+'-bounded/'+f,'sha256':sha(b),'bytes':len(b),'git_blob':blob(b)}
  cases[key]={'target':t,'file':f,'sha256':sha(b),'subgoals':2 if isred else 0,'inputs':inputs,'live_steps':x.get('steps',0),'group':g}
 off=0;groups[g]=keys
 for i,n in enumerate(cuts):
  shards[k+'_'+str(i)]=keys[off:off+n];off+=n
 assert off==len(keys)
a=json.load(open('H3-offer-audit.json'));g='tripa_0150';groups[g]=a['original_groups'][g];p['offer_ref']=a['source_ref'];p['release_manifest_path']=a['manifest_path'];p['release_manifest_sha256']=a['manifest_sha256']
for k in groups[g]:
 c=a['cases'][k];cases[k]=c
 for f in [c['file'],*c['inputs']]:pins[f]=a['pins'][f]
assert cases[groups[g][0]]['target'] not in set(cl['accepted'])|set(reserved)
flat=sum(groups.values(),[]);shards={f'packed_{i//4:02d}':flat[i:i+4]for i in range(0,len(flat),4)};assert len(shards)==15 and len(flat)==60
p.update(cases=cases,pins=pins,shards=shards,original_groups=groups,proposed_exclusive_not_dispatched=['tripa_0131','tripa_0133','tripa_0140','tripa_0141','tripa_0145','tripa_0150','tripa_0156'],hard_job_seconds=3600)
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-H3H1-plan.json').write_bytes(b);ph=sha(b)
s=Path('run-triplea-hf0007-bounded.sh').read_text();old=json.load(open('hf-0007-bounded-plan.json'));s=s.replace('9f2cd239c33252e9596c60b6d512383d6b656270c94a33078226731511258347',ph).replace('q7-triplea-sole0007-bounded-hf2-v1',p['schema']).replace('797d88b57f04a495ecf16553a2391545fbf085e8',ref).replace(repr(old['shards']),repr(p['shards'])).replace('len(C)==7','len(C)==60').replace("=={'tripa_0007'}","=={'tripa_0131','tripa_0133','tripa_0140','tripa_0141','tripa_0145','tripa_0150','tripa_0156'}").replace("==3 and sum(c['subgoals']==0 for c in C.values())==4","==26 and sum(c['subgoals']==0 for c in C.values())==34").replace("len({c['target']for c in C.values()})==7","len({c['target']for c in C.values()})==60")
s=s.replace("P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/sole0007-bounded/sole0007-bounded/'+f","P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/H3H1-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f").replace('<=21813','<=21813')
s=s.replace("t.startswith(p['root']+'.R1.H1')","t.startswith(p['root']+'.R1.H3.R1.H1')")
s=s.replace("assert set(ks)==set(flat) and sorted(map(len,G.values()))==[3,4]","assert set(ks)=={k for k in flat if C[k]['group']==g}\nassert sorted(map(len,G.values()))==[4]*15")
s=s.replace("{p['cases']['repair_0007_00_00']['target']}","{p['cases'][p['original_groups'][g][0]]['target'] for g in p['original_groups']}")
s=s.replace("c['subgoals'] in [0,2]","c['subgoals'] in [0,2,3]").replace("c['subgoals']==2 or 0<c['live_steps']<=21813","c['subgoals']>0 or 0<c['live_steps']<=23562").replace("byfile[f0]['subgoals']==2","byfile[f0]['subgoals']>0")
s=s.replace("P[f]['ref']==p['source_ref'] and P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/H3H1-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f","P[f]['ref']==(p['offer_ref'] if c['group']=='tripa_0150' else p['source_ref']) and P[f]['path']==('checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_0150/'+f if c['group']=='tripa_0150' else 'checkpoints/q7-derived/triplea-free-receiver/H3H1-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f)")
s=s.replace("x['ref'] in [p['source_ref'],'ce3ff5203e434a367434d454fb5754b40052d649']","x['ref'] in [p['source_ref'],p['offer_ref']]")
s=s.replace("r'theorem\\s+main\\s*:\\s*H1\\s*→\\s*H2\\s*→\\s*'.encode()+re.escape(target)+rb'\\s*:='","(r'theorem\\s+main\\s*:\\s*'+''.join(r'H'+str(i)+r'\\s*→\\s*' for i in range(1,c['subgoals']+1))).encode()+re.escape(target)+rb'\\s*:='").replace("len(re.findall(rb'^def H[12] : Prop :=',body,re.M))==2","len(re.findall(rb'^def H[1-4] : Prop :=',body,re.M))==c['subgoals']")
Path('run-triplea-hf-H3H1.sh').write_text(s);print(ph,sha(s.encode()),p['shards'])
