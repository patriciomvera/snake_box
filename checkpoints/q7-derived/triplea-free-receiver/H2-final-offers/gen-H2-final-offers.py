from pathlib import Path
import json,hashlib,re
a=json.load(open('H2-offer-audit.json'));A=json.load(open('activation-plan.json'));old=json.load(open('hf-H2H1H2-plan.json'));sha=lambda b:hashlib.sha256(b).hexdigest()
p={k:old[k]for k in ['checker','fc','lean','root','source_ref','manifest_path','manifest_sha256','manifest_ref','claims_ref','claims_path','claims_sha256','excluded_accepted','excluded_reserved','thread_transport_policy','hard_job_seconds','excluded_0119_reason']};p.update(schema='q7-triplea-H2-final-offers-hf6-v1',cases={},pins={f:x for f,x in A['pins'].items()if '/'not in f},shards={},original_groups={},proposed_exclusive_not_dispatched=['tripa_0083','tripa_0099','tripa_0116'])
for k in ['0083','0099','0116']:
 g='tripa_'+k;ks=a['original_groups'][g];assert len(ks)==5;p['original_groups'][g]=ks;p['shards'][k+'_0']=ks[:3];p['shards'][k+'_1']=ks[3:]
 for key in ks:
  c=a['cases'][key];p['cases'][key]=c
  for f in [c['file'],*c['inputs']]:p['pins'][f]=a['pins'][f]
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-H2-final-offers-plan.json').write_bytes(b);ph=sha(b)
s=Path('run-triplea-hf-H2H1H2.sh').read_text();a0=s.index("<<'PY'\n")+len("<<'PY'\n");z=s.index('\nPY\n',a0);q=s[a0:z]
q=q.replace('d185881b4849400a7f1f30ed099de89338d05fe76b909bd549ee30b8c955fd40',ph).replace('q7-triplea-H2H1H2-coherent-hf7-v1',p['schema']).replace(repr(old['shards']),repr(p['shards'])).replace('len(C)==22','len(C)==15').replace("=={'tripa_0070','tripa_0071','tripa_0073','tripa_0076'}","=={'tripa_0083','tripa_0099','tripa_0116'}").replace("sum(c['subgoals']>0 for c in C.values())==6 and sum(c['subgoals']==0 for c in C.values())==16","sum(c['subgoals']>0 for c in C.values())==3 and sum(c['subgoals']==0 for c in C.values())==12").replace("len({c['target']for c in C.values()})==22","len({c['target']for c in C.values()})==15").replace("==[2,2,3,3,4,4,4]","==[2,2,2,3,3,3]")
q=q.replace("P[f]['ref']==(p['source_ref_0076'] if c['group']=='tripa_0076' else p['source_ref']) and P[f]['path']==('checkpoints/q7-derived/triplea-free-receiver/H2H1H2-bounded/sole0076-bounded/'+f if c['group']=='tripa_0076' else 'checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_'+c['group'].split('_')[1]+'/'+f)","P[f]['ref']==p['source_ref'] and P[f]['path']=='checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_'+c['group'].split('_')[1]+'/'+f")
q=q.replace("x['ref'] in [p['source_ref'],p['source_ref_0076']]","x['ref']==p['source_ref']")
q=q.replace(" or (x['ref']=='19fed8e07c4b29e0bab9f01657132ae9f1bff44d' and x['sha256']==p['accepted_0076_root']['source_sha256'] and x['path'].endswith('/'+f))","")
q=q.replace("({C[p['original_groups'][g][0]]['target'] for g in ['tripa_0070','tripa_0071','tripa_0073']} | {C[p['original_groups']['tripa_0076'][0]]['target'].rsplit('.R1.H',1)[0]})","{C[p['original_groups'][g][0]]['target'] for g in p['original_groups']}")
q=q.replace("['tripa_0070','tripa_0071','tripa_0073']","['tripa_0083','tripa_0099','tripa_0116']")
s=s[:a0]+q+s[z:];Path('run-triplea-hf-H2-final-offers.sh').write_text(s);print(ph,sha(s.encode()),p['shards'])
