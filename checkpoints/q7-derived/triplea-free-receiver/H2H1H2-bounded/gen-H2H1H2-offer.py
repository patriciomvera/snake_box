from pathlib import Path
import json,hashlib,re
a=json.load(open('H2-offer-audit.json'));A=json.load(open('activation-plan.json'));r=json.load(open('sole0076-bounded-repair.json'));assert r['complete'];ref=a['source_ref'];ref76='3e5b3bc399b6c58e064542098a3a98cfc3f8d4df';prev=json.load(open('next0076-activation-plan.json'))
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
p={k:A[k]for k in ['checker','fc','lean','root']};p.update({k:a[k]for k in ['source_ref','manifest_path','manifest_sha256','claims_ref','claims_path','claims_sha256','excluded_accepted','excluded_reserved']});p.update(schema='q7-triplea-H2H1H2-coherent-hf7-v1',manifest_ref=ref,source_ref_0076=ref76,cases={},pins={f:x for f,x in A['pins'].items()if '/'not in f},shards={},original_groups={},thread_transport_policy=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy'],hard_job_seconds=3600,accepted_0076_root=r['accepted_root_receipt'],proposed_exclusive_not_dispatched=['tripa_0070','tripa_0071','tripa_0073','tripa_0076'],excluded_0119_reason=a['excluded_0119_reason'])
for g,cuts in [('tripa_0070',[3,2]),('tripa_0071',[4]),('tripa_0073',[3,2])]:
 ks=a['original_groups'][g];p['original_groups'][g]=ks
 for k in ks:
  c=a['cases'][k];p['cases'][k]=c
  for f in [c['file'],*c['inputs']]:p['pins'][f]=a['pins'][f]
 off=0
 for i,n in enumerate(cuts):p['shards'][g[-4:]+'_'+str(i)]=ks[off:off+n];off+=n
 assert off==len(ks)
g='tripa_0076';orig=A['cases'][g];root=orig['target'];rf='reductions/'+root+'.R1.lean';p['pins'].update({f:A['pins'][f]for f in orig['inputs']});p['pins'][rf]=prev['pins'][rf];assert p['pins'][rf]['sha256']==r['accepted_root']['sha256']==r['accepted_root_receipt']['source_sha256'];ks=[]
for i,n in enumerate(r['nodes']):
 t=n['target'];k=f'repair_0076_{i:02d}_00';ks.append(k);red=n['kind']=='reduction';f='reductions/'+t+'.R1.lean'if red else 'proofs/'+t+'.lean';b=(Path('sole0076-bounded')/f).read_bytes();assert sha(b)==n['sha256']
 inputs=list(orig['inputs']);other=t;extra=[]
 while other!=root:
  other=other.rsplit('.R1.H',1)[0];extra.append('reductions/'+other+'.R1.lean')
 inputs+=list(reversed(extra));assert all(f0 in p['pins']for f0 in inputs)
 p['pins'][f]={'ref':ref76,'path':'checkpoints/q7-derived/triplea-free-receiver/H2H1H2-bounded/sole0076-bounded/'+f,'bytes':len(b),'sha256':sha(b),'git_blob':blob(b)};p['cases'][k]={'target':t,'file':f,'sha256':sha(b),'subgoals':2 if red else 0,'inputs':inputs,'live_steps':n.get('steps',0),'group':g}
p['original_groups'][g]=ks;p['shards']['0076_0']=ks[:4];p['shards']['0076_1']=ks[4:]
assert len(p['cases'])==22 and sorted(map(len,p['shards'].values()))==[2,2,3,3,4,4,4]
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-H2H1H2-plan.json').write_bytes(b);ph=sha(b)
s=Path('run-triplea-hf-H1H1H4.sh').read_text();a0=s.index("<<'PY'\n")+len("<<'PY'\n");z=s.index('\nPY\n',a0);q=s[a0:z]
q=q.replace('8fd0c338f6492f2c45bfb3ca78bc3e185cd8ef30cd5d436f1a65fdca51980cb4',ph).replace('q7-triplea-H1H1H4-bounded-hf6-v1',p['schema']).replace('c2d247686f136d824494057f3d09303aa8da512d',ref)
old=json.load(open('hf-H1H1H4-plan.json'));q=q.replace(repr(old['shards']),repr(p['shards'])).replace('len(C)==18','len(C)==22').replace("=={'tripa_0036','tripa_0042'}","=={'tripa_0070','tripa_0071','tripa_0073','tripa_0076'}").replace("sum(c['subgoals']==2 for c in C.values())==8 and sum(c['subgoals']==0 for c in C.values())==10","sum(c['subgoals']>0 for c in C.values())==6 and sum(c['subgoals']==0 for c in C.values())==16").replace("len({c['target']for c in C.values()})==18","len({c['target']for c in C.values()})==22").replace("t.startswith(p['root']+'.R1.H1') and c['subgoals'] in [0,2]","t.startswith(p['root']+'.R1.H2') and c['subgoals'] in [0,2,3,4]")
q=q.replace("assert P[f]['ref']==p['source_ref'] and P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/H1H1H4-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f","assert P[f]['ref']==(p['source_ref_0076'] if c['group']=='tripa_0076' else p['source_ref']) and P[f]['path']==('checkpoints/q7-derived/triplea-free-receiver/H2H1H2-bounded/sole0076-bounded/'+f if c['group']=='tripa_0076' else 'checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_'+c['group'].split('_')[1]+'/'+f)")
q=q.replace("c['subgoals']==2 or 0<c['live_steps']<=21000","c['subgoals']>0 or 0<c['live_steps']<=23562").replace("byfile[f0]['subgoals']==2","byfile[f0]['subgoals']>0")
q=q.replace("x['ref'] in [p['source_ref'],'ce3ff5203e434a367434d454fb5754b40052d649']","x['ref'] in [p['source_ref'],p['source_ref_0076']]")
needle=" or (x['ref']=='ce3ff5203e434a367434d454fb5754b40052d649' and x['path'].startswith('checkpoints/q7-derived/triplea-free-receiver/h4-heavy/source/') and x['path'].endswith('/'+f) and re.fullmatch('[0-9a-f]{40}',x['git_blob']))";assert needle in q;q=q.replace(needle," or (x['ref']=='19fed8e07c4b29e0bab9f01657132ae9f1bff44d' and x['sha256']==p['accepted_0076_root']['source_sha256'] and x['path'].endswith('/'+f))")
q=q.replace("assert sorted(map(len,G.values()))==[3,3,3,3,3,3]","assert sorted(map(len,G.values()))==[2,2,3,3,4,4,4]").replace("{p['cases']['repair_0036_00_00']['target'],p['cases']['repair_0042_00_00']['target']}","{C[p['original_groups'][g][0]]['target'] for g in ['tripa_0070','tripa_0071','tripa_0073']}")
q=q.replace("assert not {C[p['original_groups'][g][0]]['target'] for g in ['tripa_0070','tripa_0071','tripa_0073']} &(reserved|set(claims['accepted']))","assert not ({C[p['original_groups'][g][0]]['target'] for g in ['tripa_0070','tripa_0071','tripa_0073']} | {C[p['original_groups']['tripa_0076'][0]]['target'].rsplit('.R1.H',1)[0]}) &(reserved|set(claims['accepted']))")
oldpat="assert re.search(r'theorem\\s+main\\s*:\\s*H1\\s*→\\s*H2\\s*→\\s*'.encode()+re.escape(target)+rb'\\s*:=',body)\n  assert len(re.findall(rb'^def H[12] : Prop :=',body,re.M))==2"
newpat="assert re.search((r'theorem\\s+main\\s*:\\s*'+''.join(r'H'+str(i)+r'\\s*→\\s*' for i in range(1,c['subgoals']+1))).encode()+re.escape(target)+rb'\\s*:=',body)\n  assert len(re.findall(rb'^def H[1-4] : Prop :=',body,re.M))==c['subgoals']"
assert oldpat in q;q=q.replace(oldpat,newpat)
# Exact release manifest bytes are staged; only offered three are used. 0076 separate accepted-root-preserving package.
needle="tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}"
meta="""mf=pkg/'release-manifest.json';subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['manifest_ref']+'/'+p['manifest_path'],'-o',str(mf)],check=True);assert sha(mf.read_bytes())==p['manifest_sha256'];m=json.loads(mf.read_bytes());assert m['status']=='AVAILABLE_FOR_KAI' and m['checker_pin']==p['checker']
for x in m['packages']:
 g=x['leaf_id']
 if g in ['tripa_0070','tripa_0071','tripa_0073']:
  ks=p['original_groups'][g];assert C[ks[0]]['target']==x['parent_target'];assert [(P[C[k]['file']]['path'],C[k]['sha256'])for k in ks]==[(z['path'],z['sha256'])for z in [x['reduction'],*x['proofs']]]
"""
q=q.replace(needle,meta+needle).replace("hashes['source-claims.json']=p['claims_sha256']","hashes['source-claims.json']=p['claims_sha256'];hashes['release-manifest.json']=p['manifest_sha256']")
# Bind split groups only to their actual selected subset.
s=s[:a0]+q+s[z:];Path('run-triplea-hf-H2H1H2.sh').write_text(s);print(ph,sha(s.encode()),p['shards'])
