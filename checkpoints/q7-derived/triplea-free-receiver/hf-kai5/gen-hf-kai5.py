from pathlib import Path
import json,hashlib,urllib.request,concurrent.futures,re
A=json.load(open('activation-plan.json'));ref='73de6cabbb267f81a740c6e446e00caa5dab69ac';root='checkpoints/juanito-c5-c7/c7/tripleA/';manifest_path=root+'KAI_AVAILABLE_COLLECTIVE_MANIFEST.json';claims_path=root+'pending_unverified_v1/LOCAL_CLAIMS.json'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(path):return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=90).read()
mraw=get(manifest_path);m=json.loads(mraw);craw=get(claims_path);j=json.loads(craw);keys=['tripa_0005','tripa_0178','tripa_0154','tripa_0118','tripa_0226'];assert m['checker_pin']==A['checker'] and m['status']=='AVAILABLE_FOR_KAI' and m['package_count']==5 and [x['leaf_id']for x in m['packages']]==keys and j['available_for_kai_collective_packages']['leaf_ids']==keys
res=[x['target']if isinstance(x,dict)else x for x in j['local_active_or_reserved']];assert not set(keys)&set(j['excluded_kai_hf_priority8']['keys']);assert not set(x['parent_target']for x in m['packages'])&(set(j['accepted'])|set(res))
p={k:A[k]for k in ['checker','fc','lean','root']};p.update(schema='q7-triplea-kai5-collective-hf-v1',source_ref=ref,manifest_ref=ref,manifest_path=manifest_path,manifest_sha256=sha(mraw),claims_ref=ref,claims_path=claims_path,claims_sha256=sha(craw),excluded_accepted=j['accepted'],excluded_reserved=res,cases={},pins={f:x for f,x in A['pins'].items()if '/'not in f},shards={},original_groups={})
cache=Path('kai5-source-cache');cache.mkdir(exist_ok=True);(cache/'manifest.json').write_bytes(mraw);(cache/'claims.json').write_bytes(craw)
pending=[]
for x in m['packages']:
 k=x['leaf_id'];orig=A['cases'][k];t=x['parent_target'];assert t==orig['target'] and x['available_for_kai'] and not x['local_claimed']and x['guards_passed'] and len(x['proofs'])==3
 assert x['reduction']['target']==t+'.R1' and x['max_branch_steps']<=21813
 p['original_groups'][k]=[];p['shards'][k]=[]
 for f in orig['inputs']:p['pins'][f]=A['pins'][f]
 for idx,z in enumerate([x['reduction'],*x['proofs']]):
  target=t if idx==0 else t+'.R1.H'+str(idx);f=('reductions/'+t+'.R1.lean') if idx==0 else 'proofs/'+target+'.lean';assert z['path']==x['package_dir']+'/'+f
  k2=f'repair_{k[-4:]}_{idx:02}_00';p['shards'][k].append(k2);p['original_groups'][k].append(k2)
  inputs=list(orig['inputs'])+(['reductions/'+t+'.R1.lean']if idx else [])
  p['cases'][k2]=dict(target=target,file=f,sha256=z['sha256'],subgoals=3 if idx==0 else 0,inputs=inputs,live_steps=z.get('live_steps',0),group=k)
  pending.append((k2,z,f,idx))
def check(x):
 key,z,f,idx=x;b=get(z['path']);assert len(b)==z['bytes']<=524288 and sha(b)==z['sha256'];s=b.decode();c=p['cases'][key];t=c['target'];parent,h=t.rsplit('.H',1)
 assert s.splitlines()[0]=='import OMAReductions.R_'+parent.replace('.','_')
 expected='OMA.R_'+parent.replace('.','_')+'.H'+h
 if idx==0:
  assert re.search(r'theorem\s+main\s*:\s*H1\s*→\s*H2\s*→\s*H3\s*→\s*'+re.escape(expected)+r'\s*:=',s)
  assert len(re.findall(r'^def H[123] : Prop :=',s,re.M))==3
 else:assert re.search(r'theorem\s+OMA\.solution\s*:\s*'+re.escape(expected)+r'\s*:=',s)
 local=cache/f;local.parent.mkdir(parents=True,exist_ok=True);local.write_bytes(b)
 return f,{'ref':ref,'path':z['path'],'sha256':sha(b),'bytes':len(b),'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
with concurrent.futures.ThreadPoolExecutor(8)as e:
 for f,pin in e.map(check,pending):p['pins'][f]=pin
p['thread_transport_policy']=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy'];assert len(p['cases'])==20 and len(p['shards'])==5
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-kai5-plan.json').write_bytes(b);sh=sha(b)
s=Path('run-triplea-hf0052-fallback3.sh').read_text();a=s.index("<<'PY'\n")+len("<<'PY'\n");z=s.index('\nPY\n',a);q=s[a:z]
q=q.replace('cb2a25ca0a85b0351e22f70135e70842442f52daef7a80e4e9cc73f5a87aa7e2',sh).replace('q7-triplea-sole0052-fallback-hf3-v1','q7-triplea-kai5-collective-hf-v1').replace('b7647198562d2c69da86f6383e89ee4c753b25bf',ref)
q=re.sub(r"G==\{.*?\} and shard in G and len\(flat\)==len\(set\(flat\)\)==len\(C\)==9", "G=="+repr(p['shards'])+" and shard in G and len(flat)==len(set(flat))==len(C)==20",q,count=1)
q=q.replace("assert set(p['original_groups'])=={'tripa_0052'}","assert set(p['original_groups'])==set(G)").replace("sum(c['subgoals']==2 for c in C.values())==4 and sum(c['subgoals']==0 for c in C.values())==5","sum(c['subgoals']==3 for c in C.values())==5 and sum(c['subgoals']==0 for c in C.values())==15").replace("len({c['target']for c in C.values()})==9","len({c['target']for c in C.values()})==20").replace("t.startswith(p['root']+'.R1.H1') and c['subgoals'] in [0,2]","t.startswith(p['root']+'.R1.H') and c['subgoals'] in [0,3]").replace("byfile[f0]['subgoals']==2","byfile[f0]['subgoals']==3").replace("c['subgoals']==2 or","c['subgoals']==3 or")
q=q.replace("P[f]['path']=='checkpoints/q7-derived/triplea-free-receiver/sole0052-fallback/sole0052-ready-fallback/'+f","P[f]['path']=='"+root+"collective_cert_'+key[7:11]+'/'+f")
q=q.replace("assert set(ks)==set(flat) and all(len(v)==3 for v in G.values())","assert set(ks)==set(G[g]) and all(len(v)==4 for v in G.values())")
q=q.replace("assert 'tripa_0052' in claims['excluded_kai_hf_priority8']['keys']","assert set(claims['available_for_kai_collective_packages']['leaf_ids'])==set(G)")
q=q.replace("assert not {p['cases']['repair_0052_00_00']['target']} &(reserved|set(claims['accepted']))","assert not {C[ks[0]]['target']for ks in G.values()} &(reserved|set(claims['accepted']))")
q=q.replace("H2\\s*→\\s*'.encode()","H2\\s*→\\s*H3\\s*→\\s*'.encode()").replace("^def H[12] : Prop :=","^def H[123] : Prop :=").replace("body,re.M))==2","body,re.M))==3")
# Verify released collective manifest content rather than assuming source pins.
needle="tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}"
meta="""mf=pkg/'release-manifest.json';subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['manifest_ref']+'/'+p['manifest_path'],'-o',str(mf)],check=True);assert sha(mf.read_bytes())==p['manifest_sha256'];m=json.loads(mf.read_bytes());assert m['status']=='AVAILABLE_FOR_KAI' and m['checker_pin']==p['checker'] and len(m['packages'])==5
for x in m['packages']:
 ks=G[x['leaf_id']];assert C[ks[0]]['target']==x['parent_target'];assert [(P[C[k]['file']]['path'],C[k]['sha256'])for k in ks]==[(a['path'],a['sha256'])for a in [x['reduction'],*x['proofs']]]
"""
q=q.replace(needle,meta+needle).replace("hashes['source-claims.json']=p['claims_sha256']","hashes['source-claims.json']=p['claims_sha256'];hashes['release-manifest.json']=p['manifest_sha256']")
s=s[:a]+q+s[z:];Path('run-triplea-hf-kai5.sh').write_text(s);print(sh,sha(s.encode()))
