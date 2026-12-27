import pathlib,json,hashlib,gzip,base64,re,sys
d=pathlib.Path('.');s=json.loads((d/'pinned-spec.json').read_text()); raw=json.load(open(sys.argv[1]));sha=lambda b:hashlib.sha256(b).hexdigest(); modules=lambda x:'OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'
base=['OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1.lean']
required={'checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json'}
for shard,lines in raw.items():
 accepted={l.split()[1] for l in lines if l.startswith('Q7_HF_ACCEPTED ')}
 for key in sorted(accepted):
  assert key in s['shards'][shard];outputs={};chunks={};c=s['cases'][key]; logs=[l for l in lines if len(l.split())>1 and l.split()[1]==key]
  for line in logs:
   q=line.split()
   if q[0]=='Q7_HF_FILE':outputs[q[2]]=(int(q[3]),q[4],int(q[5]));chunks[q[2]]={}
  for line in logs:
   q=line.split()
   if q[0]=='Q7_HF_RECEIPT':assert int(q[4])==outputs[q[2]][2];chunks[q[2]][int(q[3])]=q[5]
  assert set(outputs)==required,key
  out={}
  for f,(size,h,n) in outputs.items():
   assert set(chunks[f])==set(range(1,n+1)); b=gzip.decompress(base64.b64decode(''.join(chunks[f][i] for i in range(1,n+1))));assert len(b)==size and sha(b)==h,(key,f);out[f]=b
  for line in out['checked.sha256'].decode().splitlines():
   h,f=line.split();assert f in required-{'checked.sha256'} and sha(out[f])==h,(key,f)
  assert {l.split()[1] for l in out['checked.sha256'].decode().splitlines()}==required-{'checked.sha256'}
  hlines=[q.split()[2:] for q in logs if q.startswith('Q7_HF_HASH ')]
  assert hlines==[[c['sha256'],sha(out['verdict.json']),sha(out['checked.sha256'])]],key
  v=json.loads(out['verdict.json']);l=json.loads(out['tests/lint.json']);a=json.loads(out['tests/ancestors.json']);line=json.loads(out['tests/lineage.json'])
  assert v['ok'] is True and v['verdict']=='accepted' and not v['errors'] and v['file']==c['file'] and v['problem']==pathlib.Path(c['file']).stem and len(v.get('hypotheses',[]))==c['subgoals'],key
  assert l['ok'] is True and not l['errors'] and l['file']==c['file'] and l['problem']==v['problem'];assert a['ok'] is True and not a['errors'] and a['checked']==list(map(modules,c['inputs'][::-1]))+base,key
  assert out['tests/identifier'].decode().strip()==pathlib.Path(c['file']).stem and line['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and line['sha256']==c['sha256'] and not line['present'],key
  assert 'OMA guard: ok' in v['log'] and 'ACCEPTED: kernel accepted' in out['check.log'].decode() and 'Client exit 0' in out['check.log'].decode(); m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']); assert m and set(x.strip() for x in m[1].split(','))<={'propext','Classical.choice','Quot.sound'},key
  # independently validate all source hashes and exact ordered import chain
  for i,f in enumerate([*c['inputs'],c['file']]):
   p=d/'pinned-sources'/f;b=p.read_bytes();assert sha(b)==s['sha256'][f] and len(b)==s['bytes'][f] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s['files'][f],f
   if 0<i<len(c['inputs']):assert ('import '+modules(c['inputs'][i-1]).replace('/','.').removesuffix('.lean')+'\n').encode() in b,(key,i)
  for f,b in out.items():
   p=d/key/f;p.parent.mkdir(parents=True,exist_ok=True)
   if p.exists():assert p.read_bytes()==b,(key,f)
   else:p.write_bytes(b)
  (d/key/'Q7_HF_RECEIPTS.log').write_text('\n'.join(logs)+'\n')
  audit={'key':key,'shard':shard,'revision':s['revision'],'runner_revision':'3d7171fd289fa94b625834c5c79e9a0f7d629223','source':c['file'],'source_sha256':c['sha256'],'target':c['target'],'subgoals':c['subgoals'],'checked_ancestry':a['checked'],'ordered_input_sha256':[(f,s['sha256'][f])for f in c['inputs']],'axioms':[x.strip() for x in m[1].split(',')],'verified_receipt_sha256':{f:sha(b)for f,b in out.items()}}
  (d/key/'independent-audit.json').write_text(json.dumps(audit,indent=2)+'\n')
  print('VERIFIED',key,shard,c['subgoals'],c['sha256'])
