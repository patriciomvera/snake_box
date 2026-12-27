import pathlib,json,hashlib,re
D=pathlib.Path('.');s=json.loads((D/'pinned-spec.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest();modules=lambda x:'OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean';base=['OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1_H2_R1.lean','OMAReductions/R_SnakeInBox_snake_small_dimensions_R1.lean'];required={'checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json'}
for key in s['shards']['A']:
 c=s['cases'][key];p=D/'A-readback'/key;out={f:(p/f).read_bytes() for f in required}
 for line in out['checked.sha256'].decode().splitlines():
  h,f=line.split();assert f in required-{'checked.sha256'} and sha(out[f])==h,(key,f)
 assert {l.split()[1] for l in out['checked.sha256'].decode().splitlines()}==required-{'checked.sha256'}
 v=json.loads(out['verdict.json']);l=json.loads(out['tests/lint.json']);a=json.loads(out['tests/ancestors.json']);line=json.loads(out['tests/lineage.json'])
 assert v['ok'] is True and v['verdict']=='accepted' and not v['errors'] and v['file']==c['file'] and v['problem']==pathlib.Path(c['file']).stem and len(v.get('hypotheses',[]))==c['subgoals'],key
 assert l['ok'] is True and not l['errors'] and l['file']==c['file'] and l['problem']==v['problem'];assert a['ok'] is True and not a['errors'] and a['checked']==list(map(modules,c['inputs'][::-1]))+base,key
 assert out['tests/identifier'].decode().strip()==pathlib.Path(c['file']).stem and line['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and line['sha256']==c['sha256'] and not line['present'],key
 assert 'OMA guard: ok' in v['log'] and 'ACCEPTED: kernel accepted' in out['check.log'].decode() and 'Client exit 0' in out['check.log'].decode();m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']);assert m and set(x.strip() for x in m[1].split(','))<={'propext','Classical.choice','Quot.sound'},key
 for i,f in enumerate([*c['inputs'],c['file']]):
  b=(D/'pinned-sources'/f).read_bytes();assert sha(b)==s['sha256'][f] and len(b)==s['bytes'][f] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s['files'][f],f
  if 0<i<len(c['inputs']):assert ('import '+modules(c['inputs'][i-1]).replace('/','.').removesuffix('.lean')+'\n').encode() in b,(key,i)
 audit={'key':key,'shard':'A','revision':s['revision'],'receipt_commit':'e3187bf9a3c5ec2eb8be0683ae3bc7610f5d5ee0','source':c['file'],'source_sha256':c['sha256'],'target':c['target'],'subgoals':c['subgoals'],'checked_ancestry':a['checked'],'ordered_input_sha256':[(f,s['sha256'][f])for f in c['inputs']],'axioms':[x.strip()for x in m[1].split(',')],'verified_receipt_sha256':{f:sha(b)for f,b in out.items()}}
 (p/'independent-audit.json').write_text(json.dumps(audit,indent=2)+'\n');print('VERIFIED',key,'A',c['subgoals'],c['sha256'])
