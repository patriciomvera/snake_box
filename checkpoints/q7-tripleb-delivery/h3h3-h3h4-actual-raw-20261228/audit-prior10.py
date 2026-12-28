import pathlib,json,hashlib,re
p=pathlib.Path('/tmp/q7-tripb-h3h3-source/offline/pkg')
q=pathlib.Path('/workspace/scratch/756ef7190fc4/b-local-source-split/receipt-audit')
pr=json.loads((p/'SOURCE-PROVENANCE.json').read_bytes())['prior']
source={x['key']:x for x in json.loads(pathlib.Path('PRIOR10-SOURCE-READBACK.json').read_bytes())}
hs={f.strip():h for h,f in(l.split(None,1)for l in (p/'SHA256SUMS.offline').read_text().splitlines())}
sha=lambda b:hashlib.sha256(b).hexdigest()
allow={'propext','Classical.choice','Quot.sound'}
proofs={};prior={}
rawrefs={'tripb_memory_05-52176478164.json':'a70dacf1d264960037356fc788b5875d2a211458','tripb_next_02-52171226198.json':'f85f59418fca78457ebf521b5f0a38e7ed403a0f'}
for f,blob in rawrefs.items():
 b=(q/f).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob
 j=json.loads(b);assert j['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and j['counts']=={'accepted':5,'total':5}
 for r in j['rows']:
  e=r['expected'];t=e['target'];assert t not in prior and pr[t]['source']==f and pr[t]['sha256']==e['sha256']==source[r['key']]['source_sha256']
  assert pr[t]['subgoals']==e['subgoals'];prior[t]=e
  raw={k:v['content'].encode()for k,v in r['rawFiles'].items()};rh={k:sha(v)for k,v in raw.items()}
  for k,v in r['rawFiles'].items():assert v['sha']==rh[k] and v['bytes']==len(raw[k]) and v['ok']
  for line in raw['checked.sha256'].decode().splitlines():
   h,k=line.split(None,1);assert h==rh[k.strip()]
  v=json.loads(raw['verdict.json']);ln=json.loads(raw['tests/lineage.json']);a=json.loads(raw['tests/ancestors.json']);li=json.loads(raw['tests/lint.json'])
  assert v['ok'] and v['verdict']=='accepted' and v['file']==e['file'] and len(v.get('hypotheses')or[])==e['subgoals'] and v['target']=='OMA.R_'+t.rsplit('.H',1)[0].replace('.','_')+'.H'+t.rsplit('.H',1)[1]
  assert 'OMA guard: ok' in v['log'];axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(z.strip()for z in x.split(',')if z.strip())<=allow for x in axes)
  assert ln['rev']==j['checker'] and ln['sha256']==e['sha256'] and a['ok'] and len(a['checked'])==4+len(e['inputs']) and li['ok']
  assert [(m[1],m[2])for m in re.finditer(r'^Proposed ancestor (\S+) ([0-9a-f]{64})$',raw['lint.log'].decode(),re.M)]==[(pathlib.Path(f).name,h)for f,h in zip(e['inputs'],e['input_shas'])]
  assert 'Client exit 0' in raw['check.log'].decode() and r['accepted'] and raw['tests/identifier'].decode().strip()==pathlib.Path(e['file']).stem
  proofs[t]={'key':r['key'],'source':e['sha256'],'target':t,'ordered_ancestor_shas':e['input_shas'],'verified_input_paths':e['inputs'],'verdict_sha256':rh['verdict.json'],'all_raw_hashes':rh,'prior_raw_file':f,'prior_raw_file_sha256':sha(b),'prior_raw_blob':blob,'prior_ref':'57b89b5587cda2f93ee808b8c6ab3333b3f46d1e','source_readback':source[r['key']],'file':e['file'],'subgoals':e['subgoals']}
assert set(pr)==set(proofs)
rawsrc={x['file']:x['sha256']for x in prior.values()}
for e in prior.values():
 for f,h in zip(e['inputs'],e['input_shas']):
  assert hs.get(f)==h or rawsrc.get(f)==h,(f,h)
  if hs.get(f)==h:assert sha((p/f).read_bytes())==h
pathlib.Path('PRIOR10-ACTUAL-AUDIT.json').write_text(json.dumps({'status':'Exact 10 historical prior accepted raw receipts and original immutable source SHA, full ordered ancestry independently reconciled','records':proofs},indent=2)+'\n')
print('Prior10 actual raw source and ordered ancestry PASS',sha(pathlib.Path('PRIOR10-ACTUAL-AUDIT.json').read_bytes()))
