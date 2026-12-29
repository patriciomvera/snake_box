import pathlib,json,hashlib,re,collections,subprocess,sys,gzip,base64
D=pathlib.Path('/tmp/q7-c4-1044-main-preflight.ELuqpm');p=D/'checkpoints/q7-c4-4224124421111-whole130';plan=json.loads((p/'NEXT1044-GATED-COMPOSITION-PLAN.json').read_bytes());ixp=pathlib.Path('/tmp/q7-c4-1044-index-preflight.uJQKel/index.json');H=lambda b:hashlib.sha256(b).hexdigest()
assert H(ixp.read_bytes())=='99e6dac7942addf8969359cb39fea76a0cdb48bfbec700902769515f339b0fad'
ix=json.loads(ixp.read_bytes());idx={r[0]:r for r in ix['nodes']};prefix='odd4_delivery';expected={prefix+r['suffix']:r for r in plan['graph'] if r['suffix']!='422412'}
assert len(expected)==1043 and all([v['children'],v['source_sha256'],v['ordered_chain_digest']]==idx[v['suffix']][1:4] for v in expected.values())
baseparents=sorted(ix['initialParents'].items(),key=lambda x:len(x[0]));base_target=pathlib.Path(baseparents[-1][0]).stem
def red(s):
 return 'reductions/'+base_target+'.H2.R1'+''.join('.H'+c+'.R1' for c in (s if s!='0' else ''))+'.lean'
def file(s):
 return red(s) if idx[s][1] else 'proofs/'+pathlib.Path(red(s)).stem[:-3]+'.lean'
def anc(s):
 return baseparents+[(red(a),idx[a][2]) for a in ['0']+[s[:i] for i in range(1,len(s))]]
def digest(s):
 hs=[h for _,h in anc(s)]+[idx[s][2]]
 h=bytes.fromhex(hs[0])
 for x in hs[1:]:h=hashlib.sha256(h+bytes.fromhex(x)).digest()
 return h.hex()
for key,v in expected.items():assert digest(v['suffix'])==v['ordered_chain_digest'],key
# immutable source checkouts; preserve every raw member and its original provenance.
roots=[D, pathlib.Path(str(D)+'-sib74'),pathlib.Path('/tmp/q7-c4-1044-siblings-preflight.1ZTA4g'),pathlib.Path('/tmp/q7-c4-1044-sib34-preflight.ErZX2H'),pathlib.Path('/tmp/q7-c4-1044-native-preflight.KVmeKq'),*sorted(pathlib.Path('/tmp').glob('q7-c4-1044-leftovers-preflight.vD6abz*')),*sorted(pathlib.Path('/tmp').glob('q7-c4-1044-sib11-preflight.4MhaYU*'))]
known={};meta={}
whole=json.loads((p/'actual-joins/WHOLE656-STRICT-RECURSIVE-CLOSURE.json').read_bytes());assert len(whole['accepted'])==656;wholekeys=set(whole['accepted'])
for k,v in whole['accepted'].items():meta[k]=v
for sib in plan['siblings']:
 s=sib['seal'];assert not s.get('missing')
 if 'accepted' in s:meta.update(s['accepted'])
for root in roots:
 if not (root/'.git').exists():continue
 ref=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
 for pp in root.rglob('*.json'):
  if '.git' in pp.parts:continue
  if pp.name.startswith('complete-recursive-closure-'):
   s=json.loads(pp.read_bytes())
   if isinstance(s.get('receipts'),dict):
    for k,v in s['receipts'].items():
     if isinstance(v,dict) and 'source_sha256'in v:meta.setdefault(k,{**v,**({'verified_native_ref':s['native_ref']} if 'verified_native_ref' not in v and s.get('native_ref') else {})})
   if isinstance(s.get('source_ordered_pins'),list):
    for su,sub,d,order in s['source_ordered_pins']:
     k=prefix+su;meta.setdefault(k,{'source_sha256':d,'ordered_chain_digest':order,'receipt_path':s['raw_receipt_base']+'/'+k,'verified_native_ref':s['native_receipt_ref']})
   continue
  if pp.name=='verdict.json' and pp.parent.name in expected:
   k=pp.parent.name;rawdir=pp.parent
   if not (rawdir/'checked.sha256').exists():continue
   files={str(x.relative_to(rawdir)):x.read_bytes().decode('utf-8') for x in rawdir.rglob('*') if x.is_file()}
   prov={'ref':ref,'path':str(rawdir.relative_to(root)),'native':True,'raw_hashes':{nm:H(b.encode()) for nm,b in files.items()}}
   known.setdefault(k,[]).append((None,files,prov));continue
  if 'raw' not in pp.name and not pp.name.startswith(prefix):continue
  try:s=json.loads(pp.read_bytes())
  except Exception:continue
  if not isinstance(s,dict):continue
  if 'files'in s and (s.get('key') or pp.stem) in expected:pairs=[(s.get('key') or pp.stem,s)]
  else:pairs=[(k,v) for k,v in s.items() if k in expected and isinstance(v,dict) and 'files'in v]
  for k,r in pairs:
   prov={'ref':ref,'path':str(pp.relative_to(root)),'wrapper_sha256':H(pp.read_bytes()),'native':False,'raw_hashes':{nm:H(b.encode()) for nm,b in r['files'].items()}}
   known.setdefault(k,[]).append((r,r['files'],prov))
errors=[];out={};statistics=collections.Counter()
for k,e in expected.items():
 if k not in known:errors.append((k,'missing raw'));continue
 errors_for=[]
 for r,files,pr in known[k]:
  try:
   if r:
    assert r['source_sha256']==e['source_sha256']
    if 'ordered_chain_digest'in r:assert r['ordered_chain_digest']==e['ordered_chain_digest']
    if 'ordered_ancestors'in r:assert [[pathlib.Path(x).name,h] for x,h in r['ordered_ancestors']]==[[pathlib.Path(x).name,h] for x,h in anc(e['suffix'])]
   else:
    q=meta[k];assert q['source_sha256']==e['source_sha256'] and q['ordered_chain_digest']==e['ordered_chain_digest']
    if 'checked_sha256'in q:assert q['checked_sha256']==files['checked.sha256']
    assert q['receipt_path']==pr['path'] and 'verified_native_ref'in q
    pr={**pr,'verified_native_ref':q['verified_native_ref']}
   for line in files['checked.sha256'].splitlines():
    hh,name=line.split(maxsplit=1);assert H(files[name].encode())==hh
   v=json.loads(files['verdict.json']);l=json.loads(files['tests/lineage.json']);aa=json.loads(files['tests/ancestors.json'])
   assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and l['rev']==plan['checker'] and l['sha256']==e['source_sha256'] and not l['present']
   axes=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log']);assert axes and set(re.split(r',\s*',axes[1].strip()))<={'propext','Classical.choice','Quot.sound',''}
   assert v['file']==file(e['suffix']),(v['file'],file(e['suffix']))
   an=anc(e['suffix']);assert aa['ok'] and len(aa['checked'])==len(an)+4 and aa['checked'][:len(an)]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x,h in reversed(an)]
   lint=json.loads(files['tests/lint.json']);assert lint['ok'] and len(lint.get('hypotheses',[]))==e['children']
   q=meta.get(k,{})
   if 'job_id'in q and r and 'job_id'in r:assert r['job_id']==q['job_id']
   if 'artifact'in q and r and 'artifact'in r:assert r['artifact']==q['artifact']
   out[k]={'source_sha256':e['source_sha256'],'ordered_chain_digest':e['ordered_chain_digest'],'subgoals':e['children'],'ordered_ancestors':an,'files':files,'provenance':pr,'seal_metadata':q}
   statistics['native'if pr['native'] else 'wrapped']+=1
   break
  except Exception as ex:errors_for.append(repr(ex))
 else:errors.append((k,errors_for[:2]))
print('PASS',len(out),'errors',len(errors),'stats',statistics)
print('ERRORS',errors[:25])
assert len(out)==1043 and not errors
older={k:v for k,v in out.items() if k not in wholekeys};assert len(older)==387
# Preserve exact original raw strings, plus provenance pins, not fabricate job IDs.
bundle=json.dumps(older,sort_keys=True,separators=(',',':')).encode();b64=base64.b64encode(gzip.compress(bundle,mtime=0)).decode()
(D/'older387-raw.json.gz.b64').write_text(b64+'\n')
print('OLDER387_BUNDLE',len(b64),'text chars',H(bundle),H((b64+'\n').encode()))
