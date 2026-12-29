import pathlib,json,hashlib,re,subprocess,sys,gzip,base64,shutil
src,transport,p,oma=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest();sha=lambda q:H(q.read_bytes())
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(src,'rev-parse','HEAD')=='c981c133f43007ecc7dd394591e92894ac145b6d'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
rel='checkpoints/q7-c4-4224124421111-whole130';q=src/rel;plan=json.loads((q/'NEXT1044-GATED-COMPOSITION-PLAN.json').read_bytes());sole=plan['sole'];assert plan['priorActualCount']==1043 and len(plan['graph'])==1044 and len(plan['edges'])==1043
assert sole['source_sha256']=='06e48155f712029fa83ffa4d594bbdbd26d133f8f751d92e3e62737252aef037' and sole['ordered_chain_digest']=='e2c4bcee6e96efd9286705e38a269d6d1891848b1fcf37c15c11099ee6504868' and len(sole['ordered_ancestors'])==8 and sole['children']==4
prefix='odd4_delivery';root='422412';base=pathlib.Path(sole['file']).stem;nodes={r['suffix']:r for r in plan['graph']};expected={prefix+s:r for s,r in nodes.items() if s!=root}
assert all(s.startswith(root) for s in nodes) and set(sole['requiredImmediateRoots'])=={root+str(i) for i in range(1,5)}
def reduction(s):return 'reductions/'+base+''.join('.H'+x+'.R1' for x in s[len(root):])+'.lean'
def file(s):return reduction(s) if nodes[s]['children'] else 'proofs/'+pathlib.Path(reduction(s)).stem[:-3]+'.lean'
def anc(s):return sole['ordered_ancestors']+[[reduction(s[:i]),nodes[s[:i]]['source_sha256']] for i in range(len(root),len(s))]
def order(s):
 hs=[h for _,h in anc(s)]+[nodes[s]['source_sha256']];h=bytes.fromhex(hs[0])
 for x in hs[1:]:h=hashlib.sha256(h+bytes.fromhex(x)).digest()
 return h.hex()
assert all(order(s)==r['ordered_chain_digest'] for s,r in nodes.items())
# compressed transport chunks are raw content only, no reconstructed receipts.
parts=sorted(transport.glob('older387-raw-part*.b64'));assert len(parts)==8
encoded=''.join(x.read_text().strip() for x in parts)+'\n';assert H(encoded.encode())=='517dece6f7eddf15aea7f121ba41a97d0a21d83ead8629dc92061febee38cf0e'
rawjson=gzip.decompress(base64.b64decode(encoded));assert H(rawjson)=='77e1d8d7a4a3577789c67cae821752fb9a8de8db71bc9e602ec60a7e497c0cbb'
older=json.loads(rawjson);whole=json.loads((q/'actual-joins/WHOLE656-STRICT-RECURSIVE-CLOSURE.json').read_bytes());prior=whole['accepted'];assert len(older)==387 and len(prior)==656 and not set(older)&set(prior) and set(older)|set(prior)==set(expected)
audit={}
for k,e in expected.items():
 s=e['suffix'];an=anc(s)
 if k in older:
  r=older[k];f=r['files'];pr=r['provenance']
  assert r['source_sha256']==e['source_sha256'] and r['ordered_chain_digest']==e['ordered_chain_digest'] and r['ordered_ancestors']==an and r['subgoals']==e['children']
  assert all(H(f[name].encode())==h for name,h in pr['raw_hashes'].items()) and set(f)==set(pr['raw_hashes'])
  assert re.fullmatch(r'[0-9a-f]{40}',pr['ref']) and pr['path'].startswith('checkpoints/')
  if pr['native']:
   z=r['seal_metadata'];assert z['source_sha256']==e['source_sha256'] and z['ordered_chain_digest']==e['ordered_chain_digest'] and z['receipt_path']==pr['path'] and z['verified_native_ref']==pr['verified_native_ref']
   if 'checked_sha256'in z:assert z['checked_sha256']==f['checked.sha256']
  else:assert re.fullmatch(r'[0-9a-f]{64}',pr['wrapper_sha256'])
 else:
  z=prior[k];rp=q/'actual-accepted'/(k+'.json');r=json.loads(rp.read_bytes());f=r['files'];pr={'ref':git(src,'rev-parse','HEAD'),'path':str(rp.relative_to(src)),'wrapper_sha256':sha(rp)}
  assert r['source_sha256']==z['source_sha256']==e['source_sha256'] and r['ordered_chain_digest']==z['ordered_chain_digest']==e['ordered_chain_digest']
  if 'job_id'in r:assert r['job_id']==z['job_id']
  else:assert r['key']==k and r['artifact']==z['artifact']
 for row in f['checked.sha256'].splitlines():
  hh,name=row.split(maxsplit=1);assert H(f[name].encode())==hh
 v=json.loads(f['verdict.json']);l=json.loads(f['tests/lineage.json']);aa=json.loads(f['tests/ancestors.json']);lint=json.loads(f['tests/lint.json'])
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and l['rev']==plan['checker'] and l['sha256']==e['source_sha256'] and not l['present']
 axes=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log']);assert axes and set(re.split(r',\s*',axes[1].strip()))<={'propext','Classical.choice','Quot.sound',''}
 assert v['file']==file(s) and aa['ok'] and len(aa['checked'])==len(an)+4 and aa['checked'][:len(an)]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean' for x,h in reversed(an)]
 assert lint['ok'] and len(lint.get('hypotheses',[]))==e['children']
 audit[k]={'source_sha256':e['source_sha256'],'ordered_chain_digest':e['ordered_chain_digest'],'verdictSHA':H(f['verdict.json'].encode()),'raw_manifestSHA':H(f['checked.sha256'].encode()),'provenance':pr}
 assert all(prefix+s+str(i) in expected for i in range(1,e['children']+1))
assert len(audit)==1043
print('EXACT_PRIOR_RAW_COUNT',len(audit),flush=True)
p.mkdir();(p/'parents').mkdir();(p/'reductions').mkdir()
for x,h in sole['ordered_ancestors']+[[sole['file'],sole['source_sha256']]]:assert sha(q/x)==h;shutil.copyfile(q/x,p/x)
assert sole['file']=='reductions/'+sole['target']+'.R1.lean'
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(p/sole['file'])],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',sole['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
for row in (q/'oma-objects.txt').read_text().splitlines():
 blob,hh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hh
for name in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(q/name,p/name)
key='odd4_delivery422412';cases={key:{'target':sole['target'],'file':sole['file'],'sha256':sole['source_sha256'],'subgoals':4,'inputs':[x for x,h in sole['ordered_ancestors']],'requires':[]}}
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text(key+'\n');(p/'AUDIT-1043.json').write_text(json.dumps(audit,sort_keys=True,separators=(',',':'))+'\n')
r=(q/'run-inners.sh').read_text();head=r[:r.index("echo '")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):];tail=re.sub(r'echo "C4_[^"]+_EXACT_JOIN_ACTUAL_ACCEPTED"','echo "C4_WHOLE1044_EXACT_JOIN_ACTUAL_ACCEPTED"',tail)
(p/'run-sole.sh').write_text(head+tail);(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_SOLE1044_PHYSICAL_PLAN',key,sha(p/'SHA256SUMS'))
