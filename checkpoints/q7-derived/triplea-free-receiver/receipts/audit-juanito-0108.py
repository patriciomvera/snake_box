import hashlib,json,re,pathlib,urllib.request,concurrent.futures,gzip,base64
P=json.load(open('activation-plan.json'));ROOT='checkpoints/juanito-c5-c7/c7/tripleA/';ref='51e89680649a618073be0cf5c59c455f839846ed';proposal='508e4daaa19f20db1264d1538aa1ec9aac45e46c';base=ROOT+'collective_cert_0108/';out=pathlib.Path('juanito-0108-audit');out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(ref,path):return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=90).read()
def sums(b):return {f:h for h,f in [l.split(maxsplit=1) for l in b.decode().splitlines()]}
ss=sums(get(ref,base+'SHA256SUMS'));assert len(ss)==22
def fetch(item):
 f,h=item;b=get(ref,base+f);assert sha(b)==h;dest=out/f;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b);return f,b
with concurrent.futures.ThreadPoolExecutor(6)as ex:raw=dict(ex.map(fetch,ss.items()))
c=json.loads(raw['receipts/TRIPA_0108_CLOSURE.json']);orig=P['cases']['tripa_0108'];t=orig['target'];assert c['status']=='CLOSED' and c['leaf_id']=='tripa_0108' and c['checker_pin']==P['checker'] and c['source_commit']==proposal and c['parent_target']==t
assert [x['sha256']for x in c['ordered_ancestry']]==[P['pins'][f]['sha256']for f in orig['inputs']][-7:]
ars=sums(get(ref,ROOT+'accepted_reductions/SHA256SUMS'))
def check_parent(f):
 pin=P['pins'][f];b=get(pin['ref'],pin['path']);assert sha(b)==pin['sha256'];tid=pathlib.Path(f).stem;paths=[k for k in ars if k.endswith(tid+'/verdict.json') and k.split('/')[-2]==tid];vsha=None
 if paths:
  assert len(paths)==1;z=get(ref,ROOT+'accepted_reductions/'+paths[0].removeprefix('accepted_reductions/'));assert sha(z)==ars[paths[0]];v=json.loads(z);assert v['ok'] and v['verdict']=='accepted' and v['problem']==tid;vsha=sha(z)
 return {'path':f,'sha256':sha(b),'import':b.decode().splitlines()[0],'accepted_reduction_receipt_sha256':vsha}
with concurrent.futures.ThreadPoolExecutor(6)as ex:full=list(ex.map(check_parent,orig['inputs']))
for i,x in enumerate(full):
 if i:assert x['import']=='import OMAReductions.R_'+pathlib.Path(full[i-1]['path']).stem.replace('.','_')
for name,x in c['targets'].items():
 f=('reductions/' if name=='R1'else'proofs/')+x['target']+'.lean';b=raw[f];assert sha(b)==x['sha256'] and len(b)==x['bytes'] and sha(get(proposal,base+f))==x['sha256']
 v=json.loads(raw['receipts/'+name+'/verdict.json']);l=json.loads(raw['receipts/'+name+'/lint.json']);assert v['ok'] and v['verdict']=='accepted' and l['ok'] and v['file']==f and v['problem']==x['target']
 assert all(v.get(z)==l.get(z)for z in ['file','theorem','imports','target','hypotheses','type','polarity','prerequisite'])
 parent=t.rsplit('.H',1)[0]if name=='R1'else t+'.R1';h=t.rsplit('.H',1)[1]if name=='R1'else name[1:]
 assert v['target']=='OMA.R_'+parent.replace('.','_')+'.H'+h and b.decode().splitlines()[0]=='import OMAReductions.R_'+parent.replace('.','_') and len(v.get('hypotheses',[]))==(2 if name=='R1'else 0) and 'OMA guard: ok'in v['log']
 mm=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']);assert mm;axes=[z.strip()for z in mm[1].split(',')if z.strip()];assert set(axes)==set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}
 print(name,x['target'],x['sha256'],sha(raw['receipts/'+name+'/verdict.json']),axes,flush=True)
# Entire nearest three-leaf parent, prior raw cloud sibling receipts from durable reconciliation.
M=json.load(open('manifest.json'));LOCAL=set(json.load(open('h4-current-local.json')));prefix=P['root']+'.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1'
leaves=sorted(u for u in set(M['leaves'])|LOCAL if u.startswith(prefix+'.R1.'));assert len(leaves)==3 and t in leaves
cloud={}
for d in list(pathlib.Path('.').glob('receipt-shard*'))+list(pathlib.Path('.').glob('receipt-layer*'))+list(pathlib.Path('.').glob('layer3*final-receipts')):
 for f in d.glob('*.json'):
  z=json.load(open(f));cloud[z['target']]=z
siblings=[]
for u in leaves:
 if u==t:continue
 z=cloud[u];fs={f:gzip.decompress(base64.b64decode(b))for f,b in z['files'].items()};assert sha(fs['checked.sha256'])==z['receipt_sha256'];assert all(sha(fs[f])==h for f,h in sums(fs['checked.sha256']).items())
 v=json.loads(fs['verdict.json']);assert v['ok'] and v['verdict']=='accepted' and v['problem']==u and 'OMA guard: ok'in v['log'];siblings.append({'target':u,'source_sha256':z['sha256'],'receipt_sha256':z['receipt_sha256'],'job':z['job'],'axioms':z['axioms']})
root_ids=set()
for u in leaves:
 q=u
 while q!=prefix:
  q=q.rsplit('.R1.H',1)[0];root_ids.add(q+'.R1')
parents=[check_parent('reductions/'+r+'.lean')for r in sorted(root_ids)]
assert all(z['accepted_reduction_receipt_sha256'] for z in parents)
report={'schema':'q7-tripa0108-independent-complete-parent-v1','source_receipt_commit':ref,'proposal':proposal,'original_target':t,'all_manifest_file_hashes':ss,'exact_original_lineage':full,'new_three_receipts':c['targets'],'parent_target':prefix,'old_siblings':siblings,'parent_reductions':parents,'status':'0108 and entire three-leaf original-internal parent closed; no fixed40 original credit'}
(out/'INDEPENDENT-AUDIT.json').write_text(json.dumps(report,indent=2)+'\n')
print('exact files',len(ss),'closure',len(leaves),'prior reductions',len(parents),flush=True)
