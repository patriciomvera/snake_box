import hashlib,json,re,pathlib,urllib.request,concurrent.futures,gzip,base64
import sys
key=sys.argv[1]; info={'0245':('7a9d8d6c7a7de5f2d1b4143dbf2421fa30925b40','d955a843d460400fd29a5531c4f85a3606e80c44',5,4),'0044':('97028c03c1f9ec71451559fceb8aad0a0c55692c','aa0f8c87e16d7bf3f04005a3769ef5e0751f8377',5,3),'0193':('42c14a1ec9cbd0882632a2c990639b5b0400ea85','eaff8bd213ab07a685fb74f3748e30a74dfe7022',5,3),'0017':('5bebfd53128ba1dd4f1b472780a48a519c19c119','7e6726f9806bb16e7f5cd689fba1ce8f8210222f',6,3)}
ref,proposal,ac,n=info[key]; P=json.load(open('activation-plan.json'));ROOT='checkpoints/juanito-c5-c7/c7/tripleA/';base=ROOT+'collective_cert_'+key+'/';out=pathlib.Path('juanito-'+key+'-audit');out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(ref,path):return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=90).read()
def sums(b):return {f:h for h,f in [l.split(maxsplit=1) for l in b.decode().splitlines()]}
ss=sums(get(ref,base+'SHA256SUMS'));assert len(ss)>=22
def fetch(item):
 f,h=item;b=get(ref,base+f);assert sha(b)==h;dest=out/f;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b);return f,b
with concurrent.futures.ThreadPoolExecutor(6)as ex:raw=dict(ex.map(fetch,ss.items()))
c=json.loads(raw['receipts/TRIPA_'+key+'_CLOSURE.json']);orig=P['cases']['tripa_'+key];t=orig['target'];assert c['status']=='CLOSED' and c['leaf_id']=='tripa_'+key and c['authorization']['checker_pin']==P['checker'] and c['authorization']['source_commit']==proposal and c['parent_target']==t
assert [x['sha256']for x in c['ordered_ancestry']]==[P['pins'][f]['sha256']for f in orig['inputs']][-ac:]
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
 f=('reductions/' if name=='R1'else'proofs/')+x['target']+'.lean';b=raw[f];assert sha(b)==x['source_sha256'] and len(b)==x['source_bytes'] and sha(get(proposal,base+f))==x['source_sha256']
 v=json.loads(raw['receipts/'+name+'/verdict.json']);l=json.loads(raw['receipts/'+name+'/lint.json']);assert v['ok'] and v['verdict']=='accepted' and l['ok'] and v['file']==f and v['problem']==x['target']
 assert all(v.get(z)==l.get(z)for z in ['file','theorem','imports','target','hypotheses','type','polarity','prerequisite'])
 parent=t.rsplit('.H',1)[0]if name=='R1'else t+'.R1';h=t.rsplit('.H',1)[1]if name=='R1'else name[1:]
 assert v['target']=='OMA.R_'+parent.replace('.','_')+'.H'+h and b.decode().splitlines()[0]=='import OMAReductions.R_'+parent.replace('.','_') and len(v.get('hypotheses',[]))==(n if name=='R1'else 0) and 'OMA guard: ok'in v['log']
 mm=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']);assert mm;axes=[z.strip()for z in mm[1].split(',')if z.strip()];assert set(axes)==set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}
 print(name,x['target'],x['source_sha256'],sha(raw['receipts/'+name+'/verdict.json']),axes,flush=True)

report={'schema':'q7-tripa'+key+'-independent-closure-v1','source_receipt_commit':ref,'proposal':proposal,'original_target':t,'all_manifest_file_hashes':ss,'exact_original_lineage':full,'new_actual_receipts':c['targets'],'status':'Exact original-internal leaf closed; no fixed40 original credit'}
if key=='0193':report['parent_candidate']='Potential seven-leaf parent now complete with previously independently verified0189; separate exact group audit pending.'
else:report['nearest_parent_remaining']='0245 exact closed; preserve full H4 proof-tree prior receipt map.'
(out/'INDEPENDENT-AUDIT.json').write_text(json.dumps(report,indent=2)+'\n');print('exact files',len(ss),'new verified receipts',len(c['targets']),report['status'],flush=True)
