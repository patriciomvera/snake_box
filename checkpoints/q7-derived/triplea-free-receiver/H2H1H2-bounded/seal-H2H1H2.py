from pathlib import Path
import json,hashlib,gzip,base64
def load(p):return json.load(open(p))
def dec(e,k):return gzip.decompress(base64.b64decode(e['files'][k]))
def sha(b):return hashlib.sha256(b).hexdigest()
p=load('hf-H2H1H2-plan.json');q=load('wholeH2H1H2-prerequisites.json')['groups']['H2H1H2']
new={}
for s,ks in p['shards'].items():
 f=Path('hf-H2H1H2-'+s+'-summary.json')
 if not f.exists():raise SystemExit('missing actual '+s)
 d=load(f);assert set(d['accepted'])==set(ks) and not d['failed']and not d['unsettled']
 for k,z in d['accepted'].items():
  e=load('hf-H2H1H2-'+s+'-receipts/'+k+'.json');c=p['cases'][k];v=json.loads(dec(e,'verdict.json'))
  assert sha(dec(e,'checked.sha256'))==z['receipt_sha256']==e['receipt_sha256'] and e['sha256']==z['sha256']==c['sha256'] and e['target']==z['target']==c['target']
  assert v['verdict']=='accepted'and v['ok']and len(v.get('hypotheses',[]))==c['subgoals']and set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}
  assert e['ordered_inputs']==[{'file':f,'sha256':p['pins'][f]['sha256']}for f in c['inputs']]
  assert k not in new;new[k]=z
assert set(new)==set(p['cases'])
orig=load('activation-plan.json')['cases']; closed={orig[k]['target']for k in p['original_groups']};assert closed==set(q['conditional_missing'])
leaves=set(q['leaves'])-closed;assert leaves==set(q['cloud_sibling_receipts'])|{x['id']for x in q['local_sibling_receipts']}
reds={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in q['parent_reduction_receipts']}
e=load('next_0-final-receipts/next_0076_00.json');v=json.loads(dec(e,'verdict.json'));pr=p['accepted_0076_root']
assert e['target']==orig['tripa_0076']['target'] and e['sha256']==pr['source_sha256']and sha(dec(e,'checked.sha256'))==e['receipt_sha256']==pr['receipt_sha256']and e['job']==pr['job'] and v['verdict']=='accepted'and v['ok'] and len(v['hypotheses'])==2
reds[e['target']]=2
for c in p['cases'].values():
 if c['subgoals']:assert c['target']not in reds;reds[c['target']]=c['subgoals']
 else:assert c['target']not in leaves;leaves.add(c['target'])
seen=set()
def walk(t):
 assert t not in seen;seen.add(t)
 if t in leaves:return {'target':t,'terminal':True}
 assert t in reds,t
 return {'target':t,'children':[walk(t+'.R1.H'+str(i))for i in range(1,reds[t]+1)]}
tree=walk(q['target']);assert seen==leaves|set(reds)
seal={'schema':'q7-triplea-H2H1H2-complete-parent-v1','root':q['target'],'original_internal_leaves':len(q['leaves']),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_receipts':new,'prior_0076_root':pr,'exact_tree':tree}
Path('hf-H2H1H2-complete-parent.json').write_text(json.dumps(seal,indent=2)+'\n'); print('closed',len(q['leaves']),len(leaves),len(reds))
