import json, pathlib, hashlib, sys, gzip, base64
from pathlib import Path
base=Path(__file__).parent
p=json.load(open(base/'hf-kai5-plan.json')); prereq=json.load(open(base/'hf-kai5-prerequisites.json'))['groups']
for k in sys.argv[1:]:
 s='tripa_'+k; summ=json.load(open(base/f'kai5-{s}-summary.json')); assert not summ['failed'] and not summ['unsettled']
 cases=[p['cases'][x] for x in p['original_groups'][s]]; assert len(cases)==4 and cases[0]['subgoals']==3 and not any(x['subgoals'] for x in cases[1:]); orig=cases[0]['target']; assert {x['target'] for x in cases[1:]}=={orig+'.R1.H'+str(i) for i in range(1,4)}
 for key,record in summ['accepted'].items(): assert hashlib.sha256(gzip.decompress(base64.b64decode(json.load(open(base/f'kai5-{s}-receipts/{key}.json'))['files']['checked.sha256']))).hexdigest()==record['receipt_sha256']
 if k in prereq:
  q=prereq[k]; root=q['target']; assert orig in q['leaves']; leaves=set(q['leaves'])-{orig}; reds={r['id'].removesuffix('.R1'):len(r['hypotheses']) for r in q['parent_reduction_receipts']}; assert set(q['cloud_sibling_receipts'])|{x['target'] for x in q['local_sibling_receipts']}==leaves
 else: q=None;root=orig;leaves=set();reds={}
 leaves.update(x['target'] for x in cases[1:]);reds[orig]=3;seen=set()
 def walk(t):
  assert t not in seen;seen.add(t)
  if t in leaves:return {'target':t,'terminal':True}
  assert t in reds,t
  return {'target':t,'children':[walk(t+'.R1.H'+str(i)) for i in range(1,reds[t]+1)]}
 tree=walk(root);assert seen==leaves|set(reds)
 out={'schema':'q7-triplea-kai5-complete-tree-v1','root':root,'original_internal_leaf':s,'original_internal_leaves':len(q['leaves']) if q else 1,'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'job':summ['job'],'source_ref':p['source_ref'],'prerequisites':q,'new_receipts':summ['accepted'],'exact_tree':tree}
 f=base/f'kai5-{s}-complete-parent.json';f.write_text(json.dumps(out,indent=2)+'\n');print(k,len(leaves),len(reds),hashlib.sha256(f.read_bytes()).hexdigest())
