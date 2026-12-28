import json, hashlib, gzip,base64
from pathlib import Path
p=json.load(open('hf-0007-bounded-plan.json'));q=json.load(open('whole0007-prerequisites.json'))['groups']['0007'];a={}
for side in ['left','right']:
 s=json.load(open('hf-0007-'+side+'-summary.json'));assert not s['failed']and not s['unsettled']
 for k,r in s['accepted'].items():
  e=json.load(open('hf-0007-'+side+'-receipts/'+k+'.json'));assert hashlib.sha256(gzip.decompress(base64.b64decode(e['files']['checked.sha256']))).hexdigest()==r['receipt_sha256'];assert r['sha256']==p['cases'][k]['sha256']; a[k]=r
assert set(a)==set(p['cases']);c=p['cases']['repair_0007_00_00'];t=c['target'];assert q['conditional_missing']==[t]
leaves=set(q['leaves'])-{t};assert leaves==set(q['cloud_sibling_receipts'])|{r['id']for r in q['local_sibling_receipts']}
reds={r['id'].removesuffix('.R1'):len(r['hypotheses'])for r in q['parent_reduction_receipts']}
for x in p['cases'].values():
 if x['subgoals']:reds[x['target']]=x['subgoals']
 else:leaves.add(x['target'])
seen=set()
def walk(n):
 assert n not in seen;seen.add(n)
 if n in leaves:return {'target':n,'terminal':True}
 assert n in reds,n
 return {'target':n,'children':[walk(n+'.R1.H'+str(i))for i in range(1,reds[n]+1)]}
tree=walk(q['target']);assert seen==leaves|set(reds)
out={'schema':'q7-triplea-0007-complete-parent-v1','root':q['target'],'original_internal_leaves':len(q['leaves']),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_receipts':a,'exact_tree':tree}
Path('hf-0007-complete-parent.json').write_text(json.dumps(out,indent=2)+'\n');print(len(leaves),len(reds))
