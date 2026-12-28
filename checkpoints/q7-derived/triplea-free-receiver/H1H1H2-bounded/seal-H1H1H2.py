import json, hashlib, gzip,base64
from pathlib import Path
p=json.load(open('hf-H1H1H2-plan.json'));q=json.load(open('wholeH1H1H2-prerequisites.json'))['groups']['H1H1H2'];a={}
for shard in p['shards']:
 s=json.load(open('hf-H1H1H2-'+shard+'-summary.json'));assert not s['failed']and not s['unsettled']
 for k,r in s['accepted'].items():
  e=json.load(open('hf-H1H1H2-'+shard+'-receipts/'+k+'.json'));assert hashlib.sha256(gzip.decompress(base64.b64decode(e['files']['checked.sha256']))).hexdigest()==r['receipt_sha256'];assert r['sha256']==p['cases'][k]['sha256'];a[k]=r|{'job':s['job']}
assert set(a)==set(p['cases'])
old=[]
for key,planpath,summarypaths,dirpaths in [('0005','hf-kai5-plan.json',['kai5-tripa_0005-summary.json'],['kai5-tripa_0005-receipts']),('0007','hf-0007-bounded-plan.json',['hf-0007-left-summary.json','hf-0007-right-summary.json'],['hf-0007-left-receipts','hf-0007-right-receipts'])]:
 pp=json.load(open(planpath)); scope=pp['original_groups']['tripa_'+key]; rr={}
 for sp,dp in zip(summarypaths,dirpaths):
  s=json.load(open(sp)); assert not s['failed']and not s['unsettled']
  for k,r in s['accepted'].items():
   e=json.load(open(dp+'/'+k+'.json'));assert hashlib.sha256(gzip.decompress(base64.b64decode(e['files']['checked.sha256']))).hexdigest()==r['receipt_sha256'];assert r['sha256']==pp['cases'][k]['sha256'];rr[k]=r|{'job':s['job']}
 assert set(rr)==set(scope);old.append((key,{k:pp['cases'][k]for k in scope},rr))
new=[('0011',{k:p['cases'][k]for k in p['original_groups']['tripa_0011']},{k:a[k]for k in p['original_groups']['tripa_0011']}),('0014',{k:p['cases'][k]for k in p['original_groups']['tripa_0014']},{k:a[k]for k in p['original_groups']['tripa_0014']})]
groups=old+new;closed={v['repair_'+key+'_00_00']['target']for key,v,r in groups};assert closed==set(q['conditional_missing'])
leaves=set(q['leaves'])-closed;assert leaves==set(q['cloud_sibling_receipts'])|{r['id']for r in q['local_sibling_receipts']}
reds={r['id'].removesuffix('.R1'):len(r['hypotheses'])for r in q['parent_reduction_receipts']}
for key,cases,receipts in groups:
 for v in cases.values():
  if v['subgoals']:reds[v['target']]=v['subgoals']
  else:leaves.add(v['target'])
seen=set()
def walk(n):
 assert n not in seen;seen.add(n)
 if n in leaves:return {'target':n,'terminal':True}
 assert n in reds,n
 return {'target':n,'children':[walk(n+'.R1.H'+str(i))for i in range(1,reds[n]+1)]}
tree=walk(q['target']);assert seen==leaves|set(reds)
out={'schema':'q7-triplea-H1H1H2-complete-parent-v1','root':q['target'],'original_internal_leaves':len(q['leaves']),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'accepted_exact_groups':{key:receipts for key,cases,receipts in groups},'exact_tree':tree}
Path('hf-H1H1H2-complete-parent.json').write_text(json.dumps(out,indent=2)+'\n');print(len(leaves),len(reds))
