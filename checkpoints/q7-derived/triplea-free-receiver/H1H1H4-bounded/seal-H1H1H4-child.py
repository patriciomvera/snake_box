import json,hashlib,gzip,base64,sys
from pathlib import Path
p=json.load(open('hf-H1H1H4-plan.json'));q0=json.load(open('wholeH1H1H4-prerequisites.json'))['groups']['H1H1H4'];k=sys.argv[1];g='tripa_'+k;a={}
for shard in [s for s in p['shards']if s.startswith(k)]:
 s=json.load(open('hf-H1H1H4-'+shard+'-summary.json'));assert not s['failed']and not s['unsettled']
 for key,r in s['accepted'].items():
  e=json.load(open('hf-H1H1H4-'+shard+'-receipts/'+key+'.json'));assert hashlib.sha256(gzip.decompress(base64.b64decode(e['files']['checked.sha256']))).hexdigest()==r['receipt_sha256'];assert r['sha256']==p['cases'][key]['sha256'];a[key]=r|{'job':s['job']}
assert set(a)==set(p['original_groups'][g]);t=p['cases']['repair_'+k+'_00_00']['target'];root=t.rsplit('.R1.H',2)[0];q={'target':root,'leaves':[l for l in q0['leaves']if l.startswith(root+'.R1.')],'cloud_sibling_receipts':{l:r for l,r in q0['cloud_sibling_receipts'].items()if l.startswith(root+'.R1.')},'local_sibling_receipts':[r for r in q0['local_sibling_receipts']if r['id'].startswith(root+'.R1.')],'parent_reduction_receipts':[r for r in q0['parent_reduction_receipts']if r['id'].startswith(root+'.R1')],'conditional_missing':[l for l in q0['conditional_missing']if l.startswith(root+'.R1.')]}
assert q['conditional_missing']==[t] and len(q['leaves'])==4
leaves=set(q['leaves'])-{t};assert leaves==set(q['cloud_sibling_receipts'])|{r['id']for r in q['local_sibling_receipts']}
reds={r['id'].removesuffix('.R1'):len(r['hypotheses'])for r in q['parent_reduction_receipts']}
for key in a:
 c=p['cases'][key]
 if c['subgoals']:reds[c['target']]=c['subgoals']
 else:leaves.add(c['target'])
seen=set()
def walk(n):
 assert n not in seen;seen.add(n)
 if n in leaves:return {'target':n,'terminal':True}
 assert n in reds,n
 return {'target':n,'children':[walk(n+'.R1.H'+str(i))for i in range(1,reds[n]+1)]}
tree=walk(root);assert seen==leaves|set(reds)
out={'schema':'q7-triplea-'+k+'-complete-parent-v1','root':root,'original_internal_leaves':len(q['leaves']),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_receipts':a,'exact_tree':tree}
Path('hf-'+k+'-complete-parent.json').write_text(json.dumps(out,indent=2)+'\n');print(k,len(leaves),len(reds))
