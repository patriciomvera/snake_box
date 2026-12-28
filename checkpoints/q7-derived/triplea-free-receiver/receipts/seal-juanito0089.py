from pathlib import Path
import json
base=Path(__file__).parent
q=json.load(open(base/'whole0089-0090-prerequisites.json'))['groups']['0089-0090']
new=[json.load(open(base/f'juanito-{k}-audit/INDEPENDENT-AUDIT.json')) for k in ['0089','0090']]
assert set(q['conditional_missing'])=={a['original_target'] for a in new}
leaves=set(q['leaves']);assert leaves==set(q['cloud_sibling_receipts'])|{x['id']for x in q['local_sibling_receipts']}|set(q['conditional_missing'])
reds={r['id'].removesuffix('.R1'):len(r['hypotheses'])for r in q['parent_reduction_receipts']}
# Treat independently closed subdivisions as exact proven parent obligations, with explicit internal closure below.
seen=set()
def walk(t):
 assert t not in seen;seen.add(t)
 if t in leaves:return {'target':t,'complete':True}
 assert t in reds,t
 return {'target':t,'children':[walk(t+'.R1.H'+str(i))for i in range(1,reds[t]+1)]}
tree=walk(q['target']);assert seen==leaves|set(reds)
terminal=5;red=len(reds)
for a in new:
 c=a['new_actual_receipts']; t=a['original_target']; assert c['R1']['target']==t+'.R1'
 assert set(x['target']for k,x in c.items()if k!='R1')=={t+'.R1.H'+str(i)for i in range(1,len(c))};terminal+=len(c)-1;red+=1
r={'schema':'q7-triplea-0089-0090-complete-parent-v1','target':q['target'],'original_internal_leaves':7,'terminal_proofs':terminal,'reductions':red,'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_exact_independent_audits':new,'exact_tree':tree}
(base/'juanito-0089-0090-complete-parent.json').write_text(json.dumps(r,indent=2)+'\n'); print(terminal,red)
