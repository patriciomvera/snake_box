import json, pathlib, hashlib, sys, gzip, base64
from pathlib import Path
base=Path(__file__).parent
p=json.load(open(base/'hf-xl4-j1-plan.json'))
mode=sys.argv[1]
keys=['0059'] if mode=='0059' else ['0121','0125','0127'];q=json.load(open(base/('nearest-sole-prerequisites.json' if mode=='0059' else 'hf-priority8-extra-prerequisites.json')))['groups'][mode if mode=='0059' else 'H2H3']
new={}
for k in keys:
 s='tripa_'+k;summary=json.load(open(base/f'hf-xl4-{s}-summary.json'))
 assert not summary['failed'] and not summary['unsettled']
 r=summary['accepted'][s];entry=json.load(open(base/f'hf-xl4-{s}-receipts/{s}.json'))
 assert hashlib.sha256(gzip.decompress(base64.b64decode(entry['files']['checked.sha256']))).hexdigest()==r['receipt_sha256']
 assert p['cases'][s]['target']==r['target'];new[r['target']]=r|{'job':summary['job']}
 assert set(r['axioms']) <= {'propext','Classical.choice','Quot.sound'}
leaves=set(q['leaves']);assert set(new)==set(q['conditional_missing']);assert set(q['cloud_sibling_receipts'])|{x['id'] for x in q['local_sibling_receipts']}|set(new)==leaves
reds={r['id'].removesuffix('.R1'):len(r['hypotheses']) for r in q['parent_reduction_receipts']};seen=set()
def walk(t):
 assert t not in seen;seen.add(t)
 if t in leaves:return {'target':t,'terminal':True}
 assert t in reds,t
 return {'target':t,'children':[walk(t+'.R1.H'+str(i)) for i in range(1,reds[t]+1)]}
tree=walk(q['target']);assert seen==leaves|set(reds)
out={'schema':'q7-triplea-xl4-complete-parent-v1','root':q['target'],'original_internal_leaves':len(leaves),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'source_ref':p['source_ref'],'prerequisites':q,'new_receipts':new,'exact_tree':tree}
f=base/f'xl4-{mode}-complete-parent.json'; f.write_text(json.dumps(out,indent=2)+'\n');print(mode,len(leaves),len(reds),hashlib.sha256(f.read_bytes()).hexdigest())
