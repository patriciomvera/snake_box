from pathlib import Path
import json,hashlib,gzip,base64
P=json.load(open('activation-plan.json')); q=json.load(open('wholeH1H1H4-prerequisites.json'))['groups']['H1H1H4']; r=q['target']
old=json.load(open('sole0028-complete-parent.json'));assert old['all_verified']and not old['missing'];g28=old['new_receipts']['accepted'];p28=json.load(open('sole-0028-plan.json'))
assert set(g28)==set(p28['cases']);groups={}
def verify_r(rec,fn,case):
 e=json.load(open(fn));assert hashlib.sha256(gzip.decompress(base64.b64decode(e['files']['checked.sha256']))).hexdigest()==rec['receipt_sha256'] and rec['sha256']==case['sha256'] and rec['target']==case['target'];assert set(rec['axioms'])<={'propext','Classical.choice','Quot.sound'}
for key,rec in g28.items():verify_r(rec,'sole0028-final-receipts/'+key+'.json',p28['cases'][key])
groups['0028']=(p28['cases'],g28)
p=json.load(open('hf-H1H1H4-plan.json'))
for k in ['0036','0042']:
 seal=json.load(open('hf-'+k+'-complete-parent.json'));assert seal['all_verified']and not seal['missing'];new=seal['new_receipts'];assert set(new)==set(p['original_groups']['tripa_'+k]);cases={key:p['cases'][key]for key in new}
 for key,rec in new.items():
  f=next(Path('.').glob('hf-H1H1H4-'+k+'_*-receipts/'+key+'.json'));verify_r(rec,f,cases[key])
 groups[k]=(cases,new)
# The final 0044 independent audit must already have actual successful raw receipts. No hypothetical output.
j=json.load(open('juanito-0044-audit/INDEPENDENT-AUDIT.json'));t=j['original_target'];assert t in q['conditional_missing'] and j['status'].startswith('Exact original-internal leaf closed')
n=j['new_actual_receipts'];assert n['R1']['target']==t+'.R1';assert set(z['target']for k,z in n.items()if k!='R1')=={t+'.R1.H'+str(i)for i in range(1,len(n))}
c44={k:{'target':t if k=='R1'else z['target'],'sha256':z['sha256'],'subgoals':len(n)-1 if k=='R1'else 0}for k,z in n.items()};groups['0044']=(c44,n)
closed=set()
for k,(cases,receipts)in groups.items():
 target=P['cases']['tripa_'+k]['target'];assert sum(x['target']==target and x['subgoals']>0 for x in cases.values())==1;closed.add(target)
assert closed==set(q['conditional_missing'])
leaves=set(q['leaves'])-closed;assert leaves==set(q['cloud_sibling_receipts'])|{x['id']for x in q['local_sibling_receipts']}
reds={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in q['parent_reduction_receipts']}
for k,(cases,receipts)in groups.items():
 for c in cases.values():
  if c['subgoals']:reds[c['target']]=c['subgoals']
  else:leaves.add(c['target'])
seen=set()
def walk(n):
 assert n not in seen;seen.add(n)
 if n in leaves:return {'target':n,'terminal':True}
 assert n in reds,n
 return {'target':n,'children':[walk(n+'.R1.H'+str(i))for i in range(1,reds[n]+1)]}
tree=walk(r);assert seen==leaves|set(reds)
full={'schema':'q7-triplea-H1H1H4-complete-parent-v1','root':r,'original_internal_leaves':18,'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_groups':{k:receipts for k,(cases,receipts)in groups.items()},'exact_tree':tree}
Path('hf-H1H1H4-complete-parent.json').write_text(json.dumps(full,indent=2)+'\n')
# Assemble complete H1 from strictly sealed child roots and already accepted direct terminal/reductions.
h=json.load(open('whole-H1-root-prerequisites.json'));R=h['root'];children=[json.load(open(k))for k in ['hf-H1H1H2-complete-parent.json','juanito-H1H1H3-complete-parent.json','hf-H1H1H4-complete-parent.json','hf-0052-fallback3-complete-parent.json','xl4-0059-complete-parent.json']]
assert all(x['all_verified']and not x['missing']for x in children)
roots={x.get('root',x.get('target')):x for x in children}; Red={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in h['parent_reductions']}; direct={h['local_terminal']['id'],h['cloud_terminal']['target']};vis=set()
def bind(t):
 assert t not in vis;vis.add(t)
 if t in roots:
  x=roots[t];return {'target':t,'complete_child':True,'original_internal_leaves':x['original_internal_leaves'],'terminal_proofs':x['terminal_proofs'],'reductions':x['reductions']}
 if t in direct:return {'target':t,'terminal':True}
 assert t in Red,t
 return {'target':t,'children':[bind(t+'.R1.H'+str(i))for i in range(1,Red[t]+1)]}
tree2=bind(R);assert vis==set(roots)|direct|set(Red)
total=sum(x['original_internal_leaves']for x in children)+len(direct);assert total==61
H1={'schema':'q7-triplea-H1-complete-major-v1','root':R,'original_internal_leaves':total,'terminal_proofs':sum(x['terminal_proofs']for x in children)+len(direct),'reductions':sum(x['reductions']for x in children)+len(Red),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':h,'child_seals':{t:{'original_internal_leaves':x['original_internal_leaves'],'terminal_proofs':x['terminal_proofs'],'reductions':x['reductions']}for t,x in roots.items()},'exact_tree':tree2}
Path('whole-H1-complete-major.json').write_text(json.dumps(H1,indent=2)+'\n');print('H1H1H4',len(leaves),len(reds),'H1',total,H1['terminal_proofs'],H1['reductions'])
