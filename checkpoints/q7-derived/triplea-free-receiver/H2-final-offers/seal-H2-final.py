from pathlib import Path
import json,hashlib,gzip,base64
def load(p):return json.load(open(p))
def dump(p,d):Path(p).write_text(json.dumps(d,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(e,k):return gzip.decompress(base64.b64decode(e['files'][k]))
P=load('hf-H2-final-offers-plan.json');q=load('whole-H2-remaining-prerequisites.json')['groups'];A=load('activation-plan.json')
def get_group(k):
 ks=set(P['original_groups']['tripa_'+k]);new={}
 for s,keys in P['shards'].items():
  if not set(keys)&ks:continue
  f=Path('hf-H2-final-offers-'+s+'-summary.json')
  if not f.is_file():return None
  d=load(f)
  if not set(keys)<=set(d['accepted']):return None
  for key,z in d['accepted'].items():
   e=load('hf-H2-final-offers-'+s+'-receipts/'+key+'.json');c=P['cases'][key]
   assert e['target']==c['target']==z['target']and e['sha256']==c['sha256']==z['sha256']and sha(dec(e,'checked.sha256'))==e['receipt_sha256']==z['receipt_sha256']
   assert e['ordered_inputs']==[{'file':f,'sha256':P['pins'][f]['sha256']}for f in c['inputs']];v=json.loads(dec(e,'verdict.json'));assert v['verdict']=='accepted'and v['ok']and len(v.get('hypotheses',[]))==c['subgoals'];new[key]=z
 assert set(new)==ks
 return ({key:P['cases'][key]for key in new},new)
def juan(k):
 j=load('juanito-'+k+'-audit/INDEPENDENT-AUDIT.json');t=j['original_target'];n=j['new_three_receipts']if k=='0108'else j['new_actual_receipts'];assert (j['status'].startswith('0108 and entire three-leaf original-internal parent closed')if k=='0108'else j['status'].startswith('Exact original-internal leaf closed')) and n['R1']['target']==t+'.R1'
 assert set(v['target']for k,v in n.items()if k!='R1')=={t+'.R1.H'+str(i)for i in range(1,len(n))}
 return ({k:{'target':t if k=='R1'else v['target'],'subgoals':len(n)-1 if k=='R1'else 0}for k,v in n.items()},j)
def build(root,leaves,reds):
 seen=set()
 def walk(t):
  assert t not in seen;seen.add(t)
  if t in leaves:return {'target':t,'terminal':True}
  assert t in reds,t
  return {'target':t,'children':[walk(t+'.R1.H'+str(i))for i in range(1,reds[t]+1)]}
 tree=walk(root);assert seen==leaves|set(reds);return tree
def seal(name,root,prior,groups):
 if prior:
  closed={A['cases']['tripa_'+k]['target']for k in groups};assert closed==set(prior['conditional_missing'])
  leaves=set(prior['leaves'])-closed;assert leaves==set(prior['cloud_sibling_receipts'])|{x['id']for x in prior['local_sibling_receipts']}
  reds={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in prior['parent_reduction_receipts']}
 else:leaves=set();reds={}
 for k,(cases,_)in groups.items():
  for c in cases.values():
   if c['subgoals']:assert c['target']not in reds;reds[c['target']]=c['subgoals']
   else:assert c['target']not in leaves;leaves.add(c['target'])
 tree=build(root,leaves,reds)
 out={'schema':'q7-triplea-'+name+'-complete-parent-v1','root':root,'original_internal_leaves':len(prior['leaves'])if prior else 1,'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':prior,'new_groups':{k:x[1]for k,x in groups.items()},'exact_tree':tree};dump(name+'-complete-parent.json',out);print(name,'complete',out['original_internal_leaves'],len(leaves),len(reds))
for k,name in [('0083','hf-H2H1H3'),('0116','hf-H2H2H3'),('0099','hf-H2H2H2')]:
 g=get_group(k)
 if not g:continue
 if k=='0083':seal(name,q['H2H1H3']['target'],q['H2H1H3'],{k:g})
 elif k=='0116':seal(name,A['cases']['tripa_'+k]['target'],None,{k:g})
 else:seal(name,q['H2H2H2']['target'],q['H2H2H2'],{k:g,**{j:juan(j)for j in ['0101','0108','0110']}})
required=['juanito-0063-complete-parent.json','hf-H2H1H2-complete-parent.json','hf-H2H1H3-complete-parent.json','juanito-H2H2H1-complete-parent.json','hf-H2H2H2-complete-parent.json','hf-H2H2H3-complete-parent.json','kai5-tripa_0118-complete-parent.json','xl4-H2H3-complete-parent.json']
if not all(Path(f).exists()for f in required):raise SystemExit('H2 pending complete seals: '+str([f for f in required if not Path(f).exists()]))
h=load('whole-H2-root-prerequisites.json');R=h['root'];children=[load(f)for f in required];assert all(x['all_verified']and not x['missing']for x in children);roots={x.get('root',x.get('target')):x for x in children};red={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in h['parent_reductions']};direct={x['target']for x in h['direct_terminal_receipts']};seen=set()
def bind(t):
 assert t not in seen;seen.add(t)
 if t in roots:
  x=roots[t];return {'target':t,'complete_child':True,'original_internal_leaves':x['original_internal_leaves'],'terminal_proofs':x['terminal_proofs'],'reductions':x['reductions']}
 if t in direct:return {'target':t,'terminal':True}
 assert t in red,t;return {'target':t,'children':[bind(t+'.R1.H'+str(i))for i in range(1,red[t]+1)]}
tree=bind(R);assert seen==set(roots)|direct|set(red)
n=sum(x['original_internal_leaves']for x in children)+len(direct);assert n==72
out={'schema':'q7-triplea-H2-complete-major-v1','root':R,'original_internal_leaves':n,'terminal_proofs':sum(x['terminal_proofs']for x in children)+len(direct),'reductions':sum(x['reductions']for x in children)+len(red),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':h,'child_seals':{t:{'original_internal_leaves':x['original_internal_leaves'],'terminal_proofs':x['terminal_proofs'],'reductions':x['reductions']}for t,x in roots.items()},'exact_tree':tree}
dump('whole-H2-complete-major.json',out);print('H2 complete',n,out['terminal_proofs'],out['reductions'])
