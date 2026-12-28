from pathlib import Path
import json,hashlib,gzip,base64
def load(p):return json.load(open(p))
def dump(p,d):Path(p).write_text(json.dumps(d,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(e,k):return gzip.decompress(base64.b64decode(e['files'][k]))
A=load('activation-plan.json');Q=load('whole-H3-remaining-prerequisites.json')['groups'];Q.update(load('whole-H3H1-prerequisites.json')['groups'])
def verify(e,c,z,p):
 assert e['target']==c['target']==z['target']and e['sha256']==c['sha256']==z['sha256']and sha(dec(e,'checked.sha256'))==e['receipt_sha256']==z['receipt_sha256'];assert e['ordered_inputs']==[{'file':f,'sha256':p['pins'][f]['sha256']}for f in c['inputs']];v=json.loads(dec(e,'verdict.json'));assert v['verdict']=='accepted'and v['ok']and len(v.get('hypotheses',[]))==c['subgoals'];assert set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}
def collect(tag):
 p=load('hf-'+tag+'-plan.json');new={}
 for s,keys in p['shards'].items():
  f=Path('hf-'+tag+'-'+s+'-summary.json')
  if not f.exists():return None
  d=load(f)
  if set(d['accepted'])!=set(keys)or d['failed']or d['unsettled']:return None
  for k,z in d['accepted'].items():
   e=load('hf-'+tag+'-'+s+'-receipts/'+k+'.json');assert k not in new;verify(e,p['cases'][k],z,p);new[k]=z
 assert set(new)==set(p['cases'])
 return {g.removeprefix('tripa_'):({k:p['cases'][k]for k in ks},{k:new[k]for k in ks})for g,ks in p['original_groups'].items()}
def juan(k):
 f=Path('juanito-'+k+'-audit/INDEPENDENT-AUDIT.json')
 if not f.exists():return None
 j=load(f);t=j['original_target'];n=j.get('new_actual_receipts',j.get('actual_four_targets'));assert n and 'closed' in j['status'].lower()or k=='0170'and 'complete'in j['status']
 assert n['R1']['target']==t+'.R1';assert set(x['target']for name,x in n.items()if name!='R1')=={t+'.R1.H'+str(i)for i in range(1,len(n))}
 return ({name:{'target':t if name=='R1'else z['target'],'subgoals':len(n)-1 if name=='R1'else 0}for name,z in n.items()},j)
def kai(k):
 p=load('hf-kai5-plan.json');d=load('kai5-tripa_'+k+'-complete-parent.json');new=d['new_receipts'];assert d['all_verified']and not d['missing'];assert set(new)==set(p['original_groups']['tripa_'+k])
 for key,z in new.items():
  e=load('kai5-tripa_'+k+'-receipts/'+key+'.json');verify(e,p['cases'][key],z,p)
 return ({k:p['cases'][k]for k in new},new)
def close(tag,js,ks):
 groups=collect(tag)
 if groups is None:return
 for k in js:
  g=juan(k)
  if g is None:return
  groups[k]=g
 for k in ks:groups[k]=kai(k)
 q=Q[tag];root=q['target'];closed={A['cases']['tripa_'+k]['target']for k in groups};assert closed==set(q['conditional_missing'])
 leaves=set(q['leaves'])-closed;assert leaves==set(q['cloud_sibling_receipts'])|{x['id']for x in q['local_sibling_receipts']}
 reds={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in q['parent_reduction_receipts']}
 for k,(cases,_)in groups.items():
  for c in cases.values():
   if c['subgoals']:assert c['target']not in reds;reds[c['target']]=c['subgoals']
   else:assert c['target']not in leaves;leaves.add(c['target'])
 seen=set()
 def walk(t):
  assert t not in seen;seen.add(t)
  if t in leaves:return {'target':t,'terminal':True}
  assert t in reds,t
  return {'target':t,'children':[walk(t+'.R1.H'+str(i))for i in range(1,reds[t]+1)]}
 tree=walk(root);assert seen==leaves|set(reds)
 d={'schema':'q7-triplea-'+tag+'-complete-parent-v1','root':root,'original_internal_leaves':len(q['leaves']),'terminal_proofs':len(leaves),'reductions':len(reds),'all_verified':True,'missing':[],'original_40_credit':0,'prerequisites':q,'new_groups':{k:g[1]for k,g in groups.items()},'exact_tree':tree};dump('hf-'+tag+'-complete-parent.json',d);print(tag,'complete',len(q['leaves']),len(leaves),len(reds))
close('H3H3',['0170','0189','0193'],['0178'])
close('H3H4',['0213','0231'],['0226'])
close('H3H1',['0138','0147'],['0154'])
fs=['hf-H3H1-complete-parent.json','hf-0164-xl-complete-parent.json','hf-H3H3-complete-parent.json','hf-H3H4-complete-parent.json']
if not all(Path(f).exists()for f in fs):raise SystemExit('H3 exact outstanding seals '+str([f for f in fs if not Path(f).exists()]))
top=load('whole-TripleA-top-prerequisites.json');R=top['root']+'.R1.H3';children=[load(f)for f in fs];assert all(x['all_verified']and not x['missing']for x in children);roots={x.get('root',x.get('target')):x for x in children};assert set(roots)=={R+'.R1.H'+str(i)for i in range(1,5)}and sum(x['original_internal_leaves']for x in children)==103;assert len(top['H3_reduction']['hypotheses'])==4
d={'schema':'q7-triplea-H3-complete-major-v1','root':R,'original_internal_leaves':103,'terminal_proofs':sum(x['terminal_proofs']for x in children),'reductions':1+sum(x['reductions']for x in children),'all_verified':True,'missing':[],'original_40_credit':0,'outer_reduction':top['H3_reduction'],'child_seals':{t:{'original_internal_leaves':x['original_internal_leaves'],'terminal_proofs':x['terminal_proofs'],'reductions':x['reductions']}for t,x in roots.items()}}
dump('whole-H3-complete-major.json',d);print('H3 complete',103,d['terminal_proofs'],d['reductions'])
