from pathlib import Path
import json
def load(p):return json.load(open(p))
def dump(p,d):Path(p).write_text(json.dumps(d,indent=2)+'\n')
m=load('H4-existing-closure-maps.json');j=load('juanito-0245-audit/INDEPENDENT-AUDIT.json');meta=load('juanito-H4-COMPLETE-CLOSURE.json');q=m['H4.H1-sole245-closure-map.json'];prior=q['prior_exact_prerequisites'];root=meta['branch_target'];assert meta['status']=='CLOSED_28_OF_28'and meta['total_original_leaves']==28;assert j['status'].startswith('Exact original-internal leaf closed') and j['original_target']==q['sole_remaining']['target'] and len(j['new_actual_receipts'])==5
closed={x['target']for x in q['new_completed_original_leaves'].values()}|{j['original_target']};assert closed==set(prior['conditional_missing']);leaves=set(prior['leaves'])-closed;assert leaves==set(prior['cloud_sibling_receipts'])|{x['id']for x in prior['local_sibling_receipts']}
reds={x['id'].removesuffix('.R1'):len(x['hypotheses'])for x in prior['parent_reduction_receipts']};seen=set()
def walk(t):
 assert t not in seen;seen.add(t)
 if t in leaves:return {'target':t,'accepted_original_internal_leaf':True}
 if t in closed:return {'target':t,'complete_verified_subtree':True}
 assert t in reds,t
 return {'target':t,'children':[walk(t+'.R1.H'+str(i))for i in range(1,reds[t]+1)]}
tree1=walk(q['target']);assert seen==leaves|closed|set(reds) and len(leaves|closed)==15
outer=m['H4-outer-root-accepted-reduction.json'];assert outer['target']==root+'.R1' and outer['actual_verdict']['ok'] and outer['actual_verdict']['verdict']=='accepted'and len(outer['actual_verdict']['hypotheses'])==4
children=[{'target':q['target'],'original_internal_leaves':15,'complete_tree':tree1,'prior_complete_subtrees':q['new_completed_original_leaves'],'final_0245':j}]
for i,n in [(2,4),(3,3),(4,6)]:
 d=m['H4.H'+str(i)+'-complete-closure.json'];assert d['status'].startswith('CLOSED')and d['target']==root+'.R1.H'+str(i)and len(d['prerequisites']['leaves'])==n
 children.append({'target':d['target'],'original_internal_leaves':n,'verified_prior_complete_tree':d})
assert [x['target']for x in children]==[root+'.R1.H'+str(i)for i in range(1,5)]and sum(x['original_internal_leaves']for x in children)==28
h4={'schema':'q7-triplea-H4-complete-major-v1','root':root,'original_internal_leaves':28,'all_verified':True,'missing':[],'original_40_credit':0,'outer_reduction':outer,'children':children,'prior_immutable_ref':'2547ebaa3102de795fab453e279ba7ef37ab181e','final_0245_receipt_ref':'7a9d8d6c7a7de5f2d1b4143dbf2421fa30925b40'}
dump('whole-H4-complete-major.json',h4);print('H4 exact complete28')
top=load('whole-TripleA-top-prerequisites.json');R=top['root'];assert len(top['top_reduction']['hypotheses'])==4
fs=['whole-H1-complete-major.json','whole-H2-complete-major.json','whole-H3-complete-major.json','whole-H4-complete-major.json']
if not all(Path(f).exists()for f in fs):raise SystemExit('Only exact major seal still pending '+str([f for f in fs if not Path(f).exists()]))
cs=[load(f)for f in fs];assert all(x['all_verified']and not x['missing']for x in cs);assert [x['root']for x in cs]==top['exact_expected_major_children'];assert [x['original_internal_leaves']for x in cs]==top['expected_original_internal_leaves']and sum(x['original_internal_leaves']for x in cs)==264
d={'schema':'q7-triplea-complete-root-v1','root':R,'original_internal_leaves':264,'all_verified':True,'missing':[],'original_40_credit':0,'accepted_top_reduction':top['top_reduction'],'major_children':[{'target':x['root'],'original_internal_leaves':x['original_internal_leaves'],'complete_child_seal_file':f}for x,f in zip(cs,fs)],'status':'Complete exact TripleA original internal root; no unverified hypotheses remain. Fixed40 original C7 credit requires its separate outer proof tree.'}
dump('whole-TripleA-complete-root.json',d);print('FULL TripleA',264)
