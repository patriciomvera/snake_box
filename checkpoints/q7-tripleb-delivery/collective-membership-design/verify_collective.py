import pathlib,json,re,sys
sys.path.insert(0,'..')
from decode import parse_tree,get_tree,flatten_program,res,decode,sha
from split import proof_hyps
cfg=json.loads(pathlib.Path('smallest-input.json').read_text());meta=json.loads(pathlib.Path('collective-parent-meta.json').read_text());s=pathlib.Path('collective-parent.lean').read_text();parent=pathlib.Path('smallest-parent.lean').read_text();assert sha(s.encode())==meta['sha256'] and len(s.encode())==meta['bytes']
block=s[s.index('namespace TripleBCollective'):s.index('end TripleBCollective')];defs={}
for name,b in re.findall(r'^private def (st[A-Z]+) : Replay.Store := (.+)$',block,re.M):defs[name]=parse_tree(b,defs)
tree=parse_tree(re.search(r'^def s0 : Store := (.+)$',block,re.M)[1],defs)
depth,n=map(int,re.search(r'^private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg (\d+) \(ReplayFast.evenMask (\d+)\)',block,re.M).groups())
prog=flatten_program(re.search(r'^private def pr : ReplayFast.Prog := (.+)$',block,re.M)[1]);mask=((1<<(128*n))-1)//3
slots={};touched=set();oldroots={}
def get(i):
 assert i<4**depth and i<8192
 if i in slots:return slots[i]
 touched.add(i);return get_tree(tree,i)
acc=get(0);steps=0
for t in prog:
 tag=t&3;i=t>>2
 if not tag:assert t==0;continue
 if tag==1:acc=get(i)
 elif tag==2:acc=res(acc,get(i),mask)[0];steps+=1
 else:slots[i]=acc
assert steps==meta['actual_collective_steps']
out=re.search(r'^private theorem outputs_ok : (\[.*?\]) = (\[.*?\]) := by rfl$',block,re.M);ids=list(map(int,re.findall(r'ReplayFast.get4 done.1 (\d+)',out[1])));masks=[int(x,16)for x in re.findall(r'0x[0-9a-f]+',out[2])]
assert ids==meta['output_slots'] and [hex(x)for x in masks]==meta['output_masks'] and [get(i)for i in ids]==masks
# Independent original exact target masks and physical premise alignment.
for i,k in enumerate(cfg['children'],1):
 orig=pathlib.Path('samples')/(sha(k.encode())[:20]+'.lean');d=decode(orig.read_text());assert d['goal']==masks[i-1]
 body,_=proof_hyps(parent,i)
 assert ('private theorem collectiveBranch'+str(i)+' :\n'+body+' := by')in s
main=re.search(r'^theorem main : H1 → H2 → (.+) := by',parent,re.M);assert ('theorem OMA.solution : '+main[1]+' := by')in s
assert s.splitlines()[0]==parent.splitlines()[0] and len(re.findall(r'^theorem OMA.solution',s,re.M))==1
print(json.dumps({'actual_text_tokens':len(prog),'actual_resolution_steps':steps,'actual_touched_initial_slots':len(touched),'actual_output_slots':ids,'exact_masks':[hex(x)for x in masks],'original_target_and_both_child_premises_exact':True,'one_global_OMA_solution':True}))

