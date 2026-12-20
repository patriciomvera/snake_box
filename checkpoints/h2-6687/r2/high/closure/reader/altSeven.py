"""Generate the 12 typed adapters in four disjoint import jobs if required."""
from batches import *
pairs=dict(l.split(' ',1) for l in P('pairs.txt').read_text().splitlines())
assert len(pairs)==12
def key(t):return ('V' if t=='36a33' else 'U')+t
assert set(n for n in dep['FinalSeven'] if n.endswith('Closed'))=={key(t)+'Closed' for t in pairs}
def pred(t):
 r,s=pairs[t].split('] [')
 return f'(∀ pair ∈ ([{s} : List (Nat × Nat)), Chunks.ban 7 ({r}] ++ [pair.1,pair.2]))'
def sub(m,imps,src):
 need=set()
 def walk(n):
  if n in need:return
  need.add(n)
  for v in dep.get(n,[]):walk(v)
 for t in imps:walk(t)
 write(m+'.names',''.join(n+'\n' for n in P('seven.names').read_text().splitlines() if n in need))
 p=bridge.split('private theorem equiv')[0]+'''private theorem both (r : List Nat) (ps : List (Nat × Nat)) :
    (∀ pair ∈ ps, Chunks.ban 7 (r ++ [pair.1,pair.2])) ↔ Higher.Seven.Done r ps := by
  have h : Chunks.count = Higher.crossings := by
    funext p
    exact changeEq _ _
  unfold Chunks.ban
  rw [h]
  rfl

'''
 write(m+'.lean','module\npublic import BatchBase\n'+''.join('import '+i+'\n' for i in imps)+'\n'+p+src)
for z,v in enumerate(['24','36','20','60'],1):
 m='BatchY'+str(z)
 group=[k for k in pairs if k.startswith(v+'a')]
 sub(m,['Cover']+[key(t)+'Closed' for t in group],''.join(f'public theorem pair{t} : {pred(t)} :=\n  (both _ _).mpr Higher.checked{key(t)}\n#print axioms pair{t}\n' for t in group))
 write('Audit'+m+'.lean','module\npublic import BatchBase\nimport '+m+'\n'+''.join(f'public theorem verified{t} : {pred(t)} := pair{t}\n#print axioms verified{t}\n' for t in group))
defs=''.join(f'    (h{k} : {pred(k)})\n' for k in pairs)
a='set_option maxHeartbeats 5000000\nset_option maxRecDepth 8192\nprivate theorem solve\n'+defs+'    : ¬ SnakeAllCrossings.CaseWitness 7 :=\n  Higher.Seven.allSeven Higher.banTightTriple Higher.banTightB\n'+''.join(f'    ((both {pairs[k]}).mp h{k})\n' for k in pairs)
api=P('ApiSeven.lean').read_text()
app='module\npublic import Residual\nimport BatchYJoin\n'+''.join('import BatchY'+str(k)+'\n' for k in range(1,5))
app+='set_option maxHeartbeats 5000000\nset_option maxRecDepth 8192\n'
for i,fn in enumerate(['sevenRepeated','sevenDistinct'],1):
 tp=api.split('public theorem '+fn+' : ',1)[1].split(' := (ofSeven ',1)[0]
 a+=f'\npublic theorem apply_{fn}\n{defs}    : {tp} :=\n  (ofSeven (solve '+ ' '.join('h'+k for k in pairs)+f')).{i}\n#print axioms apply_{fn}\n'
 target='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H'+str(i)+'_R1.H2'
 app+=f'public theorem {fn} : {target} :=\n  apply_{fn} '+' '.join('pair'+k for k in pairs)+f'\n#oma_guard proof {fn} {target}\n#print axioms {fn}\n'
sub('BatchYJoin',['AllSeven','FinalTriples','CheckedJoins'],a)
app+='public theorem sevenMinimum : '+api.split('public theorem sevenMinimum : ')[1]
write('JoinedSeven.lean',app)
