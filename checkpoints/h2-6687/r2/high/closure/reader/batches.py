from pathlib import Path as P
import hashlib,re
def write(f,s):
 p=P(f)
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
groups=dict(A='1231 1221 127 409',B='40331 40332 40333 40334',C='40251',D='40252',E='40351 40352 40353',F='40111 40112',G='407')
plan={'1231':(12,31,[7,19,20,21,35,36,37,55,60]),'1221':(12,21,[7,11,22,24,25,26,41,42,60]),'127':(12,7,[11,19,20]),'409':(40,9,[17,24]),
'40331':(40,33,[34]),'40332':(40,33,[7,11]),'40333':(40,33,[25,38]),'40334':(40,33,[31]),
'40251':(40,25,[11,26,31]),'40252':(40,25,[7,14,35,38]),'40351':(40,35,[24]),'40352':(40,35,[7,11,37]),'40353':(40,35,[13,31]),
'40111':(40,11,[7,13,19,31]),'40112':(40,11,[21,55]),'407':(40,7,[24,31,47])}
graphfile=P('imports.tsv').read_bytes()
assert hashlib.sha256(graphfile).hexdigest()=='61342680b8020558b145197e9b1f6b5ced25698c0c3bc4388cb1aaab22def9d8'
dep={n:ds for n,x,*ds in (l.split() for l in graphfile.decode().splitlines())}
assert set(n for n in dep['FinalFive'] if n.endswith('Closed'))==set('P'+n+'Closed' for n in plan)
assert ' '.join(groups.values()).split()==list(plan)
def names(m,roots,source):
 need=set()
 def visit(n):
  if n in need:return
  need.add(n)
  for child in dep.get(n,[]):visit(child)
 for root in roots:visit(root)
 seq=[n for n in P('five.names').read_text().splitlines() if n in need]
 write(m+'.names',''.join(n+'\n' for n in seq))
 write(m+'.lean','module\npublic import BatchBase\n'+''.join('import '+n+'\n' for n in roots)+'\n'+bridge+source)
bridge='''private theorem changeEq (b : Bool) (l : List Bool) :
    Chunks.changes b l = SnakeCut.changes b l := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [Chunks.changes, SnakeCut.changes, ih]

private theorem equiv (r xs : List Nat) :
    Chunks.done r xs ↔ Higher.Fifth.Done r xs := by
  have h : Chunks.count = Higher.crossings := by
    funext p
    exact changeEq _ _
  unfold Chunks.done Chunks.ban
  rw [h]
  rfl

'''
def prop(t):
 a,b,v=plan[t]
 return f'Chunks.done [0, {a}, 48, {b}] {v}'
for k,ids in groups.items():
 s=''
 for t in ids.split():
  s+=f'public theorem port{t} : {prop(t)} :=\n  (equiv _ _).mpr Higher.checkedP{t}\n#print axioms port{t}\n'
 names('Batch'+k,['Fifth']+['P'+t+'Closed' for t in ids.split()],s)
 write('AuditBatch'+k+'.lean','module\npublic import BatchBase\nimport Batch'+k+'\n\n'+''.join(f'public theorem verified{t} : {prop(t)} := port{t}\n#print axioms verified{t}\n' for t in ids.split()))
# Keep the full predicate of each input. The private driver checks this join
# against the original declarations, without loading the sixteen large banks.
defs=''.join(f'    (h{x} : {prop(x)})\n' for x in plan)
terms=' '.join('h'+x for x in plan)
data=' '.join('port'+x for x in plan)
def un(x):return f'((equiv _ _).mp h{x})'
prod=['1231','1221','127','409',['4033',4],['4025',2],['4035',3],['4011',2],'407']
a='set_option maxHeartbeats 5000000\nset_option maxRecDepth 8192\nprivate theorem joined\n'+defs+'    : ¬ SnakeAllCrossings.CaseWitness 5 :=\n  Higher.fiveOfGroups\n'
for item in prod:
 if isinstance(item,str):a+='    '+un(item)+'\n'
 else:
  root,n=item
  a+='    (Higher.Fifth.combine'+root+' '+' '.join(un(root+str(j+1)) for j in range(n))+')\n'
api=P('ApiFive.lean').read_text()
for i,fn in enumerate(['fiveTriangle','fiveFork'],1):
 tp=api.split('public theorem '+fn+' : ',1)[1].split(' := (ofFive ',1)[0]
 a+=f'\npublic theorem apply_{fn}\n{defs}    : {tp} :=\n  (ofFive (joined {terms})).{i}\n#print axioms apply_{fn}\n'
names('BatchJoin',['CheckedJoins','FiveJoin','Subsets'],a)
app='module\npublic import Residual\nimport BatchJoin\n'+''.join('import Batch'+k+'\n' for k in groups)
z='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1'
for i,fn in enumerate(['fiveTriangle','fiveFork'],1):
 target=z+'_H1_R1.H'+str(i)
 app+=f'\npublic theorem {fn} : {target} :=\n  apply_{fn} {data}\n#oma_guard proof {fn} {target}\n#print axioms {fn}\n'
app+=f'''
public theorem fiveMinimum : {z}.H1 :=
  {z}_H1_R1.main fiveTriangle fiveFork fiveNoFork
#oma_guard proof fiveMinimum {z}.H1
#print axioms fiveMinimum
'''
write('JoinedFive.lean',app)
