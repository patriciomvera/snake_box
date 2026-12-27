"""Re-express all original geometry plan entries as a finite compact checked
isometry/capacity table. No search: exact original plan witnesses only."""
import json,itertools as I
from pathlib import Path
groups=[7,9,11,25,33]
plans={n:json.load(open(f'private/source/tools/plan{n}.json'))for n in groups}
donors=[[0,12,48,n]for n in (7,21)]+[[0,40,48,n]+p for n in groups for p in plans[n][2]]
assert len(donors)==51
perms=list(I.permutations(range(6)))
def code(q):return sum(x*6**i for i,x in enumerate(q))
pairs=[(code(q),code(tuple(q.index(i)for i in range(6))))for q in perms]
data=f'import TriangleCoverBase\nnamespace TriangleCoverDat\ndef donors : Array (List Nat) := #['+','.join(str(d)for d in donors)+']\ndef perms : Array (Nat × Nat) := #['+','.join(str(p)for p in pairs)+']\nend TriangleCoverDat\n'
Path('TriangleCoverDat.lean').write_text(data)
for n,(root,ys,reps,ps)in plans.items():
 matrix=[[0 for y in ys]for x in ys]
 for x,y,rec in ps:
  D=root+[x,y]
  tag=rec[0]
  if tag=='adj':
   cd=0;assert any((a^b).bit_count()==1 for a,b in I.combinations(D,2))
  elif tag=='cap':
   sub=rec[1];cd=sum(1<<D.index(v)for v in sub);assert cd and cd<64
   assert all(v.bit_count()%2==rec[2]for v in sub)
   assert len({v^(1<<i)for v in sub for i in range(6)})>9+2*len(sub)
  else:
   if tag=='same':dst=[0,40,48]+rec[1:4];q=tuple(range(6));v=0
   else:
    if tag=='old':dst=[0,12,48,rec[1]]
    else:dst=[0,40,48]+rec[1:4]
    q=tuple(rec[-2]);v=rec[-1]
   pi=perms.index(q);di=donors.index(dst)
   assert set(dst)<={sum(((x>>q[i])&1)<<i for i in range(6))^v for x in D},(n,x,y,rec,D,dst)
   cd=64+di+51*v+51*64*pi
  i,j=ys.index(x),ys.index(y);matrix[i][j]=cd
  matrix[j][i]=(cd&15)|((cd&16)<<1)|((cd&32)>>1) if tag=="cap" else cd
 s=f'''import TriangleCoverDat
namespace TriangleCoverG{n}
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := {root}
def cand : Array Nat := #['''+','.join(map(str,ys))+']\ndef witness : Array (Array Nat) := #[\n'+',\n'.join('#['+','.join(map(str,r))+']'for r in matrix)+'''
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
ROWS_PLACEHOLDER
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
'''+f'end TriangleCoverG{n}\n#print axioms TriangleCoverG{n}.cover\n'
 rows=''
 for i in range(len(ys)):
  rows+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem row{i} : rowOK perms donors root cand witness {i} = true := by decide +kernel\n'
 rows+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by\n  intro i\n'
 rows+=f'  have bound : i.val < {len(ys)} := i.isLt\n'
 rows+='  have cases : '+' ∨ '.join(f'i.val={i}'for i in range(len(ys)))+' := by omega\n'
 rows+='  rcases cases with '+'|'.join(['h']*len(ys))+'\n'
 for i in range(len(ys)):rows+=f'  · simpa [h] using row{i}\n'
 s=s.replace('ROWS_PLACEHOLDER',rows.rstrip())
 Path(f'TriangleCoverG{n}.lean').write_text(s)
 print(n,len(ps),'exact table entries',len(s.encode()))
