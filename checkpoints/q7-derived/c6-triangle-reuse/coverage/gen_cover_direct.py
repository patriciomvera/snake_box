"""Reproduce the original picked coverage structure using concrete archived
isometry/capacity witnesses. No new geometry classification or path search.
Avoid reducing the entire 720-entry permutation table inside kernel decide."""
from pathlib import Path
import json,itertools as I
gs=[7,9,11,25,33]
plans={n:json.load(open(f'private/source/tools/pick{n}.json'))for n in gs}
donors=[[0,12,48,n]for n in (7,21)]+[[0,40,48,n]+p for n in gs for p in plans[n][4]]
assert len(donors)==51
def enc(q):return sum(x*6**i for i,x in enumerate(q))
def expr(rec,D):
 tag=rec[0]
 if tag=='adj':
  assert any((a^b).bit_count()==1 for a,b in I.combinations(D,2));return 'Witness.adj'
 if tag=='cap':
  sub=rec[1];cd=sum(1<<D.index(v)for v in sub)
  assert all(v.bit_count()%2==rec[2]for v in sub)
  assert len({v^(1<<i)for v in sub for i in range(6)})>9+2*len(sub)
  return f'(Witness.cap {cd})'
 if tag=='same':dst=[0,40,48]+rec[1:4];q=tuple(range(6));v=0
 else:
  dst=[0,12,48,rec[1]]if tag=='old' else [0,40,48]+rec[1:4]
  q=tuple(rec[-2]);v=rec[-1]
 assert set(dst)<={sum(((x>>q[i])&1)<<i for i in range(6))^v for x in D},(rec,D,dst)
 return f'(Witness.iso {enc(q)} {enc(tuple(q.index(i)for i in range(6)))} {v} {donors.index(dst)})'
for n,(r,ys,skip,cuts,reps,ps)in plans.items():
 # Dedicated proof module per line keeps memory and elaboration bounded.
 ns=f'TriangleCoverG{n}';P=Path('cover-direct');P.mkdir(exist_ok=True);idx={(x,y):rec for x,y,rec in ps}
 def header(mod):
  return f'''import TriangleCoverPicked
import TriangleCoverDat
namespace {mod}
open Wedge Higher TriangleCover TriangleCoverDat
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
'''
 for x in skip:
  mod=f'{ns}Line{x}';s=header(mod)
  s+=f'''theorem line (h : ∀ i : Fin donors.size, Banned 6 donors[i]) : ∀ y ∈ {skip}, {x}<y → Banned 6 ({r}++[{x},y]) := by
  intro y hy lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with '''+'|'.join(['rfl']*len(skip))+'\n'
  for y in skip:
   if y<=x:s+='  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)\n'
   else:
    rec=['adj']if (x^y).bit_count()==1 else idx[x,y]
    s+=f'  · exact soundWitness donors h _ {expr(rec,r+[x,y])} (by decide +kernel)\n'
  s+=f'end {mod}\n'
  (P/f'{mod}.lean').write_text(s)
 mod=f'{ns}Singles';s=header(mod)
 s+=f'''theorem single (h : ∀ i : Fin donors.size, Banned 6 donors[i]) :
    ∀ x ∈ {ys}, x ∉ {skip} → Banned 6 ({r}++[x]) := by
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with '''+'|'.join(['rfl']*len(ys))+'\n'
 for x in ys:
  if x in skip:s+='  · exact False.elim (hn (by decide))\n'
  else:s+=f'  · exact soundWitness donors h _ {expr(cuts[str(x)],r+[x])} (by decide +kernel)\n'
 s+=f'end {mod}\n';(P/f'{mod}.lean').write_text(s)
 s=''.join(f'import {ns}Line{x}\n'for x in skip)+f'import {mod}\n'+f'''namespace {ns}
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := {r}
def eligible : List Nat := {ys}
def skip : List Nat := {skip}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) → x.val ∈ eligible := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root := by
  apply finishPicked root eligible skip rfl coverage ({mod}.single h)
  intro x hx
  simp only [skip,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with '''+'|'.join(['rfl']*len(skip))+'\n'
 for x in skip:s+=f'  · exact {ns}Line{x}.line h\n'
 s+=f'end {ns}\n#print axioms {ns}.cover\n'
 (P/f'{ns}.lean').write_text(s)
 print(n,len(skip),len(ys)-len(skip),len(ps),'source bytes',sum(x.stat().st_size for x in P.glob(f'{ns}*.lean')))
