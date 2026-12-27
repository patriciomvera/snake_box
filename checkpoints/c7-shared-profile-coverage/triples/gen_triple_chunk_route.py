"""Write only compact root lookup/validity source and a reusable exact RUP A-router.
No new trace, no packet generation, no solver. Existing B packet bytes unchanged.
"""
import re,sys,json
from pathlib import Path
g=sys.argv[1] if len(sys.argv)>1 else 'A';tag='Triple'+g+'Rup';base=Path('private-triples')/('Triple'+g+'-direct')
p=json.loads((base/'provider.json').read_text());ns='Q7Direct.'+tag+'RootChunks';rootns='Triple'+g+'Root'
strips=[]
for mod in p['modules']:
 s=(base/(mod+'.lean')).read_text()
 strips += re.findall(r'^def (R\d+)Words : List Nat := (\[[^\n]+\])$',s,re.M)
assert len(strips)==(len(p['used_root_ids'])+31)//32
def tree(rows,off=0):
 if len(rows)==1:return rows[0]
 m=len(rows)//2
 return f'if j < {off+m} then ({tree(rows[:m],off)}) else ({tree(rows[m:],off+m)})'
s=f'import RupReplay5\nnamespace {ns}\nopen Q7Rup\n'
for j,(nm,vals) in enumerate(strips):s+=f'def c{j} : List Nat := {vals}\n'
s+=f'def get (j : Nat) : List Nat := if j < {len(strips)} then ({tree([f"c{j}"for j in range(len(strips))])}) else []\ndef ValidRoots (f : Nat → Bool) : Prop := ∀ j, j < {len(strips)} → ∀ w ∈ get j, Sat f (val w)\nend {ns}\n'
(base/(tag+'RootChunks.lean')).write_text(s)
# Small exact case proofs over every eight strips; each local group directly
# reuses the existing checked mathematical validity theorem for its strip.
mods=[]
for k in range(0,len(strips),8):
 mm=p['modules'][k//8];name=f'Triple{g}ChunkValidity{k//8:03d}';mods.append(name)
 u=f'import {tag}RootChunks\nimport {mm}\nnamespace {rootns}\nopen Wedge CertH7 Q7.OrbitH7\n'
 stop=min(k+8,len(strips));u+=f'theorem valid{k} {{p : Path}} {{d t : List Nat}} (h : Physical d t p) (j : Nat) (lo : {k} ≤ j) (hi : j < {stop}) : ∀ w ∈ {ns}.get j, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by\n'
 u+='  have cj : '+' ∨ '.join(f'j={i}'for i in range(k,stop))+' := by omega\n'
 if stop-k==1:u+='  subst j\n  exact '+strips[k][0]+'Proof h\n'
 else:
  u+='  rcases cj with '+'|'.join('rfl' for _ in range(k,stop))+'\n'
  for i in range(k,stop):u+=f'  · exact {strips[i][0]}Proof h\n'
 u+=f'end {rootns}\n'
 (base/(name+'.lean')).write_text(u)
s=''.join(f'import {m}\n'for m in mods)+f'namespace {rootns}\nopen Wedge CertH7 Q7.OrbitH7\nset_option maxHeartbeats 1000000 in\ntheorem chunkValidity {{p : Path}} {{d t : List Nat}} (h : Physical d t p) : {ns}.ValidRoots (ext p d) := by\n  intro j hj\n'
def branches(a,b,indent):
 if b-a==1:return f'{indent}exact valid{8*a} h j (by omega) (by omega)\n'
 m=(a+b)//2
 return f'{indent}by_cases q{m} : j < {8*m}\n{indent}·\n'+branches(a,m,indent+'  ')+f'{indent}·\n'+branches(m,b,indent+'  ')
s+=branches(0,len(mods),'  ')+f'end {rootns}\n#print axioms {rootns}.chunkValidity\n'
(base/(f'Triple{g}ChunkValidity.lean')).write_text(s)
print(g,'exact root chunks',len(strips),'small grouped validity modules',len(mods))
