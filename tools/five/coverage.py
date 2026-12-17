import json
from pathlib import Path
p=json.load(open('plans.json'))
for n,o in p.items():
 r=o['root'];l=o['keep'];args={};cases=[]
 for x,row in o['rows'].items():
  if row[0]=='cut':
   a=row[1];b=str(bool(a[0].bit_count()%2)).lower()
   t=f'exact capacity (t:={a}) (by decide) {b} (by decide) (by decide +kernel)'
  elif row[0]=='self':t=f'exact h {x} (by decide)'
  else:
   _,tag,q,v=row
   q=[q.index(i) for i in range(6)];v=sum(((v>>j)&1)<<i for i,j in enumerate(q))
   if type(tag)==list:
    assert tag[0]==n
    use=f'(h {tag[1]} (by decide))'
   else:
    ports={'old':[0,12,48,61],'base':[0,12,31,47,48]}.get(tag) or p[tag]['root']
    args[tag]=ports;use='b'+tag
   t=f"""let q : Fin 6 → Fin 6 := fun i => ({q} : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q {v} (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ {use}
    decide +kernel"""
  cases.append('  · '+t)
 args=' '.join(f'(b{k} : Banned 5 {a})' for k,a in args.items())
 f=f'''import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem cover{n} {args} (h : Done {r} {l}) : Banned 5 {r} := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots {r} = {list(map(int,o["rows"]))} by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with {'|'.join('rfl' for _ in cases)}
'''+ '\n'.join(cases)+f'\n#print axioms cover{n}\n'
 Path('Map'+n+'.lean').write_text(f)
