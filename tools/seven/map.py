import json
from pathlib import Path as P
p=json.load(open('plan.json'))
for n,o in p.items():
 r,l=o['root'],o['skip'];keep=list(map(tuple,o['keep']));args={}
 def step(row,indent):
  if row[0]=='cut':
   a=row[1];b=str(bool(a[0].bit_count()%2)).lower()
   return f'exact capacity (t:={a}) (by decide) {b} (by decide) (by decide +kernel)'
  if row[0]=='joint':return 'exact joint (by decide +kernel)'
  if row[0]=='self':return f'exact h ({row[1]}, {row[2]}) (by decide)'
  _,tag,q,v=row
  q=[q.index(i) for i in range(6)];v=sum(((v>>j)&1)<<i for i,j in enumerate(q))
  if type(tag)==list:
   assert tag[0]==n
   use=f'(h ({tag[1]}, {tag[2]}) (by decide))'
  else:
   args[tag]={'A':[6,40,48],'B':[0,3,63]}.get(tag) or p[tag]['root'];use='b'+tag
  return f"""let q : Fin 6 → Fin 6 := fun i => ({q} : List (Fin 6))[i.val]'(by simp)
{indent}apply transfer (move_iso q {v} (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ {use}
{indent}decide +kernel"""
 def cases(rows,term,dep):
  ys=list(rows);ind=' '*dep
  ans=f'rw [show {term} = {ys} by decide +kernel]\n{ind}intro y hy\n{ind}simp only [List.mem_cons,List.not_mem_nil,or_false] at hy\n'
  if not ys:return ans.rstrip()
  return ans+ind+'rcases hy with '+'|'.join('rfl' for _ in ys)+'\n'+'\n'.join(ind+'· '+step(row,ind+'  ') for row in rows.values())
 names=[]
 for x in l:
  row={int(a.split(',')[1]):v for a,v in o['pairs'].items() if a.startswith(str(x)+',')}
  names.append('    · '+cases(row,f'options {l} {x}',6))
 end=cases({int(x):v for x,v in o['rows'].items()},f'dropped {r} {l}',4)
 o['args']=list(args)
 t=' '.join(f'(b{k} : Banned 7 {a})' for k,a in args.items())
 s=f"""import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map{n} {t} (h : Done {r} {keep}) : Banned 7 {r} := by
  apply Seven.lift (l:={l}) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with {'|'.join('rfl' for _ in l)}
"""+'\n'.join(names)+'\n  · '+end+f'\n#print axioms map{n}\n'
 P('Map'+n+'.lean').write_text(s)
P('routes.json').write_text(json.dumps(p))
