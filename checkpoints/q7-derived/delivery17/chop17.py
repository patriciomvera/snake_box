from pathlib import Path as P
import re,ast
r=lambda f:re.sub(r'^(?:import |#print |#check ).*\n','',P(f+'.lean').read_text(),flags=re.M).strip()+'\n'
D=P(__import__('os').environ['MID_OUT'])
def cut(d):
 w=r('Work'+str(d))
 vals=lambda s:ast.literal_eval(s.split(':= ',1)[1].split('\n')[0])
 refs=vals(w[w.index('def refs'):])
 s=w[:w.index('def refs')]
 pieces=[];titles=[];offset=0
 for k in (4,5):
  left=vals(r(f'Pool{d}_0{k}'))
  right=vals(r(f'Pool{d}_1{9-k}'))
  names=[]
  size=max(1,190//len(right))
  for i in range(0,len(left),size):
   z=left[i:i+size];count=len(z)*len(right)
   a=f'K{d}_{k}_{i}';pieces.append(a);names.append(a+'L')
   s+=f'def {a}L : List (List N) := {z}\ndef {a}R : List Nat := {refs[offset:offset+count]}\nset_option maxRecDepth 18000 in\nset_option maxHeartbeats 80000000 in\ntheorem {a} : Block ids{d} ts{d} ({a}L.flatMap fun l => Pool{d}_1{9-k}L.map (l ++ ·)) {a}R := by decide +kernel\n'
   offset+=count
  titles.append(f'  have l{k} : Pool{d}_0{k}L = '+ ' ++ '.join(names)+' := by decide +kernel\n')
 assert offset==len(refs)
 s+=f'def refs{d} := '+' ++ '.join(a+'R' for a in pieces)+'\n'+w[w.index('set_option'):w.index('  unfold certified')]+''.join(titles)+f'  refine ⟨by decide +kernel,?_⟩\n  change Block ids{d} ts{d} (menu {d} 4) refs{d}\n'+w[w.index('  simp only'):w.index(']\n  decide')]+f',l4,l5,List.flatMap_append,refs{d},List.append_assoc]\n'
 p=pieces[-1]
 for a in reversed(pieces[:-1]): p=f'(combine {a} {p})'
 return s+'  exact '+p+'\nend Q6TwoAxis.Pair26\n'
h='namespace Q6TwoAxis.Pair26\ndef Block'+r('Chop').split('def Block')[1]
for j,ds in [(2,[134217750,24585])]:
 x=(D/f'Part{j}.lean').read_text()
 y=x
 for d in ds:y=y.replace(r(f'Work{d}'),(h if d==ds[0] else '')+cut(d))
 assert y!=x
 (D/f'Bound{j}.lean').write_text(y)
 a=y.index('namespace Q6TwoAxis.Pair26\ndef Pool')
 b=y.index('namespace Q6TwoAxis.Pair26\nopen Area\ndef labels26')
 (D/f'GeoBound{j}.lean').write_text('import ChartOne\n'+y[a:b]+''.join(f'#print axioms Q6TwoAxis.Pair26.work{d}\n' for d in ds))
