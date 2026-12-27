from half17 import *
def merge(names,op):
 s=names[0]
 for n in names[1:]:s=f'({op} {s} {n})'
 return s
for i,zero_case in [(1,True),(2,False)]:
 labels='Zero.labels26' if zero_case else 'labels26 ++ Extra.labels26'
 ms=sorted(groups[0] if zero_case else set.union(*(groups[k] for k in range(1,5))))
 parts=[]
 for f in P('order.txt').read_text().split():
  s=clean(r(f))
  if zero_case and f in 'C26 R26 F26 FExtra Wide RExtra CExtra Cover'.split():continue
  if not zero_case and f.startswith('Z'):continue
  if f=='Kernel':s=re.sub('def archive .*','def archive : List Nat := '+str(ms),s)
  if re.fullmatch('Tab[0-5]',f):
   chunks=re.findall(r'def b(\d+) : List Entry := (.*?by decide \+kernel)',s,re.S)
   s='namespace Cert26\n'+''.join(f'def b{j} : List Entry := {chunk}\n' for j,chunk in chunks if (int(j)>=51)==zero_case)+'end Cert26\n'
  if f=='All':
   idx=range(51,72) if zero_case else range(51)
   s=re.sub('def data .*','def data : List Entry := '+' ++ '.join('b'+str(j) for j in idx),s)
   s=re.sub('theorem ok .*','theorem ok : data.all test = true := '+merge(['p'+str(j) for j in idx],'combine'),s)
  if f in ['Join','Finish','Class']:s=s.replace('labels26 ++ Extra.labels26 ++ Zero.labels26',labels)
  if f=='Donors':
   rs=[t for t in re.findall(r'\(\d+,\d+,[^(),]+,[^(),]+\)',s) if int(t[1:].split(',')[0]) in ms]
   assert len(rs)==len(ms),(len(rs),len(ms))
   s=s[:s.index('def rm0')].replace(str(d),str(A+B))+''.join(f'def rm{j} : List (Nat × Nat × Nat × Nat) := ['+','.join(rs[j:j+12])+f']\nset_option maxHeartbeats 20000000 in\ntheorem okrm{j} : rm{j}.all route := by decide +kernel\n' for j in range(0,len(rs),12))+'def mapped : List (Nat × Nat × Nat × Nat) := '+' ++ '.join('rm'+str(j) for j in range(0,len(rs),12))+'\n'+s[s.index('theorem mergeR'):]
   s=re.sub('theorem routeAll .*','theorem routeAll : mapped.all route := '+merge(['okrm'+str(j) for j in range(0,len(rs),12)],'mergeR'),s)
  if f=='Class':
   s=s.replace('theorem classify13 (z : X) (hz : ordered 13 z) :','theorem classify13 (z : X) (hz : ordered 13 z) (branch : '+('' if zero_case else '¬ ')+'(∃ a, flips 13 z a = 0)) :').replace('p,hx,lo,hi,_','p,hx,lo,hi,least')
   proof='''    obtain ⟨a,ha⟩ := branch
    obtain ⟨j,hj⟩ := p.surjective a
    have le : count 13 x ≤ flips 13 x j := least j
    have eq : flips 13 x j = flips 13 z a := by simp only [flips,x,hj]
    change 0 ≤ count 13 x at lo
    exact ⟨0, Zero.coverZero x hx (by omega)⟩
''' if zero_case else '''    have ne : count 13 x ≠ 0 := fun h => branch ⟨p 0,h⟩
    change 0 ≤ count 13 x at lo
    exact cover 13 x (by decide) hx (by omega) hi
'''
   s=s[:s.index('    by_cases h : count')]+proof+s[s.index('  obtain ⟨D,H,lab'):]
   s+='''open Q6TwoAxis.Pair26
theorem OMA.solution : '''+ns+f'''.H{i} := by
  intro z inj links branch
  obtain ⟨a,u,f,e,t⟩ := classify13 z ⟨inj,links⟩ branch
  exact ⟨a,u,f,e.bd,e.inj,e.link,t⟩
'''
  parts.append((f,s))
 body=''.join(s for _,s in parts)
 P(f'Leaf{i}.lean').write_text('import OMAReductions.'+ns[4:]+'\nimport Mathlib\n'+body)
 print(i,P(f'Leaf{i}.lean').stat().st_size)
 P(f'Geometry{i}.lean').write_text('import Hyp\n'+body[:body.index('namespace Cert26\ndef bits')])
