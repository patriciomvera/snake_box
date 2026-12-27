from half17 import *
from three17 import ns as ns3, u, G
blocks=[[1,9,129,2147483649,22,8201,268435465],[278,105,32790,24585,2105353],[16777238,134217750,268443657,2415919113]]
allD=sum(blocks,[])
flip='(∑ i : Fin 27, if i.val ≠ 13 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)'
def cond(ds):
 return '''(∃ D ∈ ('''+str(ds)+''' : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 28) (j : Fin 6) => z i (p j)
  let k := '''+flip+'''
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 28) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1))'''
def headers(branch,hosts,out):
 root=branch+'_H2_R1'
 st=[pre+'  ¬ '+zero+' →\n  '+cond(allD)]+[pre+'  '+cond(ds)+' →\n  ∃ h ∈ ('+str(hosts)+' : List Nat), ∃ f : (Fin 6 → Bool) → Nat,\n'+iso for ds in blocks]
 print(list(map(len,st)))
 head='namespace '+root+'\n'+''.join(f'def H{i} : Prop :=\n{s}\n' for i,s in enumerate(st,1))
 body=head+'theorem main : H1 → H2 → H3 → H4 → '+branch+'''.H2 := by
  intro frame l m r z inj adj ne
  obtain ⟨d,h,w⟩ := frame z inj adj ne
  change d ∈ ('''+str(blocks[0])+''' : List Nat) ++ '''+str(blocks[1])+''' ++ '''+str(blocks[2])+''' at h
  rw [List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · exact l z inj adj ⟨d,h,w⟩
  · exact m z inj adj ⟨d,h,w⟩
  · exact r z inj adj ⟨d,h,w⟩
end '''+root+'\n'
 (out/'Axes.lean').write_text('import OMAReductions.'+branch[4:]+'\nimport Mathlib\n'+body)
 (out/'AT.lean').write_text(math+'def '+branch+'.H2 : Prop :=\n'+stat[1].replace(str(A+B),str(hosts))+'\n'+body+'#print axioms '+root+'.main\n')
 return root
n=headers(ns,A+B,P('.'));n3=headers(u,sum(G,[]),P('three'))
cov=clean(r('Cover'))
start=cov[:cov.index('theorem pairCover')]
frame=cov[cov.index('theorem cover ('):cov.index('  obtain ⟨E,hE,D,hd,db⟩ := chart')]
frame=frame[:frame.index('    ∃ D H')]+frame[frame.index('∃ E : N ≃ W'):frame.index('    by_cases sm')]+frame[frame.index('  obtain ⟨_,_,_,ct'):frame.index('  have chart')]+frame[frame.index('    by_cases sm'):]
frame=frame.replace('  :\n∃ E','  :\n    ∃ E')
frame=frame[:frame.index('    by_cases sm')]+re.sub('^  ','',frame[frame.index('    by_cases sm'):],flags=re.M)
common=''.join(clean(r(f)) for f in 'Common13 QDefs QBase QGlue QMin QCounts QNeeds QBound Rotate Ports Small'.split())
cover=common+start+frame+'''end Q6TwoAxis.Pair26
open Q6TwoAxis.Pair26
theorem OMA.solution : '''+n+'''.H1 := by
  intro z inj link ne
  obtain ⟨p,hx,lo,hi,_⟩ := rotateMin 13 z (by decide) ⟨inj,link⟩
  let x : X := fun i j => z i (p j)
  have pos : count 13 x ≠ 0 := fun h => ne ⟨p 0,h⟩
  change 0 ≤ count 13 x at lo
  obtain ⟨E,hE,D,hd,db⟩ := cover 13 x (by decide) hx (by omega) hi
  have inc : D ∈ ('''+str(allD)+''' : List Nat) := by
    unfold charts charts4 at hd
    split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢ <;> omega
  exact ⟨D,inc,p,E,show 1 ≤ count 13 x by omega,hi,hd,hE,db⟩
'''
def store(k,s):
 for folder,root,hosts in [(P('.'),n,A+B),(P('three'),n3,sum(G,[]))]:
  (folder/f'Axis{k}.lean').write_text('import OMAReductions.'+root[4:]+'\nimport Mathlib\n'+s.replace(n,root).replace(str(A+B),str(hosts)))
 P(f'Local{k}.lean').write_text('import AT\n'+s+'#print axioms OMA.solution\n')
store(1,cover)
import sys
def editCov(ds):
 s=cov.replace('(hd : D ∈ charts k)','(hd : D ∈ charts k) (sub : D ∈ ('+str(ds)+' : List Nat))')
 s=s[:s.index('  have chart')]+s[s.index('  let f := fun i => hole'):]
 s=s.replace('(hi : count u x ≤ 4)  :','''(hi : count u x ≤ 4)
    (D : Nat) (sub : D ∈ ('''+str(ds)+''' : List Nat)) (hd : D ∈ charts (count u x))
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :''')
 s=s.replace('hk D hd E','hk D hd sub E').replace('rcases hk with rfl|rfl|rfl|rfl <;> simp [charts,charts4,zones] at hd ⊢ <;> omega','simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at sub ⊢; omega')
 def repl(m):
  return m[0] if int(m[1]) in ds else '      · exact False.elim ((by decide : '+m[1]+' ∉ ('+str(ds)+' : List Nat)) sub)'
 return re.sub(r'^      · .*?case(\d+) .*$',repl,s,flags=re.M)
def merge(names,op):
 s=names[0]
 for j in names[1:]:s=f'({op} {s} {j})'
 return s
def gen(idx,ds):
 s=common+clean(r('I26'))+clean(r('Wide'))
 labs=[]
 for suff in ['26','Extra']:
  f=clean(r('F'+suff))
  z=re.search('def zones : List Nat := (.*)',f)[1]
  allowed=[i for i in ast.literal_eval(z) if i in ds]
  l=re.search('def labels26 : List .* := (.*)',f)[1]
  ls=[p for p in ast.literal_eval(l) if p[0] in ds]
  labs+=ls
  s+=f.replace(l,str(ls)).replace('def zones : List Nat := '+z,'def zones : List Nat := '+str(allowed))
  x=clean(r('C'+suff))
  for m in re.finditer(r'set_option maxHeartbeats \d+ in\ntheorem case(\d+) .*?(?=set_option maxHeartbeats|\nend )',x,flags=re.S):
   if int(m[1]) not in ds:x=x.replace(m[0],'')
  s+=x
  x=clean(r('R'+suff))
  y=x[:x.index('def rules')]
  for m in re.finditer(r'def rules(\d+) : .*?(?=def rules|theorem certified)',x,re.S):
   if int(m[1]) in allowed:y+=m[0]
  y+=x[x.index('theorem certified'):x.index('  rcases hD with')]
  if allowed:y+='  rcases hD with '+'|'.join('rfl' for _ in allowed)+'\n'+''.join(f'  · exact ⟨_,_,ok{a}⟩\n' for a in allowed)
  s+=y+x[x.index('theorem takeRow'):]
 s+=editCov(ds)
 P(f'Cut{idx}.lean').write_text('import AT\n'+s+'#print axioms Q6TwoAxis.Pair26.cover\n')
 masks=set();tabs=[]
 for b in re.findall('^def b[0-9]+ : List Entry := (.*)',r('Leaf2'),re.M):
  rows=[]
  for m in re.finditer(r'\((\d+),(\d+),(\d+),0x([0-9a-fA-F]+)\)',b):
   d0,h0,k0=map(int,m.groups()[:3])
   if d0 in ds:
    masks.update(read(d0,h0,k0,int(m[4],16)))
    rows.append(m[0])
  if rows:tabs.append(rows)
 assert [tuple(map(int,re.findall(r'\d+',t)[:2])) for rows in tabs for t in rows]==labs
 s+=re.sub('def archive .*','def archive : List Nat := '+str(sorted(masks)),clean(r('Kernel')))+clean(r('Sound'))+clean(r('Graph'))+clean(r('Table'))+'namespace Cert26\n'
 for j,b in enumerate(tabs):
  s+=f'def b{j} : List Entry := ['+','.join(b)+f']\nset_option maxRecDepth 16000 in\nset_option maxHeartbeats 30000000 in\ntheorem p{j} : b{j}.all test = true := by decide +kernel\n'
 s+='def data : List Entry := '+' ++ '.join('b'+str(j) for j in range(len(tabs)))+'\n'+r('All').split('theorem combine')[1].split('theorem ok')[0].join(['theorem combine',''])+'theorem ok : data.all test = true := '+merge(['p'+str(j) for j in range(len(tabs))],'combine')+'\nend Cert26\n'
 for m in ['Join','Physical','Finish','Reframe']:s+=clean(r(m)).replace(' ++ Zero.labels26','')
 x=clean(r('Donors'))
 rs=[t for t in re.findall(r'\(\d+,\d+,[^(),]+,[^(),]+\)',x) if int(t[1:].split(',')[0]) in masks]
 assert len(rs)==len(masks)>0
 s+=x[:x.index('def rm0')].replace(str(d),str(A+B))+''.join(f'def rm{j} : List (Nat × Nat × Nat × Nat) := ['+','.join(rs[j:j+12])+f']\nset_option maxHeartbeats 20000000 in\ntheorem okrm{j} : rm{j}.all route := by decide +kernel\n' for j in range(0,len(rs),12))+'def mapped : List (Nat × Nat × Nat × Nat) := '+' ++ '.join('rm'+str(j) for j in range(0,len(rs),12))+'\n'+x[x.index('theorem mergeR'):x.index('theorem routeAll')]+'theorem routeAll : mapped.all route := '+merge(['okrm'+str(j) for j in range(0,len(rs),12)],'mergeR')+'\nset_option maxRecDepth 5000 in\n'+x[x.index('theorem routeEq'):]
 x=clean(r('Class'))
 s+=x[:x.index('theorem classify13')]+'''end Q6TwoAxis.Pair26
end
open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : '''+n+f'''.H{idx} := by
  intro z inj link fr
  obtain ⟨D,sub,p,E,lo,hi,hd,hE,db⟩ := fr
  have hx : ordered 13 z := ⟨inj,link⟩
  let y : Pair26.X := fun i j => z i (p j)
  have hy : ordered 13 y := by
'''+r('Rotate').split('have hy : ordered u y := by\n')[1].split('  have nn')[0]+'''  obtain ⟨D',H,lab,G,hG,hm⟩ := cover 13 y (by decide) hy lo hi D sub hd E hE db
  have hz := hx
  let x := y
'''+x[x.index('  obtain ⟨r,m,s,e⟩'):x.index('  exact ⟨a,ha,f ∘ t')].replace('x rfl hx D H','x rfl hy D\' H')+x[x.index('  exact ⟨a,ha,f ∘ t'):].split('end Q6TwoAxis.Pair26')[0].replace('f ∘ t,⟨','f ∘ t,').replace('(ht.link i j)⟩','(ht.link i j)')
 store(idx,s.replace(':= toDonor m',':= Cert26.toDonor m'))
 print(idx,len(labs),len(masks),len(s.encode()))
for i,b in enumerate(blocks,2):gen(i,b)
