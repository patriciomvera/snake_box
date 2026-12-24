from middle17 import *
flip='(∑ i : Fin 26, if i.val ≠ 27 ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0)'
def cond(ds):
 return '''(∃ D ∈ ('''+str(ds)+''' : List Nat), ∃ (p : Fin 6 ≃ Fin 6) (E : Fin 32 ≃ (Fin 5 → Bool)),
  let x := fun (i : Fin 27) (j : Fin 6) => z i (p j)
  let k := '''+flip+'''
  1 ≤ k ∧ k ≤ 4 ∧
  D ∈ (if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]) ∧
  (∀ i j, [1,2,4,8,16].contains (i.val ^^^ j.val) = true ↔
    ∃ a, E i a ≠ E j a ∧ ∀ b, b ≠ a → E i b = E j b) ∧
  ∀ i : Fin 32, D.testBit i.val = true ↔
    let q := fun (j : Fin 27) (a : Fin 5) => x j a.succ
    ((∑ j, if q j = E i then (1:ℤ) else 0) - (if ∃ j, q j = E i then 1 else 0) = 1))'''
blocks=[[1,9,129,2147483649],[22,8201,268435465,105,278],[32790,16777238,134217750,24585,2105353,268443657,2415919113]]
allD=sum(blocks,[])
n=ns+'_H1_R1'
st=[pre+cond(allD)]+[pre+cond(ds)+' →\n'+iso for ds in blocks]
hd='namespace '+n+'\n'+''.join(f'def H{i} : Prop :=\n{s}\n' for i,s in enumerate(st,1))
join=hd+'theorem main : H1 → H2 → H3 → H4 → '+ns+'''.H1 := by
  intro frame l m r z inj adj
  obtain ⟨d,h,w⟩ := frame z inj adj
  change d ∈ ('''+str(blocks[0])+''' : List Nat) ++ '''+str(blocks[1])+''' ++ '''+str(blocks[2])+''' at h
  rw [List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · exact l z inj adj ⟨d,h,w⟩
  · exact m z inj adj ⟨d,h,w⟩
  · exact r z inj adj ⟨d,h,w⟩
end '''+n+'\n'
write('Sub',head(ns)+join)
write('SubTest','import Base\n'+join+'#print axioms '+n+'.main\n')
order=P('order.txt').read_text().split()
common=pack(' '.join(order[:order.index('Atlas')+1]).replace(' Spec ',' '))
bound=P('../closed25/LocalClosed.lean').read_text()
bound=bound[bound.index('theorem countPositive'):bound.index('theorem rotateByCount')].replace('Fin 26','Fin 27').replace('Fin 25','Fin 26').replace('u = 26','u = 27').replace('n ≤ 25','n ≤ 26').replace('130','135')
common=common[:common.index('theorem positive')]+common[common.index('end Q6TwoAxis.Pair26',common.index('theorem positive')):]
common=common[:common.index('theorem rotateMin')]+'open scoped Classical\n'+bound+common[common.index('theorem rotateMin'):]
common=common[:common.index('    (cap : ∀ z')] + ': '+common[common.index('    ∃ p : Fin 6 ≃',common.index('theorem rotateMin')):]
common=common.replace('positive u y hu hy cap','countPositive u y hu hy')
one=common+'''open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : '''+n+'''.H1 := by
  intro z inj link
  obtain ⟨p,hx,lo,hi,_⟩ := rotateMin 27 z rfl ⟨inj,link⟩
  let x : Pair26.X := fun i j => z i (p j)
  obtain ⟨D,hd,E,hE,db,_⟩ := atlasMid 27 x rfl hx lo hi
  have inc : D ∈ ('''+str(allD)+''' : List Nat) := by
    unfold charts charts4 at hd
    split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢ <;> omega
  exact ⟨D,inc,p,E,lo,hi,hd,hE,db⟩
'''
write('Axis1',head(n)+one)
def merge(names):
 s=names[0]
 for j in names[1:]:s=f'(combine {s} {j})'
 return s
for idx,ds in enumerate(blocks,2):
 s=common[:common.index('theorem atlasMid')]
 orig=clean(r('Atlas'))
 a=orig[orig.index('theorem atlasMid'):].replace('theorem atlasMid','theorem atChart')
 a=a[:a.index(' (hi : count')]+''' (hi : count u x ≤ 4)
    (D : Nat) (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    '''+a[a.index('Wide.Shape'):]
 a=a[:a.index('  have hk')]+a[a.index('  let f := fun i => hole'):]
 s+=a.replace('refine ⟨D,hd,E,hE,db,hw','refine ⟨hw')
 s+=pack('Holes MCert Kernel Sound Graph Physical Table')
 tabs=[];count=0
 for mod in order:
  if not re.fullmatch('T[0-9]+',mod):continue
  for b in re.findall('^def b[0-9]+ : List Entry := (.*)',r(mod),re.M):
   rows=[m[0] for m in re.finditer(r'\((\d+),\d+,\d+,0x[0-9a-fA-F]+\)',b) if int(m[1]) in ds]
   if rows:tabs.append(rows);count+=len(rows)
 s+='namespace Cert26\n'
 for j,b in enumerate(tabs):
  s+=f'def b{j} : List Entry := ['+','.join(b)+f']\nset_option maxRecDepth 16000 in\nset_option maxHeartbeats 30000000 in\ntheorem p{j} : b{j}.all test = true := by decide +kernel\n'
 s+='def data : List Entry := '+' ++ '.join('b'+str(j) for j in range(len(tabs)))+'\n'+'theorem combine'+r('All').split('theorem combine')[1].split('theorem ok')[0]+'theorem ok : data.all test = true := '+merge(['p'+str(j) for j in range(len(tabs))])+'\nend Cert26\n'
 bank=''.join(clean(r(m)) for m in order if (m.startswith('Chop') and 105 in ds) or any(m=='Work'+str(k) or m.startswith('Pool'+str(k)+'_') for k in ds))
 s+=bank
 l=clean(r('Labels'))
 l=l[:l.index('def labels26')]+'def labels26 : List (Nat × Nat) :=\n  '+''.join('ids'+str(k)+'.map (fun h => ('+str(k)+',h)) ++ (' for k in ds)+'[]'+')'*len(ds)+'\n'+l[l.index('set_option maxHeartbeats'):]
 l=l.replace('(hd : D ∈ charts k)','(hd : D ∈ charts k) (subd : D ∈ ('+str(ds)+' : List Nat))')
 def apply(m):
  k=int(m[1])
  if k not in ds:return '    · exact False.elim ((by decide : '+str(k)+' ∉ ('+str(ds)+' : List Nat)) subd)\n'
  return m[0].split('      unfold labels26')[0]+'      unfold labels26\n      '+'apply List.mem_append_right; '*ds.index(k)+'apply List.mem_append_left\n      exact List.mem_map.mpr ⟨_,hh,rfl⟩\n'
 l=re.sub(r'^    · refine ⟨_,_,_,work(\d+),.*?exact List.mem_map.mpr ⟨_,hh,rfl⟩\n',apply,l,flags=re.M|re.S)
 l=l.replace('(hi : count u x ≤ 4)  :','''(hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ('''+str(ds)+''' : List Nat)) (hd : D ∈ charts (count u x))
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :''').replace('⟨D,hd,E,hE,db,sh,col,top⟩ := atlasMid u x hu hx lo hi','⟨sh,col,top⟩ := atChart u x hu hx lo hi D E hE db').replace('dispatch _ (by omega) D hd','dispatch _ (by omega) D hd subd')
 s+=l+pack('Join Finish')+clean(r('Frame').split('def Cap')[0])+'end Q6TwoAxis.Pair26\nend\n'
 s=s.replace('split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega','cases ca : v a.val <;> cases cb : v (a.val+32) <;> simp [ca,cb] at t ⊢').replace('theorem reject (u', 'set_option maxHeartbeats 1500000 in\ntheorem reject (u')
 s+='''open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : '''+n+f'''.H{idx} := by
  intro z inj link fr
  obtain ⟨D,sub,p,E,lo,hi,hd,hE,db⟩ := fr
  have hx : ordered 27 z := ⟨inj,link⟩
  let y : Pair26.X := fun i j => z i (p j)
  have hy : ordered 27 y := by
'''+r('Rotate').split('have hy : ordered u y := by\n')[1].split('  refine ⟨p,hy')[0]+'''  obtain ⟨D',H,lab,G,hG,hm⟩ := cover 27 y rfl hy lo hi D sub hd E hE db
  let x := y
'''+clean(r('Frame')[r('Frame').index('  obtain ⟨r,m,s,e⟩'):].split('end Q6TwoAxis.Pair26')[0]).replace('obtain ⟨r,m,s,e⟩','  obtain ⟨r,m,s,e⟩').replace('rfl hx D H','rfl hy D\' H').replace('⟨t,ht,fun','⟨t,ht.bd,ht.inj,ht.link,fun')
 s=s.replace('case isFalse => contradiction','case isFalse => simp at occ1').replace('  rw [u,present,decide_eq_true_eq]', '  change host.testBit (t a) = true ↔ _\n  rw [u,present,decide_eq_true_eq]')
 write(f'Axis{idx}',head(n)+s)
 print(idx,count,len(s.encode()))
 write(f'Profile{idx}','import SubTest\n'+s[:s.index('namespace Cert26\ndef bits')]+bank+'\n')
