import pathlib,re,json,zipfile,importlib.util,hashlib
D=pathlib.Path(__file__).parent;spec=importlib.util.spec_from_file_location('enc',D/'variable-width-balanced-bank.py');enc=importlib.util.module_from_spec(spec);spec.loader.exec_module(enc);spec=importlib.util.spec_from_file_location('ext',D/'extract-collective-packet.py');ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext)
_,roots=ext.read_cnf(D/'subset.cnf');assert len(roots)==5054
base=pathlib.Path('/workspace/scratch/756ef7190fc4');z=zipfile.ZipFile(base/'Q7-C5-triangle-P40331-recovered.zip');link=z.read('P40331Link.lean').decode();terms=[]
for t in re.split(r'(?m)^theorem linkRoots',link)[1:]:
 body=t.split(':=',1)[1].strip()
 if body.startswith('⟨linkRoots'):continue
 depth=0
 for j,ch in enumerate(body):
  if ch=='(':
   if depth==0:begin=j
   depth+=1
  elif ch==')':
   depth-=1;assert depth>=0
   if depth==0:terms.append(body[begin:j+1])
assert len(terms)==len(roots);terms=[x.replace('Higher.','Wedge.').replace('Q7.Orbit001247.','Wedge.')for x in terms];ids=[int(r.split()[1])for r in z.read('root_ids').decode().splitlines()];assert ids==roots
J=(D/'P40331-Joint-Root-Midpoint.lean').read_text();root=re.search(r'^namespace (\S+)',J,re.M)[1];pid='SnakeInBox.snake_small_dimensions'+root.removeprefix('OMA.R_').replace('_','.').split('SnakeInBox.snake.small.dimensions',1)[1];newpid=pid+'.H1.R1';ns=root+'_H1_R1';h1=J[J.index('def H1 : Prop :='):J.index('\ndef H2 : Prop :=')].strip();hphysical=h1[h1.index('∀ z'):h1.index('  ∀ j < 5054')];hphysical=hphysical.replace('let dec :=', 'let dec :=')
ranges=[(0,1280),(1280,2560),(2560,3840),(3840,5054)];out=D/'physical-root-ranges';out.mkdir(exist_ok=True)
s=f'import OMAReductions.{root.removeprefix("OMA.")}\nimport Mathlib\n\nnamespace {ns}\n'
for i,(lo,hi) in enumerate(ranges,1):
 s+=f'\ndef H{i} : Prop :=\n  {hphysical}  ∀ j : Nat, {lo} ≤ j → j < {hi} → ∃ k, (dec ((Classical.choose {root}.p40331RootLookup) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0)\n'
s+=f'''\ntheorem main : H1 → H2 → H3 → H4 → {root}.H1 := by
  intro h1 h2 h3 h4
  unfold {root}.H1
  intro z zi za z0 z1 zp zo hit seen rk en A dec f hf j hj
  by_cases e1 : j < 1280
  · exact h1 z zi za z0 z1 zp zo f hf j (by omega) e1
  by_cases e2 : j < 2560
  · exact h2 z zi za z0 z1 zp zo f hf j (by omega) e2
  by_cases e3 : j < 3840
  · exact h3 z zi za z0 z1 zp zo f hf j (by omega) e3
  exact h4 z zi za z0 z1 zp zo f hf j (by omega) hj
end {ns}
'''
(out/(newpid+'.lean')).write_text(s)
inv=(D/'CompactModel-Inverse-Draft.lean').read_text().replace('import Lean','import OMAReductions.'+ns.removeprefix('OMA.')+'\nimport Mathlib',1);inv=re.sub(r'(?m)^#print axioms[^\n]*\n','',inv)
z2=zipfile.ZipFile(base/'Q7-P40331-bounded-rootchunks-source-candidate.zip');exitcode=z2.read('core/TriangleMustExit5.lean').decode().split('\n',1)[1];exitcode=re.sub(r'(?m)^#print axioms[^\n]*\n','',exitcode)+'\nend Q7.KReach\n'
# Exact original helper's file-scoped open namespace is explicitly closed for one-file delivery.
assert 'end Q7.KReach' not in exitcode[:-len('end Q7.KReach\n')]
for pidx,(lo,hi) in enumerate(ranges,1):
 s=inv+exitcode+'\nnamespace P40331RootRange\nopen Q7.KReach CertK Wedge\n'
 chunks=[(k,min(k+32,hi)) for k in range(lo,hi,32)]
 for k,e in chunks:
  n=e-k;codes=[enc.sparse_code(x)for x in roots[k:e]];cstr='['+', '.join(f'0x{x:x}'for x in codes)+']';dexpr='(List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
  s+=f'''\ndef code{k} : List Nat := {cstr}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq{k} : ∀ i : Fin {n}, (Classical.choose {root}.p40331RootLookup) ({k}+i.val) = code{k}[i.val]?.getD 0 := by
  rw [(Classical.choose_spec {root}.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid{k} {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin {n}) :
  let dec := fun w : Nat => {dexpr}
  let m := dec ((Classical.choose {root}.p40331RootLookup) ({k}+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq{k} i]
  have hcases : {" ∨ ".join(f"i.val={j}"for j in range(n))} := by omega
  rcases hcases with {"|".join(f"h{j}" for j in range(n))}
'''
  for r in range(n): s+=f'  · rw [h{r}]\n    exact ⟨{terms[k+r]},by decide,by decide⟩\n'
 s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (j : Nat) (hl : {lo} ≤ j) (hh : j < {hi}) :
  let dec := fun w : Nat => {dexpr}
  let m := dec ((Classical.choose {root}.p40331RootLookup) j)
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
'''
 def cases(a,b,ind):
  if b-a==1:
   k,e=chunks[a];return ' '*ind+f'have v := valid{k} h ori sub fit ⟨j-{k},by omega⟩\n'+' '*ind+f'rw [show {k}+(j-{k})=j by omega] at v\n'+' '*ind+'exact v\n'
  m=(a+b)//2;return ' '*ind+f'by_cases he{a}_{m} : j < {chunks[m][0]}\n'+' '*ind+'· '+cases(a,m,ind+2).lstrip()+' '*ind+'· '+cases(m,b,ind+2).lstrip()
 s+=cases(0,len(chunks),2)+'end P40331RootRange\n'
 s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : {ns}.H{pidx} := by
  unfold {ns}.H{pidx}
  intro z zi za z0 z1 zp zo hit seen rk en A dec f hf j hl hh
  obtain ⟨p,t,u,h,ori,full,idz,pc⟩ := p40331ReverseGeometry z zi za z0 z1 zp zo
  have sub : [0,40,48,33] ⊆ u := by
    intro x hx
    apply (full x).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    omega
  have fit : Wedge.KFifth.Fits [0,40,48,33] [34] u := by
    refine ⟨34,by decide,(full 34).mpr (by decide),?_⟩
    intro x hx
    exact (full x).mp hx
  have agree : ∀ n, 0<n → f n = Q7.KReach.total t p u n := p40331TotalEq z h full idz pc f hf
  obtain ⟨hm,h0,h1⟩ := P40331RootRange.range h ori sub fit j hl hh
  obtain ⟨k,hk,hv⟩ := hm
  have hk2 : 0 < k/2 := by
    by_contra he
    have t : k=0 ∨ k=1 := by omega
    rcases t with rfl|rfl <;> simp_all
  exact ⟨k,hk,(agree (k/2) hk2).trans hv⟩
'''
 f=out/(newpid+'.H'+str(pidx)+'.lean');f.write_text(s);assert len(s.encode())<=524288,(pidx,len(s.encode()));print(pidx,lo,hi,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
