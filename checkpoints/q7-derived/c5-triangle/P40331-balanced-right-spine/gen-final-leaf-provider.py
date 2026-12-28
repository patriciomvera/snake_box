import pathlib,re,json,hashlib
D=pathlib.Path(__file__).parent;p=json.load(open(D/'lastleaf-private.json'));b=json.load(open(D/'right-R222222-private.json'));old=b['cut']+b['rows'];idx={x['id']:j for j,x in enumerate(old)};cut=p['cut'];assert len(cut)==2527;rootCount=5054;oldCount=len(old);assert oldCount==1755
refs=[x['id'] if x['root'] else rootCount+idx[x['id']] for x in cut];assert all(x['root'] or int(x['mask'],16)==int(old[idx[x['id']]]['mask'],16) for x in cut);refs+= [refs[0]]*(4096-len(refs));assert max(refs)<rootCount+oldCount
s=(D/'P40331-FinalLeaf-PureReplay-v2.lean').read_text();tree=s.split('def s0 :')[1].split('\ndef p0')[0];codes=[int(x,0) for x in re.findall(r'\(lf (0x[0-9a-f]+|[0-9]+)\)',tree)];assert len(codes)==4096
masks=[int(x['mask'],16) for x in cut]+[int(cut[0]['mask'],16)]*(4096-len(cut))
def decode(v):
 r=0
 while v:r|=1<<(v&8191);v>>=13
 return r
def rev(i):
 k=0
 for _ in range(6):k=k*4+i%4;i//=4
 return k
assert all(decode(codes[rev(i)])==masks[i] for i in range(4096))
J=(D/'P40331-Joint-Root-Midpoint.lean').read_text();root=re.search(r'^namespace (\S+)',J,re.M)[1];last=json.load(open(D/'pure-right-spine/manifest.json'))[-1]['source'];parent='OMA.R_'+last.removesuffix('.lean').replace('.','_');target=parent+'.H2';dec='(List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0';assert parent in (D/'pure-right-spine'/last).read_text();s=s.replace('import Lean','import OMAReductions.'+parent.removeprefix('OMA.')+'\nimport Mathlib',1)
# Packed index code, separate from clause vectors. Exact 64-slot pages with balanced selectors.
pages=[sum(v<<(13*j) for j,v in enumerate(refs[k:k+64])) for k in range(0,len(refs),64)]
for i in range(4096):assert (pages[i//64]>>(13*(i%64)))&8191==refs[i]
def tree(a,b):
 if b-a==1:return f'0x{pages[a]:x}'
 m=(a+b)//2;return f'(if page < {m} then {tree(a,m)} else {tree(m,b)})'
link=f'''
namespace P40331FinalPureReplay
open ReplayFast

def refAt (i : Nat) : Nat :=
  let page := i / 64
  let v : Nat := {tree(0,64)}
  (v >>> (13*(i%64))) &&& 8191

def decodeSparse (w : Nat) : Nat := {dec}

noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r < {rootCount} then decodeSparse ((Classical.choose {root}.p40331RootLookup) r)
  else decodeSparse ((Classical.choose {parent}.packet) (r-{rootCount}))

'''
for j in range(64):
 base=64*j;link+=f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg{j} : ∀ i : Fin 64, get4 s0 ({base}+i.val)=rhs ({base}+i.val) ∧ refAt ({base}+i.val)<{rootCount+oldCount} := by
  unfold rhs
  rw [(Classical.choose_spec {root}.p40331RootLookup).1, (Classical.choose_spec {parent}.packet).1, (Classical.choose_spec {parent}.bankLookup).1]
  decide +kernel

'''
link+='''set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem allEq (i : Nat) (hi : i < 4096) : get4 s0 i = rhs i ∧ refAt i < 6809 := by
'''
def proof(a,b,ind):
 if b-a==1:
  base=64*a;return ' '*ind+f'have h := pg{a} ⟨i-{base},by omega⟩\n'+' '*ind+f'rw [show {base}+(i-{base})=i by omega] at h\n'+' '*ind+'exact h\n'
 m=(a+b)//2;return ' '*ind+f'by_cases h{i if False else a}_{m} : i < {64*m}\n'+' '*ind+'· '+proof(a,m,ind+2).lstrip()+' '*ind+'· '+proof(m,b,ind+2).lstrip()
link+=proof(0,64,2)
link+='''
def height4 : Store4 → Nat
  | .tip _ => 0
  | .node a b c d => 1 + max (max (height4 a) (height4 b)) (max (height4 c) (height4 d))

theorem claimsFinite (n : Nat) {f : Nat → Bool} {s : Store4}
    (h : height4 s ≤ n) (v : ∀ i < 4^n, Sat f (get4 s i)) : Claims4 f s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | tip m => exact v 0 (by decide)
    | node a b c d => simp [height4] at h
  | succ n ih =>
    cases s with
    | tip m => exact v 0 (Nat.pow_pos (by decide : 0 < (4 : Nat)))
    | node a b c d =>
      simp only [height4, Nat.add_le_add_iff_left] at h
      have ha : height4 a ≤ n := by omega
      have hb : height4 b ≤ n := by omega
      have hc : height4 c ≤ n := by omega
      have hd : height4 d ≤ n := by omega
      refine ⟨ih ha ?_, ih hb ?_, ih hc ?_, ih hd ?_⟩
      · intro i hi
        have q := v (4*i) (by rw [Nat.pow_succ]; omega)
        simpa [get4, show (4*i)%4=0 by omega, show (4*i)/4=i by omega] using q
      · intro i hi
        have q := v (4*i+1) (by rw [Nat.pow_succ]; omega)
        simpa [get4, show (4*i+1)%4=1 by omega, show (4*i+1)/4=i by omega] using q
      · intro i hi
        have q := v (4*i+2) (by rw [Nat.pow_succ]; omega)
        simpa [get4, show (4*i+2)%4=2 by omega, show (4*i+2)/4=i by omega] using q
      · intro i hi
        have q := v (4*i+3) (by rw [Nat.pow_succ]; omega)
        simpa [get4, show (4*i+3)%4=3 by omega, show (4*i+3)/4=i by omega] using q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem sourceHeight : height4 s0 ≤ 6 := by decide +kernel
end P40331FinalPureReplay
'''
link+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : {target} := by
  unfold {target}
  intro f rd nd hr hi
  apply P40331FinalPureReplay.exactFinal
  apply ReplayFast.init4
  apply P40331FinalPureReplay.claimsFinite 6 P40331FinalPureReplay.sourceHeight
  intro i hb
  have e := P40331FinalPureReplay.allEq i (by exact hb)
  rw [e.1]
  unfold P40331FinalPureReplay.rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)
'''
# Remove diagnostic axiom print from actual submitted source.
s=s.replace('#print axioms P40331FinalPureReplay.exactFinal\n','');s+=link
out=D/'pure-right-spine'/(last.removesuffix('.lean')+'.H2.lean');out.write_text(s);assert len(s.encode())<=524288;print(json.dumps(dict(source=out.name,sha=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),exactInputs=2527,exactPadding=1569,exactMapped=True,rootInputs=903,priorInputs=1624,sourceRows=27211,actualKernelPending=True)))
