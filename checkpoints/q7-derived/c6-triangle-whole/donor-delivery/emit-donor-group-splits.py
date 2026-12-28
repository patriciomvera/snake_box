from pathlib import Path
import json,hashlib,re,subprocess,os
p=Path(__file__).resolve().parent;base=p.parent.parent/'lintbase'
D=p.parent.parent/'c6-r2-static.8EjD5wbL/shared-R7-recovery/higher-sib23-private/whole-donor-half-gates'
root='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1';group=root+'.H2.R1'
ns=lambda t:'OMA.R_'+t.replace('.','_');rn=ns(root);gn=ns(group)
rt=(p/'reductions'/(root+'.lean')).read_text()
table=re.search(r'(?m)^theorem donorSet : ∃ t : Array \(List Nat\), t = (#[^\n]+) :=',rt).group(1)
donors=json.loads(table.replace('#[','[',1))
assert len(donors)==51
core=rt.split('P = (fun z w d => ',1)[1].split(') := ⟨_,rfl⟩',1)[0]
assert core.startswith('(Function.Injective z')and core.endswith(')')
parent=D/'reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(parent.read_bytes())=='d1654f849be0a2078ef120143405c1fcb2829dd4083aaef7370b976babf2aeea'
s=parent.read_text();rh=[s.split('def H2 : Prop :=\n',1)[1].split('\ndef H3',1)[0].strip(),s.split('def H3 : Prop :=\n',1)[1].split('\ntheorem main',1)[0].strip()]
# The R7/R21 Hs are *byte-identical* to existing donor targets. This proves
# logical route without assuming external platform twin admission.
def intro(t):return f'import OMAReductions.R_{group.replace(".","_")}\nimport Mathlib\nnamespace {ns(t)}\n'
def hs_text(h):return ''.join(f'def H{i} : Prop :=\n{x}\n'for i,x in enumerate(h,1))
t=group+'.H1.R1';code=intro(t)+hs_text(rh)+f'''theorem main : H1 → H2 → {gn}.H1 := by
  intro r7 r21 z w d hp j lo hi sub
  rw [Classical.choose_spec {rn}.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  rw [Classical.choose_spec {rn}.donorSet] at sub
  have cases : j.val=0 ∨ j.val=1 := by omega
  rcases cases with e|e
  · have h : ([0,12,48,7] : List Nat) ⊆ d := by simpa only [e] using sub
    exact r7 ⟨z,w,d,inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,h⟩
  · have h : ([0,12,48,21] : List Nat) ⊆ d := by simpa only [e] using sub
    exact r21 ⟨z,w,d,inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,h⟩
end {ns(t)}
'''
(p/'reductions'/(t+'.lean')).write_text(code)
out=[t];pairsmeta={'R7/R21':{'parent_sha256':sha(parent.read_bytes()),'exact_H_body_sha256':[sha(x.encode())for x in rh]}}
for ix,parts in [(2,[(7,2,23),(9,23,27)]),(3,[(11,27,45),(25,45,48)])]:
 t=group+f'.H{ix}.R1';n=ns(t);code=intro(t);h=[];data=[]
 for g,lo,hi in parts:
  r=[0,40,48,g];rows=donors[lo:hi];assert all(x[:4]==r and len(x)==6 for x in rows)
  pairs=[tuple(x[4:])for x in rows];ps='['+','.join('('+str(a)+','+str(b)+')'for a,b in pairs)+']'
  rr='['+','.join(map(str,r))+']'
  phys='∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), '+core[:-1]+f'∧ ({rr} : List Nat) ⊆ d∧ (∃ q ∈ ({ps} : List (Nat × Nat)), d.Perm ({rr}++[q.1,q.2]))) → False'
  assert len(phys)<=2000;h.append(phys);data.append((g,lo,hi,rr,ps));pairsmeta['G'+str(g)]={'indices':[lo,hi-1],'pairs':pairs,'H_sha256':sha(phys.encode()),'H_chars':len(phys)}
  code+=f'''set_option maxHeartbeats 8000000 in
theorem bank{g} : ∀ j : Fin 51, {lo}≤j.val → j.val<{hi} →
    ∃ q ∈ ({ps} : List (Nat × Nat)), ((Classical.choose {rn}.donorSet)[j.val]?.getD []) = {rr}++[q.1,q.2] := by
  rw [Classical.choose_spec {rn}.donorSet]
  decide +kernel
theorem distinct{g} : ∀ q ∈ ({ps} : List (Nat × Nat)), ({rr}++[q.1,q.2]).Nodup := by
  decide +kernel
'''
 code+=hs_text(h)+f'''theorem main : H1 → H2 → {gn}.H{ix} := by
  intro a b z w d hp j lo hi sub
  rw [Classical.choose_spec {rn}.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  by_cases sep : j.val < {parts[0][2]}
'''
 for i,(g,lo,hi,rr,ps) in enumerate(data):
  f='a'if i==0 else 'b'
  code+=f'''  · obtain ⟨q,hq,eq⟩ := bank{g} j (by omega) (by omega)
    rw [eq] at sub
    have rootSub : ({rr} : List Nat) ⊆ d := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have perm := {gn}.samePorts d _ dn (distinct{g} q hq) dl (by simp) sub
    exact {f} z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,rootSub,⟨q,hq,perm⟩⟩
'''
 code+='end '+n+'\n';(p/'reductions'/(t+'.lean')).write_text(code);out.append(t)
aud=[]
for t in out:
 path=p/'reductions'/(t+'.lean');f=str(path.relative_to(p));b=path.read_bytes()
 j=subprocess.run(['python','-I',str(base/'tools/lint.py'),f,str(base/'data/catalog.json')],cwd=p,env=dict(os.environ,OMA_LINT_BASE_FILES='/dev/null',OMA_LINT_MERGED='1'),capture_output=True,text=True);j=json.loads(j.stdout);assert j['ok'],j
 aud.append({'file':f,'sha256':sha(b),'bytes':len(b),'target':j['target'],'H_count':len(j['hypotheses'])})
(p/'DONOR-GROUP-SPLITS-AUDIT.json').write_text(json.dumps({'status':'source-only; no kernel or twin acceptance. Seven exact archival donor groups now explicit','files':aud,'pairs':pairsmeta,'existing_G9_whole_local':'be3bee47b5dc0a91a3ebe8dbe1f2b68775501d98','existing_R7_R21':'owned separate agent; exact identical H statements, no rerun'},indent=2)+'\n')
print(json.dumps(aud,indent=2))
