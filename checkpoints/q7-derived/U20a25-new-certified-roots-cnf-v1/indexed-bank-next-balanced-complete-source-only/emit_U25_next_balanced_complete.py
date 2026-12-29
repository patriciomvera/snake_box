#!/usr/bin/env python3
'''Complete source-only exactly next U25 transition 1773→2547 after actual balanced representative. No SAT/checker execution. Preserve all five actual source bytes.'''
import pathlib,json,re,hashlib
rep=pathlib.Path('emit_U25_next_balanced_representative.py').read_text();assert rep.count("output=pathlib.Path('U25-next-balanced-representative-source-only')")==1
exec(rep.replace("output=pathlib.Path('U25-next-balanced-representative-source-only')","output=pathlib.Path('U25-next-balanced-complete-source-only')"))
oldrep=pathlib.Path('U25-next-balanced-representative-source-only');oldmeta=json.loads((oldrep/'SOURCE-AUDIT.json').read_text());assert files==oldmeta['files'];actual=json.loads(pathlib.Path('U25-next-balanced-representative-actual-52415839933/ACTUAL-NEXT-BALANCED-REPRESENTATIVE.json').read_text());assert actual['exactAll5'];assert set(x['sourceSHA']for x in actual['rows'])==set(v['sha256']for v in files.values())
for f in files:assert (output/f).read_bytes()==(oldrep/f).read_bytes()
# Balanced shared-root witness namespace unchanged, all missing genuine binary reductions generated exactly once.
sharedRoot=oldmeta['sharedRoot'];R=pathlib.Path(sharedRoot).stem;N=ns(R);sharedSourceSHA=files[sharedRoot]['sha256'];allstates=states;allcounts=counts
for node in planNodes:
 if node['kind']!='reduction':continue
 a,mid,b=node['inputState'],node['mid'],node['outputState'];rr=pathlib.Path(node['file']).stem;t=node['target'];pp=node['prev'];nn=ns(rr)
 ss=f'''{imp(pp)}\nimport Mathlib\nnamespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[a],counts[a])}) → {valid(states[mid],counts[mid])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mid],counts[mid])}) → {valid(states[b],counts[b])}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
'''
 if node['file'] in files:assert (output/node['file']).read_text()==ss
 else:emit('reductions',rr,ss)
# Local program for each original remaining packet, exact ordered hints and concrete external seed ordinals.
def concrete_state(q):
 expr=decode(rootids);rw=[inBank]
 for j in range(q):
  expr=f'(fun i : Nat => if i<{counts[j]} then ({expr}) i else ({fexpr[j]}) (i-{counts[j]}))';rw=[states[j+1],*rw,N+f'.u25Fresh{j+1}']
 return expr,rw
def packet_body(q,t,pp):
 a,b=packets[q-1];cnt=old+a;rows=local[a:b];freshids=[i for i,m,h in rows];size=b-a;fresh=N+f'.u25Fresh{q}';state=states[q];prevBank=states[q-1];bankExpr,rw=concrete_state(q-1)
 rowset=set(freshids);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert seed and all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=1800 and hc==records[q-1]['hints'];outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)
 s=f'{imp(pp)}\nimport Mathlib\n'+engine+f'\nnamespace U25NextBalanced\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {prevBank} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rw)+']\n'
 s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
 cond=lambda i:f'seedRef ({i})<{cnt} ∧ seedMask ({i})=bankIn (seedRef ({i}))';pg,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel');s+=pg+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {prevBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨b,q⟩ := seedEq i hn
  have v := h (seedRef i) b
  rw [← bankInEq, ← q] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
{opt}theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = {size} := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) i
''';cond=lambda i:f'wantedMask ({i})=outMask ({i})';pg,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
{opt}theorem OMA.solution : {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro f hf i hi
  rw [Classical.choose_spec {state}]
  by_cases h : i<{cnt}
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-{cnt} < {size} := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-{cnt}) hj
    change Sat f (wantedMask (i-{cnt}))
    rw [q]
    exact outGood f good _ hj
''';return s
for node in planNodes:
 if node['kind']!='proof':continue
 q=node['packet'];t=node['target'];pp=node['prev'];s=packet_body(q,t,pp);f='proofs/'+t+'.lean'
 if f in files:assert (output/f).read_text()==s,(q,'representative different')
 else:emit('proofs',t,s)
 records[q-1].update(leaf=f,sourceSHA=files[f]['sha256'],bytes=files[f]['bytes'])
# Exact final transfer from all append states to existing next bank, four real balanced ranges; no RUP replay.
final=R+'.H2';M=final+'.R1';MN=ns(M);ranges=[(0,832),(832,1664),(1664,2496),(2496,len(outids))];cnt=counts[-1];bankExpr,rw=concrete_state(len(packets));mapout=oldmeta['finalMapOrdinals'];assert len(mapout)==len(outids)and all(mask(ids[j])==mask(x)for x,j in zip(outids,mapout));parts=[f'∀ f : Nat → Bool, ({valid(states[-1],cnt)}) → ∀ i : Nat, {a} ≤ i → i < {b} → ∃ k, ((Classical.choose {outBank}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'for a,b in ranges]
s=imp(R)+'\nimport Mathlib\nnamespace '+MN+'\n'+''.join(f'def H{i+1} : Prop := {q}\n'for i,q in enumerate(parts))+opt+f'''theorem main : H1 → H2 → H3 → H4 → {N}.H2 := by
  intro a b c d f hf i hi
  by_cases q1 : i < 832
  · exact a f hf i (by omega) q1
  by_cases q2 : i < 1664
  · exact b f hf i (by omega) q2
  by_cases q3 : i < 2496
  · exact c f hf i (by omega) q3
  exact d f hf i (by omega) hi
end {MN}
''';emit('reductions',M,s)
for j,(a,b)in enumerate(ranges,1):
 s=f'{imp(M)}\nimport Mathlib\nnamespace U25NextBalancedFinalMap\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {states[-1]} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rw)+']\n'+f'noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {outBank}) i\n'+packed_ref('finalRef',mapout,13)
 cond=lambda i:f'finalRef ({i})<{cnt} ∧ wantedMask ({i})=bankIn (finalRef ({i}))';pg,dp=paged('out',a,b,lambda x,n:f'theorem outPg{x} : ∀ k : Fin {n}, {cond(str(x)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {outBank}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hl : {a} ≤ i) (hi : i < {b}) : {cond("i")} := by\n'+dp+'\n'+f'''end U25NextBalancedFinalMap
open U25NextBalancedFinalMap
{opt}theorem OMA.solution : {MN}.H{j} := by
  intro f hf i hl hi
  obtain ⟨b,q⟩ := outEq i hl hi
  change ∃ k, (wantedMask i).testBit k = true ∧ f (k/2) = (k%2 == 0)
  rw [q,bankInEq]
  exact hf _ b
''';emit('proofs',M+f'.H{j}',s)
assert all(files[f]==meta for f,meta in oldmeta['files'].items()) and all((output/f).read_bytes()==(oldrep/f).read_bytes()for f in oldmeta['files']);assert len(files)==1+(len(packets)-1)+len(packets)+5==23
oldmeta.update(status='SOURCE_ONLY_COMPLETE_NEXT_SINGLE_TRANSITION_1773_2547_NO_FULL_KERNEL_EXCEPT_EXACT_FIVE_PRIOR_GATES',files=files,records=records,finalMapRoot=M,finalMapRanges=ranges,allSourceReady=True,remainingSourceNotGenerated=False,priorActualFiveRef='0c94fe6ae9ea7ff4c37b14fb5105b0ebe4832370',priorActualFiveSealSHA='e1018854b04d4f606667c01aef0098662e22f91967b76104672696da77e3c680',priorActualFiveUnchanged=True,maxSourceBytes=max(x['bytes']for x in files.values()),totalFiles=len(files));(output/'SOURCE-AUDIT.json').write_text(json.dumps(oldmeta,indent=2)+'\n');print('COMPLETE exact next transition files',len(files),'max',oldmeta['maxSourceBytes'],'prior five exact preserved')
