#!/usr/bin/env python3
'''Source-only next exact U25 chronological transition, shared theorem-only append bank + balanced representative. No solver/checker.'''
import pathlib,json,re,hashlib,math
exec(pathlib.Path('plan_U25_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
# Reuse exact V7 local decoder, literal packing and finite-page routing helpers, but do not run first-transition generator.
v7=pathlib.Path('emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])
plan=json.loads(pathlib.Path('U25-indexed-bank-plan-v1.json').read_text());a0,b0=plan['cuts'][6]['cut'],plan['cuts'][8]['cut'];assert (a0,b0)==(6534,7962);rootids=bank(a0);outids=bank(b0);assert len(rootids)==3973 and len(outids)==4458;old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
packets=[];a=0;hints=0
for i,(nid,m,hh) in enumerate(local):
 if i>a and (i-a>=400 or hints+len(hh)>1800):packets.append((a,i));a=i;hints=0
 hints+=len(hh)
packets.append((a,len(local)))
prior=json.loads(pathlib.Path('AGGREGATE-PARENT-SOURCE.json').read_text());p=pathlib.Path(prior['path']);assert H(p.read_bytes())==prior['sha256'];prev=pathlib.Path(prior['path']).stem;target=prev+'.H2';r=target+'.R1';N=ns(r);parent_text=p.read_text();stmt=re.search(r'^def H2 : Prop :=\n(.*?)\nset_option',parent_text,re.S|re.M)[1];assert 'u25Bank6534' in stmt and 'u25Bank7962' in stmt;inBank=re.search(r'Classical.choose ([^ )]*u25Bank6534)',stmt)[1];outBank=re.search(r'Classical.choose ([^ )]*u25Bank7962)',stmt)[1];assert len(inBank)>0 and len(outBank)>0
output=pathlib.Path('U25-aggregate-6534-7962-source-only');(output/'reductions').mkdir(parents=True,exist_ok=True);(output/'proofs').mkdir(exist_ok=True);files={}
def emit(kind,t,s):
 f=output/kind/(t+'.lean');f.write_text(s);b=f.read_bytes();assert len(b)<=524288 and len(f.name.encode())<=255;files[str(f.relative_to(output))]=dict(sha256=H(b),bytes=len(b));return f
states=[inBank];counts=[old];fexpr=[];bankExpr=decode(rootids);records=[];s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'
for q,(a,b) in enumerate(packets,1):
 rows=local[a:b];freshids=[i for i,m,h in rows];freshExpr=decode(freshids);fexpr.append(freshExpr);size=b-a;cnt=old+a;fresh=f'u25Fresh{q}';state=f'u25State{q}';prevBank=states[-1];freshNs=N+'.'+fresh;stateNs=N+'.'+state;s+=f'{opt}theorem {fresh} : ∃ b : Nat → Nat, b = {freshExpr} := ⟨_,rfl⟩\n{opt}theorem {state} : ∃ b : Nat → Nat, b = (fun i => if i<{cnt} then (Classical.choose {prevBank}) i else (Classical.choose {fresh}) (i-{cnt})) := ⟨_,rfl⟩\n';states.append(stateNs);counts.append(cnt+size)
 rowset=set(freshids);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert seed and all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=1800;outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)
 records.append(dict(packet=q,originalRange=[a0+a,a0+b],rows=size,hints=hc,seeds=len(seed),inputCount=cnt,outputCount=cnt+size,freshWitness=freshNs,stateWitness=stateNs,exactHintMasks=True))
 if q==1:first=(seed,prog,outs,external,size,freshNs,stateNs)
assert len(records)==len(states)-1 and counts[-1]==len(ids)
# Shared theorem-only origin bridges, one inheritance/new-row law per bank. No data defs in ancestor.
for q in range(1,len(states)):
 cnt=counts[q-1];size=counts[q]-cnt;st=f'u25State{q}';oldState=states[q-1].rsplit('.',1)[-1] if q>1 else states[q-1];ff=f'u25Fresh{q}'
 s+=f"""{opt}theorem u25Inherited{q} (i : Nat) (h : i < {cnt}) : (Classical.choose {st}) i = (Classical.choose {oldState}) i := by\n  rw [Classical.choose_spec {st}]\n  simp only [if_pos h]\n{opt}theorem u25FreshAt{q} (i : Nat) (h : i < {size}) : (Classical.choose {st}) ({cnt}+i) = (Classical.choose {ff}) i := by\n  rw [Classical.choose_spec {st}]\n  have hn : ¬ {cnt}+i < {cnt} := by omega\n  simp only [if_neg hn]\n  rw [show {cnt}+i-{cnt}=i by omega]\n"""

# Shared root genuine H1 complete state transition, H2 exact target-index transfer. No arbitrary data defs or imports.
s+=f'''def H1 : Prop := ∀ f : Nat → Bool, ({valid(inBank,old)}) → {valid(states[-1],counts[-1])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[-1],counts[-1])}) → {valid(outBank,len(outids))}
{opt}theorem main : H1 → H2 → {ns(prev)}.H2 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {N}
''';rp=emit('reductions',r,s)
# Only leftmost balanced route produced for representative, rest explicit deterministic plan not generated.
planNodes=[]
def balanced(a,b,t,prev):
 if b-a==1:
  planNodes.append(dict(kind='proof',packet=a+1,target=t,inputState=a,outputState=b,prev=prev));return
 mid=(a+b)//2;rr=t+'.R1';planNodes.append(dict(kind='reduction',file='reductions/'+rr+'.lean',target=t,inputState=a,mid=mid,outputState=b,prev=prev));balanced(a,mid,rr+'.H1',rr);balanced(mid,b,rr+'.H2',rr)
balanced(0,len(packets),r+'.H1',r)
a=0;b=len(packets);t=r+'.H1';pp=r;ances=[]
while b-a>1:
 mid=(a+b)//2;rr=t+'.R1';nn=ns(rr);ss=f'''{imp(pp)}\nimport Mathlib\nnamespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[a],counts[a])}) → {valid(states[mid],counts[mid])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mid],counts[mid])}) → {valid(states[b],counts[b])}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';ances.append(str(emit('reductions',rr,ss).relative_to(output)));t=rr+'.H1';pp=rr;b=mid
seed,prog,outs,external,size,fresh,state=first;cnt=old;engine=pathlib.Path('U25-C5-actual-Q7Rup-engine.leanfrag').read_text();assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
s=f'{imp(pp)}\nimport Mathlib\n'+engine+f'\nnamespace U25NextBalanced\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {inBank} := by\n  unfold bankIn\n  rw [Classical.choose_spec {inBank}]\n'
s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
cond=lambda i:f'seedRef ({i})<{cnt} ∧ seedMask ({i})=bankIn (seedRef ({i}))';pg,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel');s+=pg+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {inBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
{opt}theorem OMA.solution : {ns(pp)}.H1 := by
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
''';lp=emit('proofs',t,s)
# Complete exact map metadata, not generated final transfer proof or other packet leaves.
mapout=[ix[x]for x in outids];assert all(mask(ids[j])==mask(x)for x,j in zip(outids,mapout));assert len(mapout)==4458
obj=dict(status='SOURCE_ONLY_BOUNDED_REPRESENTATIVE_NO_FULL_LEAN_NO_RUNTIME',parentSource=prior,originalTarget=target,inputCut=a0,outputCut=b0,packetCount=len(records),rows=sum(x['rows']for x in records),hints=sum(x['hints']for x in records),maxPacketHints=max(x['hints']for x in records),inputRows=old,appendRows=counts[-1],exactFinalMapRows=len(mapout),inheritedFinalRows=sum(i<old for i in mapout),freshFinalRows=sum(i>=old for i in mapout),exactAllHintMasks=True,allOriginalRowsPreserved=True,sharedRoot=str(rp.relative_to(output)),firstAncestors=ances,firstLeaf=str(lp.relative_to(output)),balancedPlan=planNodes,records=records,files=files,finalMapOrdinals=mapout,remainingSourceNotGenerated=True)
(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print('packets',len(records),'rows',obj['rows'],'hints',obj['hints'],'first',records[0],'root bytes',rp.stat().st_size,'left path',len(ances),'first leaf bytes',lp.stat().st_size,'final map',obj['inheritedFinalRows'],obj['freshFinalRows'])

