#!/usr/bin/env python3
'''Targeted deterministic exact packet07 replacement; split only chronology, no search/checker.'''
import pathlib,json,re,hashlib
origsource=pathlib.Path('emit_U25_sixth_complete.py').read_text();exec(origsource[:origsource.index('# Shared root genuine')].replace('U25-sixth-balanced-complete-source-only','U25-sixth-packet07-split-source-only'))
assert len(packets)==9 and H(pathlib.Path('U25-C5-actual-Q7Rup-engine.leanfrag').read_bytes())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1';engine=pathlib.Path('U25-C5-actual-Q7Rup-engine.leanfrag').read_text();source=pathlib.Path('U25-sixth-balanced-complete-source-only');audit=json.loads((source/'SOURCE-AUDIT.json').read_text());oldrec=audit['records'][6];assert oldrec['sourceSHA']=='bb3a894c256dbef62f33fc120b119a1dc43518ec895c9668e911dd92cc0fb66d' and H((source/oldrec['leaf']).read_bytes())==oldrec['sourceSHA'];t=pathlib.Path(oldrec['leaf']).stem;pp=t.rsplit('.H',1)[0];r=t+'.R1';nn=ns(r);n0,n1=packets[6];local7=local[n0:n1];assert len(local7)==80 and sum(len(hh)for _,_,hh in local7)==1795
# choose deterministic balanced hint cut, exact chronology
mid=min(range(1,len(local7)),key=lambda j:abs(2*sum(len(hh)for _,_,hh in local7[:j])-1795));baseCount=old+n0;middle=baseCount+mid;endCount=old+n1;assert baseCount==4321 and endCount==4401
prevBank=states[6];state=states[7];fresh=N+'.u25Fresh7';assert state==oldrec['stateWitness'];root=f'''{imp(pp)}
import Mathlib
namespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(prevBank,baseCount)}) → {valid(state,middle)}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(state,middle)}) → {valid(state,endCount)}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';rp=emit('reductions',r,root)
exec(origsource[origsource.index('def concrete_state(q):'):origsource.index('def packet_body(q,t,pp):')]);record=[]
# Reuse existing bounded RUP core and exact page computations, but segment-specific seed set and output offset.
def make(seg):
 start,end=(0,mid)if seg==1 else(mid,len(local7));rows=local7[start:end];cnt=baseCount+start;size=end-start;seedBank=states[6]if seg==1 else states[7];bankExpr,rw=concrete_state(6 if seg==1 else 7);freshIds=[i for i,m,h in rows];rowset=set(freshIds);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshIds)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=1000;outs=[(len(external)+j,word(x))for j,x in enumerate(freshIds)];assert all(ms[j]==val(w)for j,w in outs);assert all(data[x]==data[local7[start+i][0]]for i,x in enumerate(freshIds));s=f'{imp(r)}\nimport Mathlib\n'+engine+f'\nnamespace U25Split07\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {seedBank} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rw)+']\n'
 s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
 cond=lambda i:f'seedRef ({i})<{cnt} ∧ seedMask ({i})=bankIn (seedRef ({i}))';pg,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel');s+=pg+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {seedBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) (i+{start})
''';cond=lambda i:f'wantedMask ({i})=outMask ({i})';pg,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25Split07
open U25Split07 Q7Rup
{opt}theorem OMA.solution : {nn}.H{seg} := by
  intro f hf i hi
  by_cases h : i<{cnt}
'''
 if seg==1:s+=f'''  · rw [Classical.choose_spec {state}]
    simp only [if_pos h]
    exact hf i h
'''
 else:s+='  · exact hf i h\n'
 s+=f'''  · rw [Classical.choose_spec {state}]
    have hb : ¬ i < {baseCount} := by omega
    simp only [if_neg hb]
    have hj : i-{cnt} < {size} := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-{cnt}) hj
    rw [show i-{baseCount} = (i-{cnt})+{start} by omega]
    change Sat f (wantedMask (i-{cnt}))
    rw [q]
    exact outGood f good _ hj
''';fp=emit('proofs',r+f'.H{seg}',s);record.append(dict(segment=seg,originalRange=[a0+n0+start,a0+n0+end],rows=size,hints=hc,seeds=len(seed),inputCount=cnt,outputCount=baseCount+end,seedBank=seedBank,outputBank=state,sourceSHA=H(fp.read_bytes()),file=str(fp.relative_to(output)),bytes=fp.stat().st_size))
make(1);make(2);assert sum(x['rows']for x in record)==80 and sum(x['hints']for x in record)==1795 and record[0]['outputCount']==record[1]['inputCount']==middle;obj=dict(status='SOURCE_ONLY targeted exact packet07 genuine chronological prefix split, no runtime',originalTarget=t,originalSourceSHA=oldrec['sourceSHA'],originalFailureRef='adbb9f7e628cd7d2aaa2a990bc0397249f34db06',root=str(rp.relative_to(output)),cut=mid,baseCount=baseCount,middle=middle,endCount=endCount,records=record,files=files,allOriginalRowsPreserved=True,exactHintMasks=True);(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print(json.dumps(obj,indent=2))
