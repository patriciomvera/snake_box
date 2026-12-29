#!/usr/bin/env python3
'''Targeted deterministic exact packet13 replacement; split only chronology, no search/checker.'''
import pathlib,json,re,hashlib
import collections
origsource=Path('emit_U25_sixth_complete.py').read_text() if False else pathlib.Path('emit_U25_sixth_complete.py').read_text()
bg=pathlib.Path('emit_U25_aggregate_6534_7962.py').read_text();exec(bg[:bg.index('# Shared root genuine')].replace('U25-aggregate-6534-7962-source-only','U25-aggregate-q13-split-source-only'))
engine=pathlib.Path('U25-C5-actual-Q7Rup-engine.leanfrag').read_text();assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
source=pathlib.Path('U25-aggregate-6534-7962-complete-v2-source-only');audit=json.loads((source/'SOURCE-AUDIT.json').read_text());oldrec=audit['records'][12];assert oldrec['sourceSHA']=='dec43e5f2d2820efa78c7641ecc3ba2c6310482844cc749767f67ff956a5f2b0' and H((source/oldrec['leaf']).read_bytes())==oldrec['sourceSHA'];t=pathlib.Path(oldrec['leaf']).stem;pp=t.rsplit('.H',1)[0];r=t+'.R1';nn=ns(r);n0,n1=packets[12];local7=local[n0:n1];assert len(local7)==137 and sum(len(hh)for _,_,hh in local7)==1799
# choose deterministic balanced hint cut, exact chronology
mid=min(range(1,len(local7)),key=lambda j:abs(2*sum(len(hh)for _,_,hh in local7[:j])-1799));baseCount=old+n0;middle=baseCount+mid;endCount=old+n1;assert baseCount==4918 and endCount==5055
prevBank=states[12];state=states[13];fresh=N+'.u25Fresh13';assert state==oldrec['stateWitness'];root=f'''{imp(pp)}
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
 start,end=(0,mid)if seg==1 else(mid,len(local7));rows=local7[start:end];cnt=baseCount+start;size=end-start;seedBank=states[12]if seg==1 else states[13];bankExpr,rw=concrete_state(12 if seg==1 else 13);freshIds=[i for i,m,h in rows];rowset=set(freshIds);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshIds)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=1000;outs=[(len(external)+j,word(x))for j,x in enumerate(freshIds)];assert all(ms[j]==val(w)for j,w in outs);assert all(data[x]==data[local7[start+i][0]]for i,x in enumerate(freshIds));s=f'{imp(r)}\nimport Mathlib\n'+engine+f'\nnamespace U25Split13\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {seedBank} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rw)+']\n'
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
end U25Split13
open U25Split13 Q7Rup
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
''';# Replace full nested bank decoding with exact origin-page membership, even for second partial state.
 bankstart=s.index('def bankIn :');bankend=s.index('def ws :',bankstart);s=s[:bankstart]+s[bankend:]
 seedstart=s.index(opt+'theorem seedPg');seedend=s.index(opt+'theorem checkOK',seedstart);extra='';stateq=12 if seg==1 else 13
 groups=collections.defaultdict(list)
 for j,x in enumerate(external):groups[next(k for k,c in enumerate(counts)if ix[x]<c)].append(j)
 assert sum(len(v)for v in groups.values())==len(external)
 for j,positions in groups.items():
  lo,hi=positions[0],positions[-1]+1;off=0 if j==0 else counts[j-1];lim=counts[j];origin=inBank if j==0 else N+f'.u25Fresh{j}'
  assert positions==list(range(lo,hi)) and all(off<=ix[external[i]]<lim for i in positions)
  cond=lambda i:f'{off} ≤ seedRef ({i}) ∧ seedRef ({i}) < {lim} ∧ seedMask ({i}) = (Classical.choose {origin}) (seedRef ({i})-{off})';prefix=f'origin{j}'
  pg,dp=paged(prefix,lo,hi,lambda st,n:f'theorem {prefix}Pg{st} : ∀ k : Fin {n}, {cond(str(st)+"+k.val")} := by\n  rw [Classical.choose_spec {origin}]\n  decide +kernel')
  extra+=pg+'\n'+opt+f'theorem {prefix}Eq (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {cond("i")} := by\n'+dp+'\n'
  extra+=f'{opt}theorem {prefix}Lift (i : Nat) (hl : {off} ≤ i) (hi : i < {lim}) : (Classical.choose {seedBank}) i = (Classical.choose {origin}) (i-{off}) := by\n'
  for k in range(stateq,j,-1):extra+=f'  rw [{N}.u25Inherited{k} i (by omega)]\n'
  if j==0:extra+='  simp only [Nat.sub_zero]\n'
  else:extra+=f'  simpa only [show {off}+(i-{off})=i by omega] using {N}.u25FreshAt{j} (i-{off}) (by omega)\n'
 extra+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {seedBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
'''
 gs=list(groups.items())
 def dispatch(a,b,indent):
  pre=' '*indent
  if b-a==1:
   j,pos=gs[a];return [pre+f'obtain ⟨lo,hi,eq⟩ := origin{j}Eq i (by omega) (by omega)',pre+'have v := h (seedRef i) (by omega)',pre+f'rw [origin{j}Lift (seedRef i) lo hi, ← eq] at v',pre+'unfold seedMask at v',pre+'rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v',pre+'exact v']
  m=(a+b)//2;cut=gs[m][1][0];ll=dispatch(a,m,indent+2);rr=dispatch(m,b,indent+2);return [pre+f'by_cases hs{cut} : i < {cut}',pre+'· '+ll[0].lstrip(),*ll[1:],pre+'· '+rr[0].lstrip(),*rr[1:]]
 extra+='\n'.join(dispatch(0,len(gs),2))+'\n';s=s[:seedstart]+extra+s[seedend:]
 fp=emit('proofs',r+f'.H{seg}',s);record.append(dict(segment=seg,originalRange=[a0+n0+start,a0+n0+end],rows=size,hints=hc,seeds=len(seed),inputCount=cnt,outputCount=baseCount+end,seedBank=seedBank,outputBank=state,sourceSHA=H(fp.read_bytes()),file=str(fp.relative_to(output)),bytes=fp.stat().st_size))
make(1);make(2);assert sum(x['rows']for x in record)==137 and sum(x['hints']for x in record)==1799 and record[0]['outputCount']==record[1]['inputCount']==middle;obj=dict(status='SOURCE_ONLY targeted exact packet13 genuine chronological prefix split, no runtime',originalTarget=t,originalSourceSHA=oldrec['sourceSHA'],originalFailureRef='64d77dab724c4722c50fec437afc3ed3d7694543',root=str(rp.relative_to(output)),cut=mid,baseCount=baseCount,middle=middle,endCount=endCount,records=record,files=files,allOriginalRowsPreserved=True,exactHintMasks=True);(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print(json.dumps(obj,indent=2))
