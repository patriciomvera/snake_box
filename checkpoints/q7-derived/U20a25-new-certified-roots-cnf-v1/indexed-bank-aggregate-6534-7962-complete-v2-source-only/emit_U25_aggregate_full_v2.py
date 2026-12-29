#!/usr/bin/env python3
'''Full source-only exact two-cut aggregate, shared origin-indexed membership and flat final lookup. No runtime.''' 
import pathlib,json,re,hashlib,collections
basegen=pathlib.Path('emit_U25_aggregate_6534_7962.py').read_text().replace('U25-aggregate-6534-7962-source-only','U25-aggregate-6534-7962-complete-v2-source-only')
# Insert theorem-only flat bank witness/law in genuine shared ancestor, after per-origin laws.
marker='# Shared root genuine';inject='''# Flat exact output lookup, theorem-only witness chosen once in genuine ancestor.\nchoices=[inBank]+[N+f'.u25Fresh{q}' for q in range(1,len(states))];flat=f'(Classical.choose {choices[-1]}) (i-{counts[-2]})'\nfor j in range(len(choices)-2,-1,-1):\n term=f'(Classical.choose {choices[j]}) '+('i' if j==0 else f'(i-{counts[j-1]})');flat=f'if i<{counts[j]} then {term} else {flat}'\ns+=f'{opt}theorem u25FlatBank : ∃ b : Nat → Nat, b = (fun i => {flat}) := ⟨_,rfl⟩\\n{opt}theorem u25FlatBankEq (i : Nat) (hi : i < {counts[-1]}) : (Classical.choose {states[-1]}) i = (Classical.choose u25FlatBank) i := by\\n  rw [Classical.choose_spec u25FlatBank]\\n'\nfor j in range(len(choices)):\n last=j==len(choices)-1;ind='  ' if j==0 else '  '; # each subsequent by_cases follows previous failure branch outside bullet by sequential tactic scope\n if not last:s+=f'  by_cases h{j} : i < {counts[j]}\\n  · '\n else:s+='  '\n simps=[f'if_neg h{k}' for k in range(j)]+([] if last else [f'if_pos h{j}']);s+='simp only ['+', '.join(simps)+']\\n'\n pad='    ' if not last else '  '\n for k in range(len(choices)-1,j,-1):s+=pad+f'rw [u25Inherited{k} i (by omega)]\\n'\n if j>0:s+=pad+f'simpa only [show {counts[j-1]}+(i-{counts[j-1]})=i by omega] using u25FreshAt{j} (i-{counts[j-1]}) (by omega)\\n'\n'''
basegen=basegen.replace(marker,inject+'\n'+marker);exec(basegen)
src=pathlib.Path('emit_U25_sixth_complete.py').read_text();exec(src[src.index('def concrete_state(q):'):src.index('for node in planNodes:\n if node[\'kind\']!=\'proof\'')]);
# Reuse exact optimized origin prototype logic for all packets after the first. The first already uses direct root.
probe=pathlib.Path('emit_U25_aggregate_origin_seed_probe.py').read_text();body=probe[probe.index('q=9;node='):probe.index(';a=json.loads((output/')];body=body.replace('q=9;node=','node=',1);# function executes original exact proof generation and returns per-origin metadata
originProbes=[]
for q in range(2,len(packets)+1):
 exec(body)
 originProbes.append(dict(packet=q,target=target,groups=auditgroups,seedCount=len(external),inputCount=cnt,newProofBytes=f.stat().st_size,sourceSHA=H(f.read_bytes()),noNestedBankDecoder=True,exactSameRUPRows=True))
assert len(originProbes)==17
# Every exact reduction and leaf packet emitted once; fill record metadata.
for node in planNodes:
 if node['kind']=='reduction':
  aa,mm,bb=node['inputState'],node['mid'],node['outputState'];rr=pathlib.Path(node['file']).stem;t=node['target'];prev=node['prev'];nn=ns(rr);ss=f'''{imp(prev)}
import Mathlib
namespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[aa],counts[aa])}) → {valid(states[mm],counts[mm])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mm],counts[mm])}) → {valid(states[bb],counts[bb])}
{opt}theorem main : H1 → H2 → {ns(prev)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';f='reductions/'+rr+'.lean';
  if f in files:assert (output/f).read_text()==ss
  else:emit('reductions',rr,ss)
 else:
  q=node['packet'];f='proofs/'+node['target']+'.lean';assert f in files;records[q-1].update(leaf=f,sourceSHA=files[f]['sha256'],bytes=files[f]['bytes'])
# Flat final lookup, one final map instead of two. Four real ranges, aligned page boundaries.
R=pathlib.Path(obj['sharedRoot']).stem;M=R+'.H2.R1';MN=ns(M);ranges=[(0,1152),(1152,2304),(2304,3456),(3456,len(outids))];cnt=counts[-1];mapout=obj['finalMapOrdinals'];assert len(mapout)==4458 and all(mask(ids[j])==mask(x)for x,j in zip(outids,mapout));parts=[f'∀ f : Nat → Bool, ({valid(states[-1],cnt)}) → ∀ i : Nat, {a} ≤ i → i < {b} → ∃ k, ((Classical.choose {outBank}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'for a,b in ranges];s=imp(R)+'\nimport Mathlib\nnamespace '+MN+'\n'+''.join(f'def H{i+1} : Prop := {v}\n'for i,v in enumerate(parts))+opt+f'''theorem main : H1 → H2 → H3 → H4 → {N}.H2 := by
  intro a b c d f hf i hi
  by_cases q1 : i < 1152
  · exact a f hf i (by omega) q1
  by_cases q2 : i < 2304
  · exact b f hf i (by omega) q2
  by_cases q3 : i < 3456
  · exact c f hf i (by omega) q3
  exact d f hf i (by omega) hi
end {MN}
''';emit('reductions',M,s)
# One direct flat decoder, no nested prior state evaluation; use symbolic shared flat bank equality.
exprs=[decode(rootids),*fexpr];flat=f'({exprs[-1]}) (i-{counts[-2]})'
for j in range(len(exprs)-2,-1,-1):
 term=f'({exprs[j]}) '+('i'if j==0 else f'(i-{counts[j-1]})');flat=f'if i<{counts[j]} then {term} else {flat}'
flat=f'(fun i : Nat => {flat})';rw=[N+'.u25FlatBank',inBank,*[N+f'.u25Fresh{q}'for q in range(1,len(states))]]
for j,(aa,bb) in enumerate(ranges,1):
 s=f'{imp(M)}\nimport Mathlib\nnamespace U25AggregateFinalMap\ndef bankIn : Nat → Nat := {flat}\n{opt}theorem bankInEq : bankIn = Classical.choose {N}.u25FlatBank := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rw)+']\n'+f'noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {outBank}) i\n'+packed_ref('finalRef',mapout,13)
 cond=lambda i:f'finalRef ({i})<{cnt} ∧ wantedMask ({i})=bankIn (finalRef ({i}))';pg,dp=paged('out',aa,bb,lambda x,n:f'theorem outPg{x} : ∀ k : Fin {n}, {cond(str(x)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {outBank}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hl : {aa} ≤ i) (hi : i < {bb}) : {cond("i")} := by\n'+dp+'\n'+f'''end U25AggregateFinalMap
open U25AggregateFinalMap
{opt}theorem OMA.solution : {MN}.H{j} := by
  intro f hf i hl hi
  obtain ⟨b,q⟩ := outEq i hl hi
  change ∃ k, (wantedMask i).testBit k = true ∧ f (k/2) = (k%2 == 0)
  rw [q,bankInEq,← {N}.u25FlatBankEq (finalRef i) b]
  exact hf _ b
''';emit('proofs',M+f'.H{j}',s)
assert len(files)==1+(len(packets)-1)+len(packets)+5==41
obj.update(status='SOURCE_ONLY_FULL_AGGREGATE_V2_6534_7962_NO_KERNEL',files=files,records=records,originProbes=originProbes,finalMapRoot=M,finalMapRanges=ranges,allSourceReady=True,remainingSourceNotGenerated=False,parentActual='91299795e71ee26537b6852a8a7746b4ca66c0b0',oldIntermediateCutRemoved=7314,oldMapLeaves=8,newMapLeaves=4,maxSourceBytes=max(x['bytes']for x in files.values()),totalFiles=len(files));(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print('FULL AGGREGATE',len(files),'source max',obj['maxSourceBytes'],'optimized packets',len(originProbes),'packet9',originProbes[7]['newProofBytes'],'root',files[obj['sharedRoot']]['bytes'])
