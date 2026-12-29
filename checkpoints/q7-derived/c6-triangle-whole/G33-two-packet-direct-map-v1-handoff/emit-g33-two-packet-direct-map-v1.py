"""Deterministic new direct-map source-only adaptation of actual G33 index21 R2.
No search. Independently confirm archived input/midpoint/output mask identities and complete ordered token streams.
Source-only, independent pinned lint + kernel mandatory.
"""
from pathlib import Path
import json,hashlib,re,sys
p=Path.cwd();sha=lambda v:hashlib.sha256(v).hexdigest();stage=p/'G33-original-archive';A=json.load(open(stage/'SOURCE-ONLY-AUDIT.json'))['files'];assert sha((p/'G33-real-ancestor-source-PENDING.zip').read_bytes())=='24e9917b49a7f236d65de3c2594bc690f15eead06443b9430b309ed5eb7bc7e4'
helper=(p/'recovered-G33-build-descendants.py').read_text();assert sha(helper.encode())=='09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c'
exec(helper[helper.index('def decode_bank'):helper.index('def encode_tokens')]);R=lambda s:'OMA.R_'+s.replace('.','_');header=lambda s:'import OMAReductions.R_'+s.replace('.','_')+'\nimport Mathlib\n'
def tree(xs,var='page'):
 def f(a,b):
  if b-a==1:return xs[a]
  m=(a+b)//2;return f'(if {var} < {m} then {f(a,m)} else {f(m,b)})'
 return f(0,len(xs))
def idx(xs,bits):
 w=[sum(x<<(bits*j)for j,x in enumerate(xs[i:i+64]))for i in range(0,len(xs),64)]
 assert all((w[i//64]>>(bits*(i%64)))&((1<<bits)-1)==x for i,x in enumerate(xs))
 return f'let page := i/64\n    let v : Nat := {tree(list(map(hex,w)))}\n    (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def pagecase(a,b,pre,n=2):
 t=' '*n
 if b-a==1:
  k=a*64;return t+f'have h := {pre}{a} ⟨i-{k},by omega⟩\n'+t+f'rw [show {k}+(i-{k})=i by omega] at h\n'+t+'exact h\n'
 m=(a+b)//2;return t+f'by_cases he{a}_{m} : i<{64*m}\n'+t+'· '+pagecase(a,m,pre,n+2).lstrip()+t+'· '+pagecase(m,b,pre,n+2).lstrip()
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
out=p/'G33-two-packet-direct-map-v1-source-only';out.mkdir(exist_ok=True)
template=(p/'emit-g9-archive64-79-indexed-v5.py').read_text();assert 'G9039-accepted-new.lean' in template
for mid,lo in [(22,82),(38,98)]:
 L=json.load(open(p/f'g33_v6_p{lo}-exact-packet.json'));B=json.load(open(p/f'g33_v6_p{lo+1}-exact-packet.json'));lm=json.load(open(p/f'g33_v6_p{lo}-META.json'));bm=json.load(open(p/f'g33_v6_p{lo+1}-META.json'))
 assert L['independent_original_stream_roundtrip']['all_tokens_same_order'] and B['independent_original_stream_roundtrip']['all_tokens_same_order']
 ins=decode_expr(L['input_expr'],L['input_count']);mids=decode_expr(L['output_expr'],L['output_count']);binp=decode_expr(B['input_expr'],B['input_count']);assert binp[:-1]==mids
 exact={m:j for j,m in reversed(list(enumerate(ins)))};freshpos=[i for i,m in enumerate(mids) if m not in exact];fresh=[mids[i]for i in freshpos];pos={i:j for j,i in enumerate(freshpos)};refs=[2*exact[m]if m in exact else 2*pos[i]+1 for i,m in enumerate(mids)]
 assert all((ins[r//2]if r%2==0 else fresh[r//2])==m for r,m in zip(refs,mids));assert all(L['outrefs'][i]%2==1 for i in freshpos)
 N,M,F=len(ins),len(mids),len(fresh);assert F>0;old=(stage/A[mid]['file']).read_text();assert sha(old.encode())==A[mid]['sha256']
 oldred=Path(A[mid]['file']).stem;target=oldred[:-3];red=target+'.R2';rn=R(red);ri=R(lm['input_ns']);ro=R(bm['output_ns']);parent=target.rsplit('.H',1)[0];hidx=target.rsplit('.H',1)[1]
 inp=L['input_expr'];inp_r=re.sub(r'\bi\b','(r/2)',inp);tail=old[old.index(' ∧\n  b 0 ='):old.index(' := by\n  refine',old.index(' ∧\n  b 0 ='))];middle=old[old.rindex('set_option',0,old.index('theorem c6Middle')):old.index('def H1 : Prop')]
 h1old=old[old.index('def H1 : Prop :='):old.index('def H2 : Prop :=')];h1=h1old.replace(f'∀ i<{M},',f'∀ i<{F},').replace('Classical.choose c6MidBank','Classical.choose c6FreshBank')
 h2=old[old.index('def H2 : Prop :='):old.index('theorem main')]
 assert h1!=h1old and len(h1)<2000 and len(h2)<2000
 root=header(parent)+f'namespace {rn}\n'+opt+f'theorem c6RefBank : ∃ b : Nat → Nat, b = (fun i : Nat => {idx(refs,14)}) := ⟨_,rfl⟩\n'+opt+f'theorem c6FreshBank : ∃ b : Nat → Nat, b = (fun i : Nat => {tree(list(map(hex,fresh)),var="i")}) := ⟨_,rfl⟩\n'+opt+f"""theorem c6MidBank : ∃ b : Nat → Nat,
    b = (fun i : Nat => let r := (Classical.choose c6RefBank) i; if r%2=0 then ({inp_r}) else (Classical.choose c6FreshBank) (r/2)){tail} := by
  refine ⟨_,rfl,?_⟩
  rw [Classical.choose_spec c6RefBank,Classical.choose_spec c6FreshBank,(Classical.choose_spec {ri}.c6MidBank).1]
  decide +kernel
"""
 for j in range((M+63)//64):
  l=j*64;n=min(64,M-l);root+=opt+f'theorem c6RefPg{j} : ∀ i : Fin {n}, if (Classical.choose c6RefBank) ({l}+i.val)%2=0 then (Classical.choose c6RefBank) ({l}+i.val)/2<{N} else (Classical.choose c6RefBank) ({l}+i.val)/2<{F} := by\n  rw [Classical.choose_spec c6RefBank]\n  decide +kernel\n\n'
 root+=opt+f'theorem c6RefBound (i : Nat) (hi : i<{M}) : if (Classical.choose c6RefBank) i%2=0 then (Classical.choose c6RefBank) i/2<{N} else (Classical.choose c6RefBank) i/2<{F} := by\n'+pagecase(0,(M+63)//64,'c6RefPg')+'\n'
 root+=opt+f"""theorem c6MidValid (f : Nat → Bool) (old : ∀ i<{N}, ∃ k, ({inp} : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) (new : ∀ i<{F}, ∃ k, ((Classical.choose c6FreshBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) : ∀ i<{M}, ∃ k, ((Classical.choose c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0) := by
  intro i hi
  have rr := c6RefBound i hi
  rw [(Classical.choose_spec c6MidBank).1]
  dsimp only
  by_cases e : (Classical.choose c6RefBank) i%2=0
  · rw [if_pos e] at rr ⊢
    exact old _ rr
  · rw [if_neg e] at rr ⊢
    exact new _ rr
"""+middle+h1+h2+f'theorem main : H1 → H2 → {R(parent)}.H{hidx} := by\n  intro h1 h2 f h\n  exact h2 f (c6Middle f (c6MidValid f h (h1 f h)))\nend {rn}\n'
 # First archived replay: restrict output selector to exact non-inherited masks; retain ALL original ordered operations once.
 import copy
 L1=copy.deepcopy(L);L1['outrefs']=[L['outrefs'][i]for i in freshpos];L1['output_count']=F;L1['summary']['new_outputs']=F;L1['summary']['inherited_outputs']=0;L1['output_expr']=f'(Classical.choose {rn}.c6FreshBank) i';DL=dict(lm,target=red+'.H1',output_ns=red)
 # Use the exact v5 emitter's local pure rendering section; no output of unused split/canonical old proofs.
 part=template[template.index('p=Path.cwd();D='):template.index("files.append(('proofs/'+split+'.H2.lean',s));out=")]
 part=part.replace("p=Path.cwd();D=json.load(open(key+'-META.json'));C=json.load(open(key+'-exact-packet.json'));S=C['summary'];sha=lambda b:hashlib.sha256(b).hexdigest()","p=Path.cwd();D=DL;C=L1;S=C['summary'];sha=lambda b:hashlib.sha256(b).hexdigest()")
 part=part.replace('for n,(lo,hi) in enumerate(ranges,1):','for n,(lo,hi) in []:')
 E=dict(globals());exec(part,E)
 first=E["s"].replace(header(E["split"]),header(red),1);rs=E["rs"];S=E["S"]
 outidx=idx(L1['outrefs'],15).replace('\n    ','\n  ')
 first=first.replace(f'noncomputable def outRef (i : Nat) : Nat := (Classical.choose {rs}.c6OutRefBank) i',f'def outRef (i : Nat) : Nat :=\n  {outidx}')
 first=first.replace(f'  rw [Classical.choose_spec {rs}.c6OutRefBank]\n','').replace(f'rw [(Classical.choose_spec {rn}.c6MidBank).1]',f'rw [Classical.choose_spec {rn}.c6FreshBank]')
 first=re.sub(r'outRef \((\d+\+i.val)\)%2≠0 → ', '',first).replace(f'outRef i%2≠0 → outRef i/2<{S["max_slot"]}',f'outRef i/2<{S["max_slot"]}')
 a0=first.index('theorem OMA.solution :');first=first[:a0]+f"""theorem OMA.solution : {rn}.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
"""
 # Exact second archived stream: canonical output, direct constructed input; two complementary children and four bounded inherited ranges.
 B2=copy.deepcopy(B);B2['input_expr']=B['input_expr'].replace(R(bm['input_ns']),rn);DB=dict(bm,target=red+'.H2',input_ns=red)
 part=template[template.index('p=Path.cwd();D='):template.index("files.append(('proofs/'+split+'.H2.lean',s));out=")]
 part=part.replace("p=Path.cwd();D=json.load(open(key+'-META.json'));C=json.load(open(key+'-exact-packet.json'));S=C['summary'];sha=lambda b:hashlib.sha256(b).hexdigest()","p=Path.cwd();D=DB;C=B2;S=C['summary'];sha=lambda b:hashlib.sha256(b).hexdigest()")
 E=dict(globals());exec(part,E)
 second=E["s"];files=E["files"]+[('proofs/'+E["split"]+'.H2.lean',second)]
 in_lemma=f'(Classical.choose_spec {rn}.c6MidBank).1';supp=f'{in_lemma}, Classical.choose_spec {rn}.c6RefBank, Classical.choose_spec {rn}.c6FreshBank, (Classical.choose_spec {ri}.c6MidBank).1'
 # ri was rebound by v5 renderer to new R2; obtain original input bank explicitly.
 supp=f'{in_lemma}, Classical.choose_spec {rn}.c6RefBank, Classical.choose_spec {rn}.c6FreshBank, (Classical.choose_spec {R(lm["input_ns"])}.c6MidBank).1'
 files=[(f,s.replace(in_lemma,supp) if f.startswith('proofs/') else s)for f,s in files]
 result=[('reductions/'+red+'.lean',root),('proofs/'+red+'.H1.lean',first)]+files
 assert len(result)==9;rec=[]
 for f,s in result:
  assert len(s.encode())<=524288,(f,len(s));q=out/f;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);rec.append({'file':f,'sha256':sha(s.encode()),'bytes':len(s.encode())})
 audit={'status':'source-only direct-map R2 genuine reduction; exact archive masks/ordered stream already roundtripped, pinned lint+kernel pending','midpoint_archive_index':mid,'original_source_sha256':A[mid]['sha256'],'target':A[mid]['file'],'new_root':rec[0],'input_count':N,'midpoint_count':M,'fresh_count':F,'inherited_count':M-F,'all_masks_exact':True,'first_archive_ops':L['summary']['exact_ops'],'second_archive_ops':B['summary']['exact_ops'],'first_archive_roundtrip':L['independent_original_stream_roundtrip'],'second_archive_roundtrip':B['independent_original_stream_roundtrip'],'fresh_positions_sha256':sha(json.dumps(freshpos).encode()),'records':rec}
 (out/f'MID{mid}-AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n');print(mid,N,M,F,len(result),max(x['bytes']for x in rec),rec[0]['sha256'])
