"""Source-only deterministic exact U60a7 packet22 correction.
No SAT, no Lean, no checker or dispatch. Preserve genuine archived LRAT order.
Split 1590 ordered hints into two real chronological prefix lemmas.
Retain direct exact origin transport; never unroll entire inherited bank decoder.
"""
import pathlib,json,re,hashlib,collections
P=pathlib.Path;H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
srcroot=P('../u25-third-restored');assert srcroot.is_dir()
# Reuse exact archive reader only; no search or generated proof replay.
plan_source=(srcroot/'plan_U60a7_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0]
exec(plan_source.replace('zipfile.ZipFile("U60a7-exact-new-LRAT-52361236499.zip")','zipfile.ZipFile(srcroot/"U60a7-exact-new-LRAT-52361236499.zip")'))
v7=(srcroot/'emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])
oldroot=srcroot/'U60a7-lane1-first-gather-source-only';audit=json.load(open(oldroot/'SOURCE-AUDIT.json'));record=audit['records'][21];q=22
assert record['sourceSHA']=='17e19d516f2e4d486169bcf55408552f17c345475a9c92b4183556fbd6fca2a2'
oldfile=oldroot/record['leaf'];assert H(oldfile.read_bytes())==record['sourceSHA'];oldtext=oldfile.read_text()
assert record['originalRange']==[3803,3877]and record['rows']==74 and record['hints']==1590 and record['inputCount']==7193 and record['outputCount']==7267
assert H((oldroot/'reductions'/audit['root']).read_bytes())==audit['rootSourceSHA']
source_plan=srcroot/'U60a7-lane1-6-first-packets-stage';case=json.load(open(source_plan/'cases.json'))['u60_lane1_packet22'];assert case['sha256']==record['sourceSHA'];assert case['target']==oldfile.stem
A0,B0=audit['inputCut'],audit['outputCut'];assert A0==0;rootids=bank(A0);local=nodes[A0:B0];ids=rootids+[i for i,m,hh in local];ix={i:j for j,i in enumerate(ids)};assert len(ids)==audit['appendRows'] and len(ix)==len(ids);refBits=audit['refBits'];N=ns(P(audit['root']).stem);states=[json.load(open(srcroot/'U60a7-balanced-eight-lanes-source-only'/'SOURCE-AUDIT.json'))['lanes'][0]['inputBank']]+[r['stateWitness']for r in audit['records']];counts=[audit['inputRows']]+[r['outputCount']for r in audit['records']];assert counts[21:23]==[7193,7267] and record['stateWitness']==states[22]
rows=nodes[3803:3877];assert len(rows)==74 and sum(len(hh)for _,_,hh in rows)==1590
# Independently check exact ordered RUP from archive with explicit literal sets, not generated program.
for nid,m,hh in rows:
 bad=set(m)
 for pos,x in enumerate(hh):
  assert x<nid
  u=[k for k in data[x]if k not in bad]
  if not u:assert pos==len(hh)-1;break
  assert len(u)==1;bad.add(u[0]^1)
 else:raise AssertionError('original RUP conflict missing')
mid=min(range(1,len(rows)),key=lambda i:abs(2*sum(len(h)for _,_,h in rows[:i])-1590));splits=[rows[:mid],rows[mid:]];assert all(sum(len(h)for _,_,h in r)<=900 for r in splits)
base=7193;middle=base+mid;end=7267;output=P('U60a7-lane1-packet22-origin-split-v1-handoff');output.mkdir(exist_ok=True);files={}
def emit(kind,stem,s):
 f=output/kind/(stem+'.lean');f.parent.mkdir(exist_ok=True,parents=True);f.write_text(s);assert f.stat().st_size<=524288 and len(f.name.encode())<=255;files[str(f.relative_to(output))]={'sha256':H(f.read_bytes()),'bytes':f.stat().st_size};return f
t=oldfile.stem;pp=t.rsplit('.H',1)[0];r=t+'.R1';nn=ns(r);s0,s1=states[21],states[22];fresh=record['freshWitness'];root=f'''{imp(pp)}
import Mathlib
namespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(s0,base)}) → {valid(s1,middle)}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(s1,middle)}) → {valid(s1,end)}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';rp=emit('reductions',r,root)
engine=(srcroot/'U25-C5-actual-Q7Rup-engine.leanfrag').read_text();assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
origin_records=[]
def make(seg):
 a,b=(0,mid)if seg==1 else(mid,len(rows));rr=rows[a:b];cnt=base+a;size=b-a;state_idx=21 if seg==1 else 22;prevBank=states[state_idx];freshids=[i for i,m,hh in rr];rowset=set(freshids);external=sorted({x for _,_,hh in rr for x in hh if x not in rowset},key=ix.__getitem__);assert external and all(ix[x]<cnt for x in external)
 seed=[word(x)for x in external];assert all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)});prog=[];ms=list(map(val,seed));hc=0;hint_id_audit=[]
 for nid,m,hh in rr:
  w=word(nid);assert val(w)==mask(nid);bad=val(w);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms)and ms[j]==mask(x)and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  assert [((code>>(15*j))&32767)for j in range(len(hh))]==[localidx[x]for x in hh]
  prog.append((w,len(hh),code));ms.append(val(w));hint_id_audit.append([nid,list(hh)])
 assert hc<=900;outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)and [ids[base+a+j]for j in range(size)]==freshids
 s=f'{imp(r)}\nimport Mathlib\n'+engine+f'\nnamespace U60Split22\nopen Q7Rup\n'
 s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],refBits)
 groups=collections.defaultdict(list)
 for j,x in enumerate(external):groups[next(k for k,c in enumerate(counts)if ix[x]<c)].append(j)
 assert all(k<=state_idx for k in groups) and all(v==list(range(v[0],v[-1]+1))for v in groups.values())
 auditgroups=[]
 for j,positions in groups.items():
  lo,hi=positions[0],positions[-1]+1;off=0 if j==0 else counts[j-1];lim=min(cnt,counts[j]);origin=states[0]if j==0 else N+f'.u25Fresh{j}';assert all(off<=ix[external[i]]<lim for i in positions)
  cond=lambda i:f'{off} ≤ seedRef ({i}) ∧ seedRef ({i}) < {lim} ∧ seedMask ({i}) = (Classical.choose {origin}) (seedRef ({i})-{off})';prefix=f'origin{j}'
  pg,dp=paged(prefix,lo,hi,lambda st,n:f'theorem {prefix}Pg{st} : ∀ k : Fin {n}, {cond(str(st)+"+k.val")} := by\n  rw [Classical.choose_spec {origin}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem {prefix}Eq (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {cond("i")} := by\n'+dp+'\n'
  s+=f'{opt}theorem {prefix}Lift (i : Nat) (hl : {off} ≤ i) (hi : i < {lim}) : (Classical.choose {prevBank}) i = (Classical.choose {origin}) (i-{off}) := by\n'
  for k in range(state_idx,j,-1):s+=f'  rw [{N}.u25Inherited{k} i (by omega)]\n'
  if j==0:s+='  simp only [Nat.sub_zero]\n'
  else:s+=f'  simpa only [show {off}+(i-{off})=i by omega] using {N}.u25FreshAt{j} (i-{off}) (by omega)\n'
  auditgroups.append(dict(origin=j,seedRange=[lo,hi],ordinalRange=[off,lim],seedCount=hi-lo))
 s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {prevBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
'''
 gs=list(groups.items())
 def dispatch(a,b,ind):
  pre=' '*ind
  if b-a==1:
   j,pos=gs[a];return [pre+f'obtain ⟨lo,hi,eq⟩ := origin{j}Eq i (by omega) (by omega)',pre+f'have v := h (seedRef i) (by omega)',pre+f'rw [origin{j}Lift (seedRef i) lo hi, ← eq] at v',pre+'unfold seedMask at v',pre+'rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v',pre+'exact v']
  m=(a+b)//2;cut=gs[m][1][0];l=dispatch(a,m,ind+2);rr=dispatch(m,b,ind+2);return [pre+f'by_cases hs{cut} : i < {cut}',pre+'· '+l[0].lstrip(),*l[1:],pre+'· '+rr[0].lstrip(),*rr[1:]]
 s+='\n'.join(dispatch(0,len(gs),2))+'\n'
 s+=f'''{opt}theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = {size} := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) (i+{a})
''';cond=lambda i:f'wantedMask ({i})=outMask ({i})';pg,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U60Split22
open U60Split22 Q7Rup
{opt}theorem OMA.solution : {nn}.H{seg} := by
  intro f hf i hi
  by_cases h : i<{cnt}
'''
 if seg==1:s+=f'''  · rw [Classical.choose_spec {s1}]
    simp only [if_pos h]
    exact hf i h
'''
 else:s+='  · exact hf i h\n'
 s+=f'''  · rw [Classical.choose_spec {s1}]
    have hb : ¬ i < {base} := by omega
    simp only [if_neg hb]
    have hj : i-{cnt} < {size} := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-{cnt}) hj
    rw [show i-{base} = (i-{cnt})+{a} by omega]
    change Sat f (wantedMask (i-{cnt}))
    rw [q]
    exact outGood f good _ hj
'''
 fp=emit('proofs',r+f'.H{seg}',s);origin_records.append(dict(segment=seg,originalRange=[3803+a,3803+b],rows=size,hints=hc,seedCount=len(seed),inputCount=cnt,outputCount=base+b,sourceSHA=H(fp.read_bytes()),file=str(fp.relative_to(output)),bytes=fp.stat().st_size,origins=auditgroups,exact_ordered_LRAT_ID_sha256=H(json.dumps(hint_id_audit,separators=(',',':')).encode()),exact_output_mask_sha256=H(json.dumps([hex(mask(x))for x in freshids],separators=(',',':')).encode()),exact_origin_transport=True,no_nested_bank_decoder=True))
make(1);make(2);assert sum(x['rows']for x in origin_records)==74 and sum(x['hints']for x in origin_records)==1590 and origin_records[0]['outputCount']==origin_records[1]['inputCount']==middle
# Exact original ordered source ancestors from published stage, immutable byte matching.
parents=[]
for rel in case['inputs']:
 b=(source_plan/rel).read_bytes();h=H(b);parents.append({'path':rel,'sha256':h});dst=output/rel;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
assert len(parents)==16 and parents[-1]['sha256'].startswith('58db5d42')
rootpath=str(rp.relative_to(output));proofs=[x['file']for x in origin_records];cases={'u60_lane1_packet22_split_root':{'target':t,'file':rootpath,'sha256':files[rootpath]['sha256'],'subgoals':2,'inputs':[x['path']for x in parents],'ordered_proposed_ancestor_sha256':[x['sha256']for x in parents]}}
for seg,f in enumerate(proofs,1):cases[f'u60_lane1_packet22_split_H{seg}']={'target':r+f'.H{seg}','file':f,'sha256':files[f]['sha256'],'subgoals':0,'inputs':[x['path']for x in parents]+[rootpath],'ordered_proposed_ancestor_sha256':[x['sha256']for x in parents]+[files[rootpath]['sha256']]}
m=dict(status='SOURCE_ONLY real chronological reduction and two exact direct-origin RUP children; no checker verdict',originalTarget=t,originalSourceSHA=record['sourceSHA'],originalFailureRef='ade79e70',originalSourceRef='28440385fea3f2181d25b1ec4fb4728f68a09660',traceSHA=audit['traceSHA'],rootBankSourceSHA=audit['rootSourceSHA'],originalRows=74,originalHints=1590,cut=mid,baseCount=base,middle=middle,endCount=end,records=origin_records,files=files,allOriginalRowsPreserved=True,exactHintMasks=True,exactTokenOrder=True,noNestedBankDecoder=True,sourceOnly=True)
def save(n,v):(output/n).write_text(json.dumps(v,indent=2)+'\n')
save('PARENTS.json',parents);save('cases.json',cases);save('SOURCE-AUDIT.json',m);save('GROUPS.json',{'U60_lane1_packet22':list(cases)})
(output/'emit-U60a7-lane1-packet22-origin-split-v1.py').write_bytes(P(__file__).read_bytes())
(output/'SHA256SUMS').write_text(''.join(f'{H(f.read_bytes())}  {f.relative_to(output)}\n'for f in sorted(output.rglob('*'))if f.is_file()and f.name!='SHA256SUMS'))
print(json.dumps({'status':m['status'],'rootSHA':files[rootpath]['sha256'],'cut':mid,'sourceSHA':H((output/'SOURCE-AUDIT.json').read_bytes()),'children':origin_records},indent=2))
