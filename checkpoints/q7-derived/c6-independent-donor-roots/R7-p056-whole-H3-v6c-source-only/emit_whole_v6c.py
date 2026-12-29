"""Exact one-terminal page-local normalized shared ID candidate; no solver or Lean invocation."""
import audit as a
from pathlib import Path
import re,hashlib,json,math
j=a.j;c=j['original']; src=Path('C6-final-map-v4-r7p056/v3.lean').read_text()
orig_import=a.s['ca040557'].split('namespace ',1)[0]
oldns=re.search(r'namespace ([\w.]+)',a.s['f63ee7cc']).group(1);tarns=re.search(r'namespace ([\w.]+)',a.s['f40d712c']).group(1);sharedns=re.search(r'namespace ([\w.]+)',a.s['882968a5']).group(1)
old=f'(Classical.choose {oldns}.c6MidBank)';tar=f'(Classical.choose {tarns}.c6MidBank)';cat=f'(Classical.choose {sharedns}.c6SharedCatalogue)';ref=f'(Classical.choose {sharedns}.c6FinalRef)'
S=lambda n:f'(Classical.choose {n})'
hx=lambda n:hex(n)
pages=[a.old[i] for i in a.selOld]+[a.tar[i] for i in a.selTar]+[a.cats[i] for i in a.selCat]
assert all(0<len(p)<=64 for p in pages)
masks=list(dict.fromkeys([x for p in pages for x in p]+[0,*a.oldhead,*a.tarhead,a.pivot]))
ids={m:i for i,m in enumerate(masks)}; width=(len(masks)-1).bit_length();assert width<=16; assert a.selOld==list(range(284)); assert all(ids[x]==64*p+k for p in a.selOld for k,x in enumerate(a.old[p]))
def pack(xs,w):
 v=0
 for i,x in enumerate(xs):assert 0<=x<1<<w;v|=x<<(i*w)
 return v
def sparse(p):
 vals=[];off=[0];w=max(1,max(x.bit_length().bit_length() for x in p))
 for x in p:
  bits=[i+1 for i in range(x.bit_length()) if x>>i&1];assert max(bits,default=0)<8192 and len(bits)<=128
  vals.extend(bits);off.append(w*len(vals))
 assert max(off)<65536
 return f'({w},{hx(pack(vals,w))},{hx(pack(off,16))})'
def selector(rows,default):
 if not rows:return default
 if len(rows)==1:
  p,v=rows[0];return f'(if p={p} then {v} else {default})'
 n=len(rows)//2;return f'(if p<{rows[n][0]} then {selector(rows[:n],default)} else {selector(rows[n:],default)})'
def table(n,typ,rows,default):
 out=[]
 for p,v in rows:out.append(f'theorem {n}P{p} : ∃ x : {typ}, x={v} := ⟨_,rfl⟩\n')
 out.append('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+f'theorem {n} : ∃ f : Nat → {typ}, f=(fun p=>{selector([(p,S(n+"P"+str(p))) for p,v in rows],default)}) := ⟨_,rfl⟩\n')
 return ''.join(out)
L=[orig_import,'namespace C6MapV4\n']
opts='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
def dict_specs(xs):
 return ','.join('Classical.choose_spec dP'+str(k) for k in sorted({ids[x]//64 for x in xs}))
def dict_local_specs(xs):
 ps=sorted({ids[x]//64 for x in xs})
 return ','.join(['Classical.choose_spec decode','Classical.choose_spec sparseDecode']+[f'Classical.choose_spec oldPairP{k}' for k in ps if k<283])
decoder= a.region(a.s['f63ee7cc'],'c6MidBank'); decoder=decoder[decoder.index('let words :='):decoder.index('st.2.2.2.2.reverse[k]?.getD 0')]+ 'st.2.2.2.2.reverse'
L.append('theorem decode : ∃ f : (Nat × Nat) → List Nat, f=(fun pair =>\n '+decoder+') := ⟨_,rfl⟩\n')
# Original selected compact page pair tables and independent fast ID tables.
for name,sel,source,orig in [('old',a.selOld,a.old,a.op),('tar',a.selTar,a.tar,a.tp),('cat',a.selCat,a.cats,None)]:
 if orig is not None:L.append(table(name+'Pair','Nat × Nat',[(p,f'({hx(orig[p][0])},{orig[p][1]})') for p in sel],'(0,0)'))
 if name=='old':
  L.append(f'theorem oldId : ∃ f : Nat → Nat → Nat, f=(fun p k=>if p=283 ∧ k≠0 then {ids[0]} else 64*p+k) := ⟨_,rfl⟩\n')
 else:
  L.append(table(name+'Rows','Nat',[(p,hx(pack([ids[x] for x in source[p]+[0]*(64-len(source[p]))],width))) for p in sel],'0'))
  mask=(1<<width)-1
  L.append(f'theorem {name}Id : ∃ f : Nat → Nat → Nat, f=(fun p k=>({S(name+"Rows")} p >>> ({width}*k)) &&& {mask}) := ⟨_,rfl⟩\n')
L.append(opts+'''theorem sparseDecode : ∃ f : (Nat × Nat × Nat) → Nat → Nat, f=(fun pair k=>
 let a := (pair.2.2 >>> (16*k)) &&& 65535
 let b := (pair.2.2 >>> (16*(k+1))) &&& 65535
 let w := (pair.2.1 >>> a) &&& ((1 <<< (b-a))-1)
 (List.range ((b-a)/pair.1)).foldl (fun m j => let t := (w >>> (pair.1*j)) &&& ((1 <<< pair.1)-1); if t=0 then m else m ||| (1 <<< (t-1))) 0) := ⟨_,rfl⟩
''')
for i in range(0,len(masks),64):
 p=i//64
 if p<283:
  L.append(f'theorem dP{p} : ∃ f : Nat → Nat, f=(fun k => ({S("decode")} {S("oldPairP"+str(p))})[k]?.getD 0) := ⟨_,rfl⟩\n')
 else:
  L.append(f'theorem dP{p} : ∃ f : Nat → Nat, f=(fun k=>{S("sparseDecode")} {sparse(masks[i:i+64])} k) := ⟨_,rfl⟩\n')
L.append(opts+f'theorem dictPages : ∃ f : Nat → Nat → Nat, f=(fun p=>{selector([(i//64,S("dP"+str(i//64))) for i in range(0,len(masks),64)],"(fun _=>0)")}) := ⟨_,rfl⟩\n')
L.append('theorem dict : ∃ f : Nat → Nat, f=(fun i=>'+S("dictPages")+' (i/64) (i%64)) := ⟨_,rfl⟩\n')
# Head ID function for output; all old referenced indices >=2 and < actual old bank bound.
L.append(f'theorem outId : ∃ f : Nat → Nat, f=(fun i=>if i=0 then {ids[a.tarhead[0]]} else if i=1 then {ids[a.tarhead[1]]} else {S("tarId")} ((i-2)/64) ((i-2)%64)) := ⟨_,rfl⟩\n')
L.append(f'theorem inId : ∃ f : Nat → Nat, f=(fun i=>if i=0 then {ids[a.oldhead[0]]} else if i=1 then {ids[a.oldhead[1]]} else {S("oldId")} ((i-2)/64) ((i-2)%64)) := ⟨_,rfl⟩\n')
L.append('theorem indexOfFn (f : Fin 64 → Nat) (k : Fin 64) : (List.ofFn f)[k.val]?.getD 0 = f k := by\n  rw [List.getElem?_ofFn, dif_pos k.isLt]; rfl\n')
# Symbolic bank-lookup and opaque page normalization factored once per bank.
def route(sel,leaf,space='  '):
 if len(sel)==1:return space+'subst p\n'+space+leaf(sel[0])+'\n'
 return space+'rcases hp with '+' | '.join(['h']*len(sel))+'\n'+''.join(space+'· subst p; '+leaf(p)+'\n' for p in sel)
for name,sel,bankfn,ns in [('old',a.selOld,old,oldns),('tar',a.selTar,tar,tarns)]:
 L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}Lookup (p : Nat) (k : Fin 64) (hp : p ∈ {sel}) : {bankfn} (2+64*p+k.val) = ({S("decode")} ({S(name+"Pair")} p))[k.val]?.getD 0 := by
  have d : (2+64*p+k.val-2)/64=p := by omega
  have r : (2+64*p+k.val-2)%64=k.val := by omega
  rw [(Classical.choose_spec {ns}.c6MidBank).1, Classical.choose_spec decode, Classical.choose_spec {name}Pair]
  simp only [if_neg (show 2+64*p+k.val≠0 by omega),if_neg (show 2+64*p+k.val≠1 by omega),d,r]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
""")
 L.append(route(sel,lambda p:f'rw [Classical.choose_spec {name}PairP{p}]; rfl'))
 full = a.old if name=='old' else a.tar
 for p in sel:
  row=full[p]+[0]*(64-len(full[p])); dspec=dict_specs(row);localspec=dict_local_specs(row);rspec=(",Classical.choose_spec "+name+"Rows,Classical.choose_spec "+name+"RowsP"+str(p)) if name!="old" else ""; pspec=f",Classical.choose_spec {name}PairP{p}" if name!="old" else ""; localspec+=f",Classical.choose_spec oldPairP{p}" if name=="old" and p>=283 else ""
  if len(full[p])==64:
   L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}Norm{p} : {S("decode")} ({S(name+"Pair")} {p}) = List.ofFn (fun t : Fin 64 => {S("dict")} ({S(name+"Id")} {p} t.val)) := by
  rw [Classical.choose_spec {name}Pair{pspec},Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec {name}Id{rspec},{dspec}]
  simp only [{localspec}] <;> decide +kernel
""")
  else:
   L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}Norm{p} : ∀ k : Fin 64, ({S("decode")} ({S(name+"Pair")} {p}))[k.val]?.getD 0 = {S("dict")} ({S(name+"Id")} {p} k.val) := by
  rw [Classical.choose_spec {name}Pair{pspec},Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec {name}Id{rspec},{dspec}]
  simp only [{localspec}] <;> decide +kernel
""")
 L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}AtPage (p : Nat) (k : Fin 64) (hp : p ∈ {sel}) : {bankfn} (2+64*p+k.val) = {S("dict")} ({S(name+"Id")} p k.val) := by
  rw [{name}Lookup p k hp]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
""")
 L.append(route(sel,lambda p:f'rw [{name}Norm{p},indexOfFn]' if len(full[p])==64 else f'exact {name}Norm{p} k'))
for p in a.selCat:
 b=64*p;dspec=dict_specs(a.cats[p]);localspec=dict_local_specs(a.cats[p]);
 L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem catPg{p} : ∀ k : Fin 64, {cat} ({b}+k.val) = {S("dict")} ({S("catId")} {p} k.val) := by
  rw [Classical.choose_spec {sharedns}.c6SharedCatalogue,Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec catId,Classical.choose_spec catRows,Classical.choose_spec catRowsP{p},{dspec}]
  simp only [{localspec}] <;> decide +kernel
""")
L.append(f"""set_option maxHeartbeats 90000000 in
theorem catAtPage (p : Nat) (k : Fin 64) (hp : p ∈ {a.selCat}) : {cat} (64*p+k.val) = {S("dict")} ({S("catId")} p k.val) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
""")
L.append(route(a.selCat,lambda p:f'exact catPg{p} k'))
# General bank index navigation; exact target interval and old/cat membership predicates.
L.append(f"""theorem oldAt (i : Nat) (hp : 2≤i → (i-2)/64 ∈ {a.selOld}) : {old} i = {S("dict")} ({S("inId")} i) := by
  by_cases h0 : i=0
  · subst i
    rw [(Classical.choose_spec {oldns}.c6MidBank).2.1,Classical.choose_spec inId,Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec dP{ids[a.oldhead[0]]//64}]
    simp only [{dict_local_specs([a.oldhead[0]])}] <;> decide +kernel
  by_cases h1 : i=1
  · subst i
    rw [(Classical.choose_spec {oldns}.c6MidBank).2.2.1,Classical.choose_spec inId,Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec dP{ids[a.oldhead[1]]//64}]
    simp only [{dict_local_specs([a.oldhead[1]])}] <;> decide +kernel
  have h := oldAtPage ((i-2)/64) ⟨(i-2)%64,by omega⟩ (hp (by omega))
  rw [show 2+64*((i-2)/64)+(i-2)%64=i by omega] at h
  rw [Classical.choose_spec inId]
  simpa only [if_neg h0,if_neg h1] using h
theorem catAt (i : Nat) (hlo : 0≤i) (hp : i/64 ∈ {a.selCat}) : {cat} i = {S("dict")} ({S("catId")} (i/64) (i%64)) := by
  have h := catAtPage (i/64) ⟨i%64,by omega⟩ hp
  rw [show 64*(i/64)+i%64=i by omega] at h
  exact h
""")
# Output head proof from exact accepted c6MidBank first rows. Use chosen head mapping, checked constants.
L.append(f'''theorem tarAt (i : Nat) (hi : i<20131) : {tar} i = {S("dict")} ({S("outId")} i) := by
  by_cases h0 : i=0
  · subst i
    rw [(Classical.choose_spec {tarns}.c6MidBank).2.1,Classical.choose_spec outId,Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec dP{ids[a.tarhead[0]]//64}]
    simp only [{dict_local_specs([a.tarhead[0]])}] <;> decide +kernel
  by_cases h1 : i=1
  · subst i
    rw [(Classical.choose_spec {tarns}.c6MidBank).2.2.1,Classical.choose_spec outId,Classical.choose_spec dict,Classical.choose_spec dictPages,Classical.choose_spec dP{ids[a.tarhead[1]]//64}]
    simp only [{dict_local_specs([a.tarhead[1]])}] <;> decide +kernel
  have hp : (i-2)/64 ∈ {a.selTar} := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have h := tarAtPage ((i-2)/64) ⟨(i-2)%64,by omega⟩ hp
  rw [show 2+64*((i-2)/64)+(i-2)%64=i by omega] at h
  rw [Classical.choose_spec outId]
  simpa only [if_neg h0,if_neg h1] using h
''')
# ID relation over each final page (even old references known 2..max, odd catalogue exact bound)
oldlist=str(a.selOld);catlist=str(a.selCat)
P=lambda i:f'({ref} ({i})%2=0 → ({ref} ({i})/2 < 18115 ∧ (2≤{ref} ({i})/2 → ({ref} ({i})/2-2)/64 ∈ {oldlist}) ∧ {S("inId")} ({ref} ({i})/2) = {S("outId")} ({i}))) ∧ ({ref} ({i})%2≠0 → ({ref} ({i})/2 < 11068 ∧ ({ref} ({i})/2)/64 ∈ {catlist} ∧ {S("catId")} (({ref} ({i})/2)/64) (({ref} ({i})/2)%64) = {S("outId")} ({i})))'
# To avoid repeating long predicates/large page sets, theorem-only existential witness for the predicate itself.
L.append(f'theorem mapRel : ∃ P : Nat → Prop, P=(fun i=>{P("i")}) := ⟨_,rfl⟩\n')
for p in range(315):
 xs=list(range(64*p,min(20131,64*(p+1)))); tr=sorted({(i-2)//64 for i in xs if i>=2});cr=sorted({(a.refs[i]//2)//64 for i in xs if a.refs[i]%2});row_specs=",".join([f"Classical.choose_spec tarRowsP{v}" for v in tr]+[f"Classical.choose_spec catRowsP{v}" for v in cr])
 L.append(f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idPg{p} : ∀ k : Fin {min(64,20131-64*p)}, {S("mapRel")} ({64*p}+k.val) := by
  rw [Classical.choose_spec mapRel,Classical.choose_spec {sharedns}.c6FinalRef,Classical.choose_spec inId,Classical.choose_spec oldId,Classical.choose_spec catId,Classical.choose_spec catRows,Classical.choose_spec outId,Classical.choose_spec tarId,Classical.choose_spec tarRows,{row_specs}]
  decide +kernel
''')
# Finite binary page routing, last page has exact residual 35 rows.
def pages_route(lo,hi,indent='  '):
 if lo+1==hi:
  k=lo;start=64*k
  return indent+f'have h := idPg{k} ⟨i-{start},by omega⟩\n'+indent+f'rw [show {start}+(i-{start})=i by omega] at h\n'+indent+'exact h\n'
 mid=(lo+hi)//2
 return indent+f'by_cases h : i<{64*mid}\n'+indent+'· '+pages_route(lo,mid,indent+'  ').lstrip()+indent+'· '+pages_route(mid,hi,indent+'  ').lstrip()
L.append('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+f'theorem idEq (i : Nat) (hi : i<20131) : {S("mapRel")} i := by\n'+pages_route(0,315));L.append('end C6MapV4\n')
main=f'theorem OMA.solution : {sharedns}.H3'
L.append('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+main+f""" := by
  intro f ho hc i hi
  have h := C6MapV4.idEq i hi
  rw [Classical.choose_spec C6MapV4.mapRel] at h
  rw [C6MapV4.tarAt i hi]
  by_cases hp : {ref} i %2=0
  · obtain ⟨hb,hm,he⟩ := h.1 hp
    have e := C6MapV4.oldAt ({ref} i/2) hm
    rw [← he,← e]
    have hOld := ho ({ref} i/2) (by omega)
    rw [if_pos hb] at hOld
    exact hOld
  · obtain ⟨hb,hm,he⟩ := h.2 hp
    have e := C6MapV4.catAt ({ref} i/2) (by omega) hm
    rw [← he,← e]
    exact hc _ hb
""")
for page in pages:
 for x in page:assert masks[ids[x]]==x
for page in [masks[i:i+64] for i in range(0,len(masks),64)]:
 w=max(1,max(x.bit_length().bit_length() for x in page));words=[];off=[0]
 for x in page:
  words.extend(i+1 for i in range(x.bit_length()) if x>>i&1);off.append(w*len(words))
 packed=pack(words,w);offsets=pack(off,16)
 for i,x in enumerate(page):
  a0=(offsets>>(16*i))&65535;b0=(offsets>>(16*(i+1)))&65535;bits=(packed>>a0)&((1<<(b0-a0))-1)
  dec=0
  for k in range((b0-a0)//w):
   t=(bits>>(w*k))&((1<<w)-1);assert t>0;dec|=1<<(t-1)
  assert dec==x
out=''.join(L)
head,tail=out.split('end C6MapV4',1)
head=head.replace('namespace C6MapV4\n','namespace C6MapV4\nopen '+sharedns+'\n',1)
for name in ['c6FinalRef','c6SharedCatalogue']:
 head=head.replace(sharedns+'.'+name,name)
out=head+'end C6MapV4'+tail
assert out.count('(')==out.count(')');p=Path('C6-v6-page-local-source-only/p056-H3-whole-v6c-experimental.lean');p.write_text(out)
print('source bytes',len(out.encode()),'dict masks',len(masks),'rows',sum(map(len,pages)),'size limit',1850*1024)
if len(out.encode())>1850*1024:print('HELD OVERSIZE')
