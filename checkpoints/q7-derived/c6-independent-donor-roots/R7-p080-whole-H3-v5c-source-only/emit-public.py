"""Exact one-terminal page-local normalized shared ID candidate; no solver or Lean invocation."""
import audit_public as a
from pathlib import Path
import re,hashlib,json,math,sys
j=a.j;c=j['original']; src='' 
orig_import=a.s['3dd16bcc'].split('namespace ',1)[0];orig_import='import '+re.search(r'^import (OMAReductions\.\w+)',a.s['eb8b5815'],re.M)[1]+'\nimport Mathlib\n'
oldns=re.search(r'namespace ([\w.]+)',a.s['04e39b9d']).group(1);tarns=re.search(r'namespace ([\w.]+)',a.s['1c799702']).group(1);sharedns=re.search(r'namespace ([\w.]+)',a.s['3dd16bcc']).group(1)
old=f'(Classical.choose {oldns}.c6MidBank)';tar=f'(Classical.choose {tarns}.c6MidBank)';cat=f'(Classical.choose {sharedns}.c6SharedCatalogue)';ref=f'(Classical.choose {sharedns}.c6FinalRef)'
S=lambda n:f'(Classical.choose {n})'
hx=lambda n:hex(n)
pages=[a.old[i] for i in a.selOld]+[a.tar[i] for i in a.selTar]+[a.cats[i] for i in a.selCat]
assert all(0<len(p)<=64 for p in pages)
masks=sorted(set(x for p in pages for x in p)|set(a.tarhead+a.oldhead+[0,a.pivot]))
ids={m:i for i,m in enumerate(masks)}; width=(len(masks)-1).bit_length();assert width<=16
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
def table(n,typ,rows,default):return f'theorem {n} : ∃ f : Nat → {typ}, f=(fun p=>{selector(rows,default)}) := ⟨_,rfl⟩\n'
L=[orig_import,'namespace C6MapV4\n','set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n',
 'theorem dict : ∃ f : Nat → Nat, f=(fun i => let p := i/64\n let pair : Nat × Nat × Nat := '+selector([(i//64,sparse(masks[i:i+64])) for i in range(0,len(masks),64)],'(1,0,0)')+'\n let k := i%64\n let a := (pair.2.2 >>> (16*k)) &&& 65535\n let b := (pair.2.2 >>> (16*(k+1))) &&& 65535\n let w := (pair.2.1 >>> a) &&& ((1 <<< (b-a))-1)\n (List.range ((b-a)/pair.1)).foldl (fun m j => let t := (w >>> (pair.1*j)) &&& ((1 <<< pair.1)-1); if t=0 then m else m ||| (1 <<< (t-1))) 0) := ⟨_,rfl⟩\n',
 # exact parent decoder extracted byte-for-byte
]
decoder= a.region(a.s['04e39b9d'],'c6MidBank'); decoder=decoder[decoder.index('let words :='):decoder.index('st.2.2.2.2.reverse[k]?.getD 0')]+ 'st.2.2.2.2.reverse'
L.append('theorem decode : ∃ f : (Nat × Nat) → List Nat, f=(fun pair =>\n '+decoder+') := ⟨_,rfl⟩\n')
# Original selected compact page pair tables and independent fast ID tables.
for name,sel,source,orig in [('old',a.selOld,a.old,a.op),('tar',a.selTar,a.tar,a.tp),('cat',a.selCat,a.cats,None)]:
 if orig is not None:L.append(table(name+'Pair','Nat × Nat',[(p,f'({hx(orig[p][0])},{orig[p][1]})') for p in sel],'(0,0)'))
 L.append(table(name+'Rows','Nat',[(p,hx(pack([ids[x] for x in source[p]+[0]*(64-len(source[p]))],width))) for p in sel],'0'))
 mask=(1<<width)-1
 L.append(f'theorem {name}Id : ∃ f : Nat → Nat → Nat, f=(fun p k=>({S(name+"Rows")} p >>> ({width}*k)) &&& {mask}) := ⟨_,rfl⟩\n')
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
 L.append(route(sel,lambda p:'rfl'))
 full = a.old if name=='old' else a.tar
 for p in sel:
  if len(full[p])==64:
   L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}Norm{p} : {S("decode")} ({S(name+"Pair")} {p}) = List.ofFn (fun t : Fin 64 => {S("dict")} ({S(name+"Id")} {p} t.val)) := by
  rw [Classical.choose_spec decode,Classical.choose_spec {name}Pair,Classical.choose_spec dict,Classical.choose_spec {name}Id,Classical.choose_spec {name}Rows]
  decide +kernel
""")
  else:
   L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}Norm{p} : ∀ k : Fin 64, ({S("decode")} ({S(name+"Pair")} {p}))[k.val]?.getD 0 = {S("dict")} ({S(name+"Id")} {p} k.val) := by
  rw [Classical.choose_spec decode,Classical.choose_spec {name}Pair,Classical.choose_spec dict,Classical.choose_spec {name}Id,Classical.choose_spec {name}Rows]
  decide +kernel
""")
 L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem {name}AtPage (p : Nat) (k : Fin 64) (hp : p ∈ {sel}) : {bankfn} (2+64*p+k.val) = {S("dict")} ({S(name+"Id")} p k.val) := by
  rw [{name}Lookup p k hp]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
""")
 L.append(route(sel,lambda p:f'rw [{name}Norm{p},indexOfFn]' if len(full[p])==64 else f'exact {name}Norm{p} k'))
for p in a.selCat:
 b=64*p
 L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem catPg{p} : ∀ k : Fin 64, {cat} ({b}+k.val) = {S("dict")} ({S("catId")} {p} k.val) := by
  rw [Classical.choose_spec {sharedns}.c6SharedCatalogue,Classical.choose_spec dict,Classical.choose_spec catId,Classical.choose_spec catRows]
  decide +kernel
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
    rw [(Classical.choose_spec {oldns}.c6MidBank).2.1,Classical.choose_spec inId,Classical.choose_spec dict]
    decide +kernel
  by_cases h1 : i=1
  · subst i
    rw [(Classical.choose_spec {oldns}.c6MidBank).2.2.1,Classical.choose_spec inId,Classical.choose_spec dict]
    decide +kernel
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
L.append(f'''theorem tarAt (i : Nat) (hi : i<23598) : {tar} i = {S("dict")} ({S("outId")} i) := by
  by_cases h0 : i=0
  · subst i
    rw [(Classical.choose_spec {tarns}.c6MidBank).2.1,Classical.choose_spec outId,Classical.choose_spec dict]
    decide +kernel
  by_cases h1 : i=1
  · subst i
    rw [(Classical.choose_spec {tarns}.c6MidBank).2.2.1,Classical.choose_spec outId,Classical.choose_spec dict]
    decide +kernel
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
P=lambda i:f'({ref} ({i})%2=0 → ({ref} ({i})/2 < 22261 ∧ (2≤{ref} ({i})/2 → ({ref} ({i})/2-2)/64 ∈ {oldlist}) ∧ {S("inId")} ({ref} ({i})/2) = {S("outId")} ({i}))) ∧ ({ref} ({i})%2≠0 → ({ref} ({i})/2 < 11480 ∧ ({ref} ({i})/2)/64 ∈ {catlist} ∧ {S("catId")} (({ref} ({i})/2)/64) (({ref} ({i})/2)%64) = {S("outId")} ({i})))'
# To avoid repeating long predicates/large page sets, theorem-only existential witness for the predicate itself.
L.append(f'theorem mapRel : ∃ P : Nat → Prop, P=(fun i=>{P("i")}) := ⟨_,rfl⟩\n')
for p in range(369):
 L.append(f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idPg{p} : ∀ k : Fin {min(64,23598-64*p)}, {S("mapRel")} ({64*p}+k.val) := by
  rw [Classical.choose_spec mapRel,Classical.choose_spec {sharedns}.c6FinalRef,Classical.choose_spec inId,Classical.choose_spec oldId,Classical.choose_spec oldRows,Classical.choose_spec catId,Classical.choose_spec catRows,Classical.choose_spec outId,Classical.choose_spec tarId,Classical.choose_spec tarRows]
  decide +kernel
''')
# Exact full pages routed by page index, last 46 rows handled separately.
allFull=list(range(368))
L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idAtPage (p : Nat) (k : Fin 64) (hp : p ∈ {allFull}) : {S("mapRel")} (64*p+k.val) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
""")
L.append(route(allFull,lambda p:f'exact idPg{p} k'))
L.append(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idEq (i : Nat) (hi : i<23598) : {S("mapRel")} i := by
  by_cases h : i<23552
  · have hp : i/64 ∈ {allFull} := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have e := idAtPage (i/64) ⟨i%64,by omega⟩ hp
    rw [show 64*(i/64)+i%64=i by omega] at e
    exact e
  · have e := idPg368 ⟨i-23552,by omega⟩
    rw [show 23552+(i-23552)=i by omega] at e
    exact e
end C6MapV4
""")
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
head=head.replace('namespace C6MapV4\n','namespace C6MapV4\nopen Classical\ntheorem cs.{u} {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : p (Classical.choose h) := Classical.choose_spec h\n',1)
marker=' := Classical.choose_spec h\n';pre,body=head.split(marker,1)
head=pre+marker+body.replace('Classical.choose_spec','cs').replace('Classical.choose','choose')
out=head+'end C6MapV4'+tail
assert out.count('(')==out.count(')');p=Path(sys.argv[2]);p.write_text(out)
print('source bytes',len(out.encode()),'dict masks',len(masks),'rows',sum(map(len,pages)),'size limit',1850*1024)
if len(out.encode())>1850*1024:print('HELD OVERSIZE')
