import pathlib,re,json,hashlib,math
P=pathlib.Path;H=lambda b:hashlib.sha256(b).hexdigest()
exec(P('plan_U60a7_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
v7=P('emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])
src=P('U60a7-public-source');out=P('U60a7-root-physical-source-only');(out/'reductions').mkdir(parents=True,exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
rootids=bank(0);assert len(rootids)==3390 and max(max(data[i]) for i in rootids)<8192 and max(len(data[i])for i in rootids)<=64
R=(src/'U60a7Roots.lean').read_text();L=(src/'U60a7Link.lean').read_text()
defs=re.findall(r'^def (Roots[LR]{7}) .*? := (.*?)$',R,re.M);ths=re.findall(r'^theorem link(Roots[LR]{7}) .*? :=\n(.*?)(?=\n\s*(?:theorem|end) )',L,re.S|re.M);assert len(defs)==len(ths)==128
def flat(s):
 s=s.strip()
 if not s.startswith('⟨'):return [s]
 assert s.endswith('⟩');depth=0
 for i,c in enumerate(s[1:-1],1):
  if c in '⟨([':depth+=1
  if c in '⟩)]':depth-=1
  if c==','and not depth:return flat(s[1:i])+flat(s[i+1:-1])
 raise AssertionError
terms=[];masks=[]
for (name,d),(name2,t)in zip(defs,ths):
 assert name==name2;ms=list(map(int,re.findall(r'Valid f (\d+)',d)));tt=flat(t);assert len(ms)==len(tt);masks+=ms;terms+=tt
assert len(terms)==len(roots)==3713 and masks==[sum(1<<k for k in m)for m in roots]
base='[0,60,12,48,7]';pairs=[(11,19),(11,21),(11,55),(19,21),(19,25),(19,31),(19,47),(21,22),(21,25),(21,37),(21,38),(21,55)];ss='['+','.join(f'({a},{b})'for a,b in pairs)+']';parent='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1'
pn='OMA.R_'+parent.replace('.','_');target=parent+'.H3';r=target+'.R1';N='OMA.R_'+r.replace('.','_');imp='import OMAReductions.R_'+parent.replace('.','_');p=(src/'H4-parent.lean').read_text();assert H(p.encode())=='8162634cd1a79e2b62eb310a37106761785ea9b2c862fd446dc6e2b5c759670c'
stmt=re.search(r'^def H3 : Prop :=\n(.*?)\n\ntheorem main',p,re.S|re.M)[1];assert stmt.endswith('→ False');stmt=stmt[:-len('False')]+'∃ f : Nat → Bool, '+valid(N+'.u60Bank0',len(rootids))
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
s=f'{imp}\nimport Mathlib\nnamespace {N}\n{opt}theorem u60Bank0 : ∃ b : Nat → Nat, b = {decode(rootids)} := ⟨_,rfl⟩\ndef H1 : Prop :=\n{stmt}\ndef H2 : Prop :=\n∀ f : Nat → Bool, ({valid(N+".u60Bank0",len(rootids))}) → False\n{opt}theorem main : H1 → H2 → {pn}.H3 := by\n  intro h1 h2 d mem z inj adj ends l holes seen dbl _localSeen _localN orient\n  obtain ⟨f,h⟩ := h1 d mem z inj adj ends l holes seen dbl orient\n  exact h2 f h\nend {N}\n'
rf=out/'reductions'/(r+'.lean');rf.write_text(s);assert rf.stat().st_size<=524288
t=(src/'U19-physical-template.lean').read_text();assert H(t.encode())=='ca0b35d19ab5150619527b51c72fd0031b2b3307716732dbc8d46777db93bbe3';header=t[:t.index('namespace U19PhysicalBank')];header=re.sub(r'^import OMAReductions.R_.*', 'import OMAReductions.R_'+r.replace('.','_'),header,count=1,flags=re.M)
bname='U60a7PhysicalBank';s=header+f'namespace {bname}\nopen CertV Q7.Orbit001247 Q7.VReach Replay\ndef v (x : Nat) : Replay.Store := .tip (Replay.readBits 64 x)\ndef f := Replay.Store.fork\n{opt}private theorem carryCompact {{t d : List Nat}} {{p : Path}} {{m : Nat}} (h : Valid (total t p d) m) (bound : m < 2^5722 := by decide +kernel) : Valid (plus t p d) m := Q7.VReach.carry h bound\n'
def tree(xs,kind):
 if len(xs)==1:
  i=xs[0]
  if kind=='def':return f'(v 0x{word(i):x})'
  z=terms[i-1]
  if z.startswith('(carry ') and z.endswith(' (by decide +kernel))'):
   assert masks[i-1] < 2**5722
   z='(carryCompact '+z[len('(carry '):-len(' (by decide +kernel))')]+')'
  return z
 return ('(f '+tree(xs[::2],kind)+' '+tree(xs[1::2],kind)+')')if kind=='def'else('⟨'+tree(xs[::2],kind)+','+tree(xs[1::2],kind)+'⟩')
args=f'{{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p)\n    (sub : {base} ⊆ d) (fit : Fit {base} {ss} d)'
def top(xs,name,depth):
 global s
 if depth==5:
  s+=f'private def st{name} : Store := {tree(xs,"def")}\n{opt}private theorem b{name} {args} : Claims (plus t p d) st{name} :=\n  {tree(xs,"proof")}\n'
  return 'st'+name,f'(b{name} h ori sub fit)'
 a,b=top(xs[::2],name+'L',depth+1),top(xs[1::2],name+'R',depth+1)
 return f'(.fork {a[0]} {b[0]})',f'⟨{a[1]},{b[1]}⟩'
st,b=top(rootids,'',0);s+=f'def s0 : Store := {st}\n{opt}theorem link {args} : Claims (plus t p d) s0 :=\n  {b}\n'
bankN=N+'.u60Bank0';num=len(rootids);pages=list(range(0,num,64))
for j in pages:
 lim=min(64,num-j);s+=f'{opt}theorem rootPg{j} : ∀ i : Fin {lim}, ((Classical.choose {bankN}) ({j}+i.val))=Replay.get s0 ({j}+i.val) := by\n  rw [Classical.choose_spec {bankN}]\n  decide +kernel\n'
s+=f'{opt}theorem rootEq (i : Nat) (hi : i<{num}) : ((Classical.choose {bankN}) i)=Replay.get s0 i := by\n'
def route(a,b,d):
 global s
 pad=' '*d
 if b-a==1:
  j=pages[a];s+=f'{pad}have h := rootPg{j} ⟨i-{j},by omega⟩\n{pad}rw [show {j}+(i-{j})=i by omega] at h\n{pad}exact h\n';return
 m=(a+b)//2;s+=f'{pad}by_cases hh{d} : i < {pages[m]}\n{pad}·\n';route(a,m,d+2);s+=pad+'·\n';route(m,b,d+2)
route(0,len(pages),2);s+=f'end {bname}\nopen CertV Q7.Orbit001247 Q7.VReach\n{opt}theorem OMA.solution : {N}.H1 := by\n  intro d mem z inj adj ends l holes seen dbl _localSeen _localN orient\n  have incl : {base} ⊆ d := by\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n    rcases mem with {"|".join(["rfl"]*12)} <;> decide\n  have hp : Physical d l z :=\n    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp\n      (incl ((show CertV.ports ⊆ {base} by decide) hx))⟩\n  have fit : Fit {base} {ss} d := by\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n    rcases mem with {"|".join(["rfl"]*12)}\n'
for a,b in pairs:s+=f'    · exact ⟨({a},{b}),by decide,fun _ => Iff.rfl⟩\n'
s+=f'  refine ⟨plus l z d,?_⟩\n  intro i hi\n  rw [{bname}.rootEq i hi]\n  exact Replay.init ({bname}.link hp orient incl fit) i\n'
pf=out/'proofs'/(r+'.H1.lean');pf.write_text(s);print('root,physical bytes',rf.stat().st_size,pf.stat().st_size,'carry',s.count('(carryCompact '));assert pf.stat().st_size<=524288
for i in rootids:assert val(word(i))==masks[i-1]
audit=dict(status='SOURCE_ONLY exact U60a7 physical and genuine H3 group bank; no kernel/checker runtime',traceSHA='a2c8da060a51ef81b4ff7cb0b6edb18496d7edd0b30b7a949215bf290954061b',sourceCommit='380ce655d7e755c415bd973c3cccb572d789b1cc',parentActual='33b41c788c2eb7c3d7870ad3e4e2875367da09f4',parentSourceSHA=H(p.encode()),rootMaskMappingExact=len(masks),physicalRootCount=num,carryCompactCount=s.count('(carryCompact '),files={str(f.relative_to(out)):dict(sha256=H(f.read_bytes()),bytes=f.stat().st_size)for f in [rf,pf]},sourceRootsSHA=H(R.encode()),sourceLinkSHA=H(L.encode()),physicalTemplateSHA=H(t.encode()),bankIDsSHA=H(','.join(map(str,rootids)).encode()),geometryPairs=pairs,exactWordRoundtrip=True)
(out/'SOURCE-AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n');print(audit)
