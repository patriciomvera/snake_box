"""Exact source-only shared catalogue; original archive rows only, no Lean runtime."""
from pathlib import Path
import json,hashlib,sys,re,zipfile,array
G=sys.argv[1];start=int(sys.argv[2]);assert G in ['R7','R21']and start>=32 and start%4==0 and start<=252
p=Path.cwd();a=p.parent/('c6-r7-restored-2355'if G=='R7'else'c6-r21-restored-0055')/'verify/monotone-next8-shared-catalogue-recovery';st=p/G
sha=lambda x:hashlib.sha256(x).hexdigest();plan=json.load(open(a/'plan.json'));nodes=plan['nodes'];leaves=[x for x in nodes if x['kind']=='packed_transition_leaf'];byMid={x['middle_id']:x for x in nodes if 'middle_id' in x};byTarget={x['target']:x for x in nodes};ls=leaves[start:start+4]
co=next(x for x in nodes if x['lo_index']==ls[0]['lo_index']and x['hi_index']==ls[-1]['hi_index']and x['depth']==6)
target=co['target'];parent=target.rsplit('.H',1)[0];root=target+'.R1';ns=lambda t:'OMA.R_'+t.replace('.','_');head=lambda t:'import OMAReductions.R_'+t.replace('.','_')+'\nimport Mathlib\n';N=ns(root);opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
zpath=(p.parent/'c6-r7-restored-2355/Q7-R7-balanced-full-source-PENDING.zip')if G=='R7'else(p.parent/'c6triangle-recovery-0000/Q7-R21-balanced-full-source-PENDING.zip')
hand=p.parent/'c6triangle-recovery-0000'/f'{G}-global-independent-eighth-roots-math-handoff';ha=json.load(open(hand/'HANDOFF-MANIFEST.json'));assert sha(zpath.read_bytes())==ha['archive_sha256'];z=zipfile.ZipFile(zpath);oldAudit=json.loads(z.read('SOURCE-ONLY-AUDIT.json'));oldHashes={k:hashlib.sha256(z.read(k)).hexdigest()for k in z.namelist()if k.endswith('.lean') and k in [f'reductions/{parent}.lean']};assert len(oldHashes)==1
# Only immediately required depth4 source is taken from exact immutable archive; no accepted parent modification.
parentSource=z.read(f'reductions/{parent}.lean').decode();assert len(parentSource.encode())<=524288
out=p/f'{G}-shared-balanced-p{start:03d}-{start+3:03d}-source-only';files={};records=[];graph={}
def emit(kind,t,s,children=None):
 f=out/kind/(t+'.lean');f.parent.mkdir(parents=True,exist_ok=True);b=s.encode();assert len(b)<=524288,(t,len(b));assert len(f.name.encode())<=255
 f.write_bytes(b);rel=str(f.relative_to(out));files[rel]=dict(sha256=sha(b),bytes=len(b));graph[t.rsplit('.R',1)[0] if kind=='reductions' else t]=dict(file=rel,sha256=sha(b),children=children or []);return rel
grand=parent.rsplit('.H',1)[0];gs=z.read(f'reductions/{grand}.lean').decode();emit('reductions',grand,gs,[grand+'.H1',grand+'.H2']);emit('reductions',parent,parentSource,[parent+'.H1',parent+'.H2'])
# Canonical exact snapshot and archived source ABI (parent witness is conjunction with three literal sample facts).
def bank(k):
 if k=='goal':return [json.load(open(a/(G+'-compact/meta.json')))['goal']],[0]
 if k=='roots':
  aa=json.load(open(a/'audit.json'));return aa['root_catalogue_ids'],list(map(lambda v:int(v,16),aa['root_masks']))
 i=int(k.split(':')[0][3:]);d=json.load(open(st/f'PRIVATE-mid-{i}.json'));ii=d['order'];mm=list(map(lambda v:int(v,16),d['masks']))
 if k.endswith(':after'):ii=ii+[i];mm=mm+[int(d['result'],16)]
 return ii,mm
def bexpr(k,i):
 if k=='goal':return '0'
 if k=='roots':return f'(Classical.choose {ns(nodes[0]["target"])}.c6RootBank) {i}'
 q=int(k.split(':')[0][3:]);m=byMid[q];b=f'(Classical.choose {ns(Path(m["file"]).stem)}.c6MidBank) {i}'
 return f'(if {i}<{m["bank_count"]} then {b} else {m["middle_result"]})'if k.endswith(':after')else b
def brw(k):
 if k=='goal':return []
 if k=='roots':return [f'(Classical.choose_spec {ns(nodes[0]["target"])}.c6RootBank).1']
 q=int(k.split(':')[0][3:]);m=byMid[q];return [f'(Classical.choose_spec {ns(Path(m["file"]).stem)}.c6MidBank).1']
initial=co['input_bank'];final=co['output_bank'];aa,am=bank(initial);bb,bm=bank(final);amap={j:i for i,j in enumerate(aa)};mask={i:m for i,m in zip(aa,am)};packet=[]
for num,x in enumerate(ls,start):
 C=json.load(open(st/f'PRIVATE-packet-{num:03d}.json'));bi,bmi=bank(x['input_bank']);bo,bmo=bank(x['output_bank']);assert sha(array.array('I',bi).tobytes())==C['input_ids_sha256'] and sha(array.array('I',bo).tobytes())==C['output_ids_sha256']
 for i,m in zip(bi,bmi):assert mask.get(i,m)==m;mask[i]=m
 for i,m in zip(bo,bmo):assert mask.get(i,m)==m;mask[i]=m
 seed=[bi[j]for j in C['seed_ids']];assert [hex(mask[i])for i in seed]==C['seed_masks']
 fresh=[bo[i]for i,r in enumerate(C['outrefs'])if r%2];slots=[r for r in C['outrefs']if r%2]
 packet.append(dict(kind='packet',num=num,ops=C['summary']['exact_ops'],seed=seed,fresh=fresh,refs=slots,C=C,interval=[x['lo_index'],x['hi_index']]))
 if num<start+3:
  mid=int(x['output_bank'].split(':')[0][3:]);m=byMid[mid];assert ls[num-start+1]['input_bank']==f'mid{mid}:after';assert ls[num-start+1]['lo_index']==x['hi_index']+2
  u,v=m['middle_left'],m['middle_right'];k=m['middle_pivot'];mask[mid]=int(m['middle_result'],16);assert (mask[u]^(1<<(2*k)))|(mask[v]^(1<<(2*k+1)))==mask[mid];packet.append(dict(kind='pivot',num=mid,ops=1,seed=[u,v],fresh=[mid],pivot=k,interval=[x['hi_index']+1,x['hi_index']+1]))
# Initial exact seed subset once; archive ID is provenance, not proof. All catalogue rows checked later by exact Lean kernel equality.
made=set();ext=set()
for x in packet:
 for i in x['seed']:
  if i not in made:assert i in amap;ext.add(i)
 assert not(set(x['fresh'])&made)and not(set(x['fresh'])&set(aa));made.update(x['fresh'])
ext=sorted(ext,key=amap.__getitem__);cat=ext[:];ix={i:j for j,i in enumerate(cat)}
for x in packet:
 x['before']=len(cat);assert all(i in ix for i in x['seed']);x['seedref']=[ix[i]for i in x['seed']]
 for i in x['fresh']:assert i not in ix;ix[i]=len(cat);cat.append(i)
 x['after']=len(cat)
assert sum(x['ops']for x in packet)==co['operations'];assert len(cat)==len(ix)
refs=[2*amap[i]if i in amap else 2*ix[i]+1 for i in bb] if final!='goal' else [2*ix[cat[-1]]+1]
if final!='goal':assert all((am[r//2]if r%2==0 else mask[cat[r//2]])==m for r,m in zip(refs,bm))
else:assert mask[cat[-1]]==0
def tree(xs):
 def f(a,b):
  if b-a==1:return xs[a]
  m=(a+b)//2;return f'(if page < {m} then {f(a,m)} else {f(m,b)})'
 return f(0,len(xs))
def idx(xs):
 bits=max(1,max(xs,default=0).bit_length());ps=[sum(v<<(bits*j)for j,v in enumerate(xs[i:i+64]))for i in range(0,len(xs),64)];assert all(((ps[i//64]>>(bits*(i%64)))&((1<<bits)-1))==v for i,v in enumerate(xs))
 return f'let page := i/64\n  let v : Nat := {tree(list(map(hex,ps)))}\n  (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def sparse(m,offset=1):
 return sum((j+offset)<<(13*k)for k,j in enumerate(i for i in range(m.bit_length())if (m>>i)&1))
def catExpr(ms,offset=1):
 cs=[sparse(m,offset)for m in ms];pairs=[]
 for q in range(0,len(cs),64):
  b=o=k=0;ls=cs[q:q+64]
  for j,w in enumerate(ls):o|=k<<(16*j);b|=w<<k;k+=max(1,w.bit_length());assert k<65536
  o|=k<<(16*len(ls));pairs.append((b,o))
  for j,w in enumerate(ls):
   a=(o>>(16*j))&65535;e=(o>>(16*(j+1)))&65535;assert (b>>a)&((1<<(e-a))-1)==w
 return f'let page := i/64\n  let pair : Nat × Nat := {tree([f"({hex(b)},{hex(o)})"for b,o in pairs])}\n  let k := i%64\n  let a := (pair.2 >>> (16*k)) &&& 65535\n  let b := (pair.2 >>> (16*(k+1))) &&& 65535\n  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)'
def catBody(ms):return catExpr(ms)+'\n  (List.range 128).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
def witness(name,exp):return opt+f'theorem {name} : ∃ b : Nat → Nat, b=(fun i : Nat => {exp}) := ⟨_,rfl⟩\n'
def valid(expr,count,var='i'):return f'∀ {var}<{count}, ∃ k, (({expr}) : Nat).testBit k ∧ f (k/2)=(k%2==0)'
def cv(c):return valid(f'(Classical.choose {N}.c6SharedCatalogue) i',c)
def trans(x,y):return f'∀ f : Nat → Bool, ({cv(x)}) → {cv(y)}'
def ov(i='i'):return bexpr(initial,i)
def nv(i='i'):return bexpr(final,i)
def cc(i='i'):return f'(Classical.choose {N}.c6SharedCatalogue) ({i})'
def rf(name,i):return f'(Classical.choose {N}.{name}) ({i})'
old=valid(ov(),len(aa));outv='False'if final=='goal'else valid(nv(),len(bb))
H1=f'∀ f : Nat → Bool, ({old}) → {cv(len(ext))}';H2=trans(len(ext),len(cat));H3=f'∀ f : Nat → Bool, ({old}) → ({cv(len(cat))}) → {outv}'
s=head(parent)+f'namespace {N}\n'+witness('c6SharedCatalogue',catBody([mask[i]for i in cat]))+witness('c6ExternalInputIndex',idx([amap[i]for i in ext]))+witness('c6FinalRef',idx(refs))+f'def H1 : Prop := {H1}\ndef H2 : Prop := {H2}\ndef H3 : Prop := {H3}\n{opt}theorem main : H1 → H2 → H3 → {ns(parent)}.H{target.rsplit(".H",1)[1]} := by\n  intro h1 h2 h3 f h\n  exact h3 f h (h2 f (h1 f h))\nend {N}\n'
emit('reductions',root,s,[root+'.H1',root+'.H2',root+'.H3'])
# Canonical range split / finite-page proof routing, shared equality checked only once per ingress/final output.
def route(a,b,pfx,lo=2):
 t=' '*lo
 if b-a==1:
  k=a*64;return t+f'have h := {pfx}{a} ⟨i-{k},by omega⟩\n'+t+f'rw [show {k}+(i-{k})=i by omega] at h\n'+t+'exact h\n'
 m=(a+b)//2;return t+f'by_cases hp{a}_{m} : i < {64*m}\n'+t+'· '+route(a,m,pfx,lo+2).lstrip()+t+'· '+route(m,b,pfx,lo+2).lstrip()
def pages(name,lo,hi,condition,rewrites):
 assert lo%64==0
 s=''
 for j in range(lo//64,(hi+63)//64):
  k=j*64;n=min(64,hi-k);s+=opt+f'theorem {name}Pg{j} : ∀ j : Fin {n}, {condition(f"{k}+j.val")} := by\n'+('  rw ['+', '.join(rewrites)+']\n'if rewrites else '')+'  decide +kernel\n'
 s+=opt+f'theorem {name}Eq (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {condition("i")} := by\n'+route(lo//64,(hi+63)//64,name+'Pg');return s
def ranges(n):
 q=(n+63)//64;assert q>=4;return [0,64*(q//4),64*(q//2),64*(3*q//4),n]
def split_ranges(t,n,hyps,body,finalSig):
 M=t+'.R1';MN=ns(M);cs=ranges(n);s=head(root)+f'namespace {MN}\n'
 for j,(lo,hi) in enumerate(zip(cs,cs[1:]),1):s+=f'def H{j} : Prop := {hyps} → ∀ i : Nat, {lo} ≤ i → i < {hi} → {body}\n'
 s+=f'theorem main : H1 → H2 → H3 → H4 → {finalSig} := by\n  intro a b c d f '+('ho hc'if t.endswith('.H3')else'hf')+' i hi\n'
 args='f ho hc'if t.endswith('.H3')else'f hf'
 for j,x in enumerate(cs[1:4],1):s+=f'  by_cases q{j} : i < {x}\n  · exact {"abcd"[j-1]} {args} i (by omega) q{j}\n'
 s+=f'  exact d {args} i (by omega) hi\nend {MN}\n';emit('reductions',M,s,[M+f'.H{i}'for i in range(1,5)]);return M,cs
M,cs=split_ranges(root+'.H1',len(ext),f'∀ f : Nat → Bool, ({old})',f'∃ k, ({cc()} : Nat).testBit k ∧ f (k/2)=(k%2==0)',N+'.H1')
for j,(lo,hi)in enumerate(zip(cs,cs[1:]),1):
 er=lambda i:rf('c6ExternalInputIndex',i);cond=lambda i:f'{er(i)} < {len(aa)} ∧ {cc(i)} = {ov(er(i))}'
 s=head(M)+'namespace C6Ext\n'+pages('ext',lo,hi,cond,[f'Classical.choose_spec {N}.c6ExternalInputIndex',f'Classical.choose_spec {N}.c6SharedCatalogue',*brw(initial)])+'end C6Ext\n'+opt+f'theorem OMA.solution : {ns(M)}.H{j} := by\n  intro f hf i hl hi\n  have e := C6Ext.extEq i hl hi\n  rw [e.2]\n  exact hf _ e.1\n';emit('proofs',M+f'.H{j}',s)
# Genuine balanced conditional prefix transitions, not a sequential ancestor chain.
def bal(a,b,t,pr):
 if b-a==1:packet[a]['target']=t;packet[a]['parent']=pr;return
 mid=(a+b)//2;R=t+'.R1';Q=ns(R);lo=packet[a]['before'];cut=packet[mid]['before'];hi=packet[b-1]['after'];s=head(pr)+f'namespace {Q}\ndef H1 : Prop := {trans(lo,cut)}\ndef H2 : Prop := {trans(cut,hi)}\ntheorem main : H1 → H2 → {ns(pr)}.H{t.rsplit(".H",1)[1]} := by\n  intro h1 h2 f h\n  exact h2 f (h1 f h)\nend {Q}\n';emit('reductions',R,s,[R+'.H1',R+'.H2']);bal(a,mid,R+'.H1',R);bal(mid,b,R+'.H2',R)
bal(0,len(packet),root+'.H2',root)
# Direct new-only shared bank Store4 engine copied from the actual R7 accepted architecture.
tmpl=next((p.parent/'c6-r7-restored-2355/verify/monotone-next8-eighth-pilot/shared-next8-source/proofs').glob('*.lean')).read_text();engine=tmpl[tmpl.index('namespace Replay'):tmpl.index('namespace C6NextNew')].strip();build=tmpl[tmpl.index('def build4 :'):tmpl.index('noncomputable def rootMask')];init=tmpl[tmpl.index('theorem seedOk'):tmpl.index('set_option maxRecDepth',tmpl.index('theorem seedInit'))]
def rawcode(x):
 m=int(x,16);v=[]
 while m:
  x=m&8191;assert 3<=x<=8191;v.append(x-1);m>>=13
 return hex(sum(x<<(13*j)for j,x in enumerate(v)))
for x in packet:
 t=x['target'];pr=x['parent'];a0,b0=x['before'],x['after'];goal=f'{ns(pr)}.H{t.rsplit(".H",1)[1]}'
 if x['kind']=='pivot':
  i,j=x['seedref'];u,v=(mask[z]for z in x['seed']);k=x['pivot'];w=mask[x['fresh'][0]];assert a0+1==b0
  s=head(pr)+opt+f'theorem OMA.solution : {goal} := by\n  intro f h i hi\n  by_cases he : i < {a0}\n  · exact h i he\n  · have eqi : i = {a0} := by omega\n    subst i\n    have hua := h {i} (by decide)\n    have hvb := h {j} (by decide)\n    have ea : {cc(str(i))} = {hex(u)} := by rw [Classical.choose_spec {N}.c6SharedCatalogue]; decide +kernel\n    have eb : {cc(str(j))} = {hex(v)} := by rw [Classical.choose_spec {N}.c6SharedCatalogue]; decide +kernel\n    rw [ea] at hua\n    rw [eb] at hvb\n    have zz := {ns(nodes[0]["target"])}.c6Resolve f {hex(u)} {hex(v)} {k} hua hvb\n    have ew : {cc(str(a0))} = (({hex(u)} : Nat) ^^^ 2^(2*{k})) ||| (({hex(v)} : Nat) ^^^ 2^(2*{k}+1)) := by rw [Classical.choose_spec {N}.c6SharedCatalogue]; decide +kernel\n    rw [ew]\n    exact zz\n';emit('proofs',t,s);continue
 C=x['C'];S=C['summary'];seeds=S['seed_count'];depth=S['depth'];slots=S['max_slot'];steps=S['blocks'];cnt=b0-a0;assert cnt>0
 newAt=[cnt]*slots
 for j,r in enumerate(x['refs']):assert r%2 and newAt[r//2]==cnt;newAt[r//2]=j
 newRefs=[r//2 for r in x['refs']];assert sum(y<cnt for y in newAt)==cnt
 raw=[int(v,16)for v in C['seed_masks']];assert all(y.bit_count()<=128 for y in raw)
 e=engine.replace('mkLits 64 v','mkLits 128 v')
 s=head(pr)+e+'\nnamespace C6SharedPacket\nopen Replay ReplayFast\n'+f'def refAt (i : Nat) : Nat := {idx(x["seedref"])}\ndef outRef (i : Nat) : Nat := {idx(newRefs)}\ndef newAt (i : Nat) : Nat := {idx(newAt)}\ndef seedCode (i : Nat) : Nat := {catExpr(raw,0)}\n  w\ndef rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)\ndef seedValue (i : Nat) : Nat := rawSeed (if i<{seeds} then i else 0)\n'+build.replace('build4 6 seedValue',f'build4 {depth} seedValue')+f'noncomputable def rootMask (i : Nat) : Nat := {cc()}\nnoncomputable def wantedMask (i : Nat) : Nat := {cc(f"{a0}+i")}\n'
 def paged(name,n,condition,body):
  s=''
  for j in range((n+63)//64):
   k=j*64;u=min(64,n-k);s+=opt+f'theorem {name}Pg{j} : ∀ i : Fin {u}, {condition(f"{k}+i.val")} := by\n'+body+'\n'
  s+=opt+f'theorem {name}Eq (i : Nat) (hi : i < {n}) : {condition("i")} := by\n'+route(0,(n+63)//64,name+'Pg');return s
 s+=paged('seed',seeds,lambda i:f'refAt ({i}) < {a0} ∧ rawSeed ({i}) = rootMask (refAt ({i}))',f'  unfold rootMask\n  rw [Classical.choose_spec {N}.c6SharedCatalogue]\n  decide +kernel')
 s+=init.replace('8702',str(a0)).replace('2066',str(seeds))
 for j,b in enumerate(C['blocks']):
  carry='['+', '.join(f'({k},{rawcode(m)})'for k,m in b['carry'])+']'
  s+=f'\n{opt}def p{j} : Prog := {b["program"]}\ndef a{j} : List (Nat × Nat) := {carry}\ndef s{j+1} := carry4 {depth} s{j} a{j}\n{opt}theorem ok{j} : fits4 (runProg {depth} (evenMask 34) (s{j},get4 s{j} 0) p{j}).1 a{j} = true := by decide +kernel\nset_option maxRecDepth 65536 in\ntheorem step{j} {{f : Nat → Bool}} (h : Good4 f s{j}) : Good4 f s{j+1} := splice4 h ok{j}\n'
 s+=f'\ntheorem allReplay {{f : Nat → Bool}} (h : Good4 f s0) : Good4 f s{steps} := by\n';prv='h'
 for j in range(steps):s+=f'  have h{j+1} := step{j} {prv}\n';prv=f'h{j+1}'
 s+=f'  exact {prv}\n'
 s+=paged('route',cnt,lambda i:f'outRef ({i}) < {slots} ∧ newAt (outRef ({i})) = ({i})','  decide +kernel')
 s+=paged('new',slots,lambda i:f'newAt ({i}) < {cnt} → wantedMask (newAt ({i})) = get4 s{steps} ({i})',f'  unfold wantedMask\n  rw [Classical.choose_spec {N}.c6SharedCatalogue]\n  decide +kernel')
 s+=f'end C6SharedPacket\nopen Replay ReplayFast C6SharedPacket\n{opt}theorem OMA.solution : {goal} := by\n  intro f h i hi\n  by_cases he : i < {a0}\n  · exact h i he\n  · have good := allReplay (seedInit f h)\n    have q : i-{a0} < {cnt} := by omega\n    have rr := routeEq (i-{a0}) q\n    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)\n    rw [rr.2] at ne\n    change Replay.Sat f ({cc("i")})\n    rw [show i = {a0}+(i-{a0}) by omega]\n    change Replay.Sat f (wantedMask (i-{a0}))\n    rw [ne]\n    exact good _\n';emit('proofs',t,s)
# Final canonical transfer once, never replay the inherited output masks per packet.
if final=='goal':
 s=head(root)+opt+f'theorem OMA.solution : {N}.H3 := by\n  intro f ho hc\n  have zz := hc {len(cat)-1} (by decide)\n  have eq : {cc(str(len(cat)-1))} = 0 := by rw [Classical.choose_spec {N}.c6SharedCatalogue]; decide +kernel\n  rw [eq] at zz\n  rcases zz with ⟨k,h,_⟩\n  simp at h\n';emit('proofs',root+'.H3',s)
else:
 M,cs=split_ranges(root+'.H3',len(bb),f'∀ f : Nat → Bool, ({old}) → ({cv(len(cat))})',f'∃ k, ({nv()} : Nat).testBit k ∧ f (k/2)=(k%2==0)',N+'.H3')
 for j,(lo,hi)in enumerate(zip(cs,cs[1:]),1):
  ref=lambda i:rf('c6FinalRef',i);cond=lambda i:f'(({ref(i)}%2=0 → {ref(i)}/2 < {len(aa)}) ∧ ({ref(i)}%2≠0 → {ref(i)}/2 < {len(cat)})) ∧ {nv(i)} = (if {ref(i)}%2=0 then {ov(f"({ref(i)}/2)")} else {cc(f"{ref(i)}/2")})'
  rewrites=[f'Classical.choose_spec {N}.c6FinalRef',*brw(initial),*brw(final),f'Classical.choose_spec {N}.c6SharedCatalogue'];rewrites=list(dict.fromkeys(rewrites))
  s=head(M)+'namespace C6Final\n'+pages('final',lo,hi,cond,rewrites)+'end C6Final\n'+opt+f'theorem OMA.solution : {ns(M)}.H{j} := by\n  intro f ho hc i hl hi\n  have e := C6Final.finalEq i hl hi\n  rw [e.2]\n  by_cases h : {ref("i")}%2=0\n  · rw [if_pos h]\n    exact ho _ (e.1.1 h)\n  · rw [if_neg h]\n    exact hc _ (e.1.2 h)\n';emit('proofs',M+f'.H{j}',s)
d=dict(status='SOURCE_ONLY exact independent eight-packet shared catalogue, no kernel or SAT',group=G,startPacket=start,endPacket=start+3,target=target,prior=parent,priorSourceSHA=sha(parentSource.encode()),archiveSHA=ha['archive_sha256'],planSHA=sha((a/'plan.json').read_bytes()),archiveOps=co['operations'],externalSeedCount=len(ext),catalogueCount=len(cat),newCount=len(cat)-len(ext),seedOccurrences=sum(len(x['seed'])for x in packet),rows=[{k:v for k,v in x.items()if k not in ('C','seed','fresh','seedref','refs')}for x in packet],allExactInputAndOutputMaps=True,sourceFiles=files,graph=graph,maxSourceBytes=max(v['bytes']for v in files.values()))
(out/'SOURCE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print(G,start,len(files),'scope',co['operations'],'ops','cat',len(cat),'ext',len(ext),'max',d['maxSourceBytes'],flush=True)
