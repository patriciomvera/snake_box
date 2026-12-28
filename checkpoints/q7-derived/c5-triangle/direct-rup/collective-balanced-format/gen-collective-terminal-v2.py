import pathlib,json,re,importlib.util,hashlib,subprocess,os,sys,tempfile
D=pathlib.Path(__file__).parent;spec=importlib.util.spec_from_file_location('enc',D/'variable-width-balanced-bank.py');enc=importlib.util.module_from_spec(spec);spec.loader.exec_module(enc)
J=(D/'P40331-Joint-Root-Midpoint.lean').read_text();root=re.search(r'^namespace (\S+)',J,re.M)[1];engine='import Lean\n'+(D/'ReplayFast-C4-accepted.lean').read_text();assert engine.startswith('import Lean')
ctx=json.loads((D/'balanced-tree-contexts-private.json').read_text())['contexts'];manifest=json.loads((D/'balanced-internal-source/manifest.json').read_text())['nodes'];nodes={x['name']:x for x in manifest};pk={}
def packet(n):
 if n not in pk:pk[n]=json.load(open(D/'balanced-packets-private'/(n+'.json')))
 return pk[n]
def bank(n):
 p=packet(n);return p['cut']+p['rows']
def bank_info(n,kind):
 if n=='R':thm=root+'.p40331MidPacket';look=root+'.p40331BankLookup';limit=32
 else:
  ns='OMA.R_'+nodes[n]['file'].removesuffix('.lean').replace('.','_');thm=ns+'.packet';look=ns+'.bankLookup';limit=nodes[n]['maxLits']
 return thm,look,limit,len(bank(n)) if kind=='all' else len(packet(n)['cut'])
def rawcode(mask):
 bits=[]
 while mask:
  b=mask&-mask;bits.append(b.bit_length()-1);mask^=b
 assert len(bits)<=64 and min(bits,default=1)>0 and max(bits,default=0)<=8191
 return sum(a<<(13*j) for j,a in enumerate(bits))
def folddec(n):return f'(List.range {n}).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
def indexexpr(vals,bits=14):
 pages=[sum(v<<(bits*j) for j,v in enumerate(vals[k:k+64]))for k in range(0,len(vals),64)];assert max(vals)<1<<bits
 for i,v in enumerate(vals):assert ((pages[i//64]>>(bits*(i%64)))&((1<<bits)-1))==v
 def tree(a,b):
  if b-a==1:return f'0x{pages[a]:x}'
  m=(a+b)//2;return f'(if page < {m} then {tree(a,m)} else {tree(m,b)})'
 return f'let page := i/64\n  let v : Nat := {tree(0,len(pages))}\n  (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def page_cases(count,prefix,ind=2):
 P=(count+63)//64
 def f(a,b,n):
  if b-a==1:
   k=64*a;return ' '*n+f'have h := {prefix}{a} ⟨i-{k},by omega⟩\n'+' '*n+f'rw [show {k}+(i-{k})=i by omega] at h\n'+' '*n+'exact h\n'
  m=(a+b)//2;return ' '*n+f'by_cases he{a}_{m} : i<{64*m}\n'+' '*n+'· '+f(a,m,n+2).lstrip()+' '*n+'· '+f(m,b,n+2).lstrip()
 return f(0,P,ind)
def emit(name,dag,seed_ids,output_ids,root_masks,in_proto,out_proto,packed):
 R=dag['roots'];assert R==len(seed_ids);depth=packed['depth'];nvars=packed['nvars'];steps=len(packed['blocks']);assert len(output_ids)==len(packed['outputSlots']);z=nodes[name];target=z['target'];parent=target.rsplit('.',1)[0];ins=ctx[name]['input'];outs=ctx[name]['output'];priorCount=0
 rootThm=root+'.p40331RootLookup';rootEq=f'(Classical.choose_spec {rootThm}).1';prevEq='';prevThm='';prevLim=32
 if ins:
  prevThm,prevLookup,prevLim,priorCount=bank_info(*ins);prevEq=f', (Classical.choose_spec {prevThm}).1, (Classical.choose_spec {prevLookup}).1'
 refs=[x if x<5054 else 5054+in_proto[x][0]for x in seed_ids];assert all(x<5054+priorCount for x in refs)
 raw=[rawcode(int(dag['nodes'][i]['mask'],16)) for i in range(R)];expr,pages=enc.encode(raw);assert all(int(dag['nodes'][i]['mask'],16)==(root_masks[x] if x<5054 else in_proto[x][1]) for i,x in enumerate(seed_ids));
 def tree(ids,d):
  if all(i>=R for i in ids):return f'(lf 0x{raw[0]:x})','(seedProof 0 (by decide))'
  if d==0:
   i=ids[0];assert i<R;return f'(lf 0x{raw[i]:x})',f'(seedProof {i} (by decide))'
  c=[tree(ids[k::4],d-1)for k in range(4)];return '(.node '+' '.join(x[0]for x in c)+')','⟨'+', '.join(x[1]for x in c)+'⟩'
 st,prf=tree(list(range(4**depth)),depth)
 # Raw literal store, exact codes and indexed correspondence to accepted ancestor witness.
 s=engine.replace('import Lean','import OMAReductions.'+parent.removeprefix('OMA.')+'\nimport Mathlib',1)+'\nnamespace CollectiveLeaf\nopen ReplayFast\nset_option maxRecDepth 65536 in\ndef s0 : Store4 := '+st+'\n'
 s+=f'''\ndef rootDec (w : Nat) : Nat := {folddec(32)}
def prevDec (w : Nat) : Nat := {folddec(prevLim)}
def seedMask (i : Nat) : Nat := get4 s0 i
def refAt (i : Nat) : Nat := {indexexpr(refs)}
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
'''
 if ins:s+=f'  if r<5054 then rootDec ((Classical.choose {rootThm}) r) else prevDec ((Classical.choose {prevThm}) (r-5054))\n'
 else:s+=f'  rootDec ((Classical.choose {rootThm}) r)\n'
 for k in range((R+63)//64):
  a=k*64;n=min(64,R-a);s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg{k} : ∀ i : Fin {n}, seedMask ({a}+i.val)=rhs ({a}+i.val) ∧ refAt ({a}+i.val)<{5054+priorCount} := by
  unfold rhs
  rw [{rootEq}{prevEq}]
  decide +kernel
'''
 s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<{R}) : seedMask i=rhs i ∧ refAt i<{5054+priorCount} := by
'''+page_cases(R,'inPg')
 hr=f'(hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose {rootThm}) j)))';hi=f' (hi : ∀ j < {priorCount}, Sat f (prevDec ((Classical.choose {prevThm}) j)))'if ins else '';args=' hi'if ins else ''
 s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) {hr}{hi} (i : Nat) (iok : i<{R}) : Sat f (seedMask i) := by
  have e := inEq i iok
  rw [e.1]
  unfold rhs
'''
 if ins:s+='  split\n  · exact hr _ (by assumption)\n  · exact hi _ (by omega)\n'
 else:s+='  exact hr _ e.2\n'
 s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) {hr}{hi} : Good4 f s0 := by
  apply init4
  let seedProof := seedOk f hr{args}
  exact {prf}
'''
 s+='\n'+'\n'.join(x['source']for x in packed['blocks']);s+='\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s'+str(steps)+' := by\n';prev='h'
 for i in range(steps):s+=f'  have h{i+1} := step{i} {prev}\n';prev=f'h{i+1}'
 s+=f'  exact {prev}\n'
 if outs:
  thm,look,lim,count=bank_info(*outs);slots=[v['slot']for v in packed['outputSlots']];assert count==len(slots);assert all(int(packed['outputSlots'][i]['mask'],16)==out_proto[x]for i,x in enumerate(output_ids))
  s+=f'''\ndef outDec (w : Nat) : Nat := {folddec(lim)}
def slotAt (i : Nat) : Nat := {indexexpr(slots)}
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose {thm}) i)
'''
  for k in range((count+63)//64):
   a=k*64;n=min(64,count-a);s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg{k} : ∀ i : Fin {n}, get4 s{steps} (slotAt ({a}+i.val))=wantedMask ({a}+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec {thm}).1, (Classical.choose_spec {look}).1]
  decide +kernel
'''
  s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<{count}) : get4 s{steps} (slotAt i)=wantedMask i := by
'''+page_cases(count,'outPg')
 s+='\nend CollectiveLeaf\n';s+=f'''\nset_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : {target} := by
  unfold {target}
  intro f
  dsimp only
  intro hr{args}
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr{args})
'''
 if outs:s+='  intro i hiOut\n  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)\n  rw [←CollectiveLeaf.outEq i hiOut]\n  exact h _\n'
 else:s+=f'  have q := h {packed["outputSlots"][0]["slot"]}\n  rw [show ReplayFast.get4 CollectiveLeaf.s{steps} {packed["outputSlots"][0]["slot"]} = 0 by decide +kernel] at q\n  exact ReplayFast.refute q\n'
 return s
