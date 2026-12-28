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
def emit(name,dag,seed_ids,output_ids,root_masks,in_proto,out_proto,packed,generated_ids):
 R=dag['roots'];assert R==len(seed_ids);depth=packed['depth'];nvars=packed['nvars'];steps=len(packed['blocks']);assert len(generated_ids)==len(packed['outputSlots']);z=nodes[name];target=z['target'];parent=target.rsplit('.',1)[0];ins=ctx[name]['input'];outs=ctx[name]['output'];priorCount=0
 rootThm=root+'.p40331RootLookup';rootEq=f'(Classical.choose_spec {rootThm}).1';prevEq='';prevThm='';prevLim=32
 if ins:
  prevThm,prevLookup,prevLim,priorCount=bank_info(*ins);prevEq=f', (Classical.choose_spec {prevThm}).1, (Classical.choose_spec {prevLookup}).1'
 refs=[x if x<5054 else 5054+in_proto[x][0]for x in seed_ids];assert all(x<5054+priorCount for x in refs)
 assert all(int(dag['nodes'][i]['mask'],16)==(root_masks[x] if x<5054 else in_proto[x][1]) for i,x in enumerate(seed_ids))
 s=engine.replace('import Lean','import OMAReductions.'+parent.removeprefix('OMA.')+'\nimport Mathlib',1)+'\nnamespace CollectiveLeaf\nopen ReplayFast\n'
 s+=f'''
def rootDec (w : Nat) : Nat := {folddec(32)}
def prevDec (w : Nat) : Nat := {folddec(prevLim)}
def refAt (i : Nat) : Nat := {indexexpr(refs)}
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
'''
 if ins:s+=f'  if r<5054 then rootDec ((Classical.choose {rootThm}) r) else prevDec ((Classical.choose {prevThm}) (r-5054))\n'
 else:s+=f'  rootDec ((Classical.choose {rootThm}) r)\n'
 s+=f'''
noncomputable def seedValue (i : Nat) : Nat := rhs (if i<{R} then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
noncomputable def s0 : Store4 := build4 {depth} seedValue

theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
'''
 for k in range((R+63)//64):
  a=k*64;n=min(64,R-a);s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg{k} : ∀ i : Fin {n}, refAt ({a}+i.val)<{5054+priorCount} := by decide
'''
 s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<{R}) : refAt i<{5054+priorCount} := by
'''+page_cases(R,'inPg')
 hr=f'(hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose {rootThm}) j)))';hi=f' (hi : ∀ j < {priorCount}, Sat f (prevDec ((Classical.choose {prevThm}) j)))'if ins else '';args=' hi'if ins else ''
 s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) {hr}{hi} (i : Nat) (iok : i<{R}) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
'''
 if ins:s+='  split\n  · exact hr _ (by assumption)\n  · exact hi _ (by omega)\n'
 else:s+='  exact hr _ e\n'
 s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) {hr}{hi} : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr{args} _ (by assumption)
  · exact seedOk f hr{args} 0 (by decide)
'''
 def unfoldStore(k):return ', '.join([f's{i}'for i in range(k,-1,-1)]+['seedValue','rhs'])
 blocks=[]
 for j,b in enumerate(packed['blocks']):
  t=b['source'];t=t.replace(f'def s{j+1} :=',f'noncomputable def s{j+1} :=')
  t=t.replace(':= by decide +kernel',f':= by\n  simp only [{unfoldStore(j)}]\n  rw [{rootEq}{prevEq}]\n  decide +kernel',1);blocks.append(t)
 s+='\n'+'\n'.join(blocks);s+='\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s'+str(steps)+' := by\n';prev='h'
 for i in range(steps):s+=f'  have h{i+1} := step{i} {prev}\n';prev=f'h{i+1}'
 s+=f'  exact {prev}\n'
 if outs:
  thm,look,lim,count=bank_info(*outs);assert count==len(output_ids);slots={x:v['slot']for x,v in zip(generated_ids,packed['outputSlots'])};assert all(int(v['mask'],16)==out_proto[x]for x,v in zip(generated_ids,packed['outputSlots']))
  outrefs=[(5054+priorCount+slots[x])if x in slots else x if x<5054 else 5054+in_proto[x][0]for x in output_ids]
  s+=f'''
def outDec (w : Nat) : Nat := {folddec(lim)}
def outRef (i : Nat) : Nat := {indexexpr(outrefs,bits=15)}
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose {thm}) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose {rootThm}) r)
'''
  if ins:s+=f'  else if r<{5054+priorCount} then prevDec ((Classical.choose {prevThm}) (r-5054)) else get4 s{steps} (r-{5054+priorCount})\n'
  else:s+=f'  else get4 s{steps} (r-5054)\n'
  # Deduplicate identical ancestor witness rewrites; output bank may be distinct from input.
  eqs=[rootEq]+([f'(Classical.choose_spec {prevThm}).1',f'(Classical.choose_spec {prevLookup}).1']if ins else [])+[f'(Classical.choose_spec {thm}).1',f'(Classical.choose_spec {look}).1'];eqs=list(dict.fromkeys(eqs))
  for k in range((count+63)//64):
   a=k*64;n=min(64,count-a);s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg{k} : ∀ i : Fin {n}, wantedMask ({a}+i.val)=outRhs ({a}+i.val) := by
  unfold wantedMask outRhs
  simp only [{unfoldStore(steps)}]
  rw [{', '.join(eqs)}]
  decide +kernel
'''
  s+=f'''
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<{count}) : wantedMask i=outRhs i := by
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
 if outs:
  s+='  intro i hiOut\n  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)\n  rw [CollectiveLeaf.outEq i hiOut]\n  unfold CollectiveLeaf.outRhs\n  split\n  · exact hr _ (by assumption)\n'
  if ins:s+='  split\n  · exact hi _ (by omega)\n  exact h _\n'
  else:s+='  exact h _\n'
 else:s+=f'  have q := h {packed["outputSlots"][0]["slot"]}\n  rw [show ReplayFast.get4 CollectiveLeaf.s{steps} {packed["outputSlots"][0]["slot"]} = 0 by decide +kernel] at q\n  exact ReplayFast.refute q\n'
 return s
