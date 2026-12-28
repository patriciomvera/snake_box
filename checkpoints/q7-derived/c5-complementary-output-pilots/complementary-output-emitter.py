import pathlib,re,hashlib,json,runpy,sys
D=pathlib.Path(sys.argv[1]).resolve()
m=runpy.run_path(str(D/'materialize-terminal-repair.py'))
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def indexexpr(v,bits):
 pages=[sum(x<<(bits*j) for j,x in enumerate(v[k:k+64])) for k in range(0,len(v),64)]
 def tree(a,b):
  if b-a==1:return hex(pages[a])
  n=(a+b)//2;return f'(if page < {n} then {tree(a,n)} else {tree(n,b)})'
 for i,x in enumerate(v):assert (pages[i//64]>>(bits*(i%64)))&((1<<bits)-1)==x
 return f'let page := i/64\n  let v : Nat := {tree(0,len(pages))}\n  (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def tree_cases(count,size,prefix,extra='',indent=2):
 P=(count+size-1)//size
 def go(a,b,n):
  if b-a==1:
   k=size*a
   return ' '*n+f'have h := {prefix}{a} ⟨i-{k},by omega⟩\n'+' '*n+f'rw [show {k}+(i-{k})=i by omega] at h\n'+' '*n+f'exact h{extra}\n'
  mid=(a+b)//2
  return ' '*n+f'by_cases e{a}_{mid} : i<{size*mid}\n'+' '*n+'· '+go(a,mid,n+2).lstrip()+' '*n+'· '+go(mid,b,n+2).lstrip()
 return go(0,P,indent)
def scoped(thm):
 return 'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+thm
def emit(c):
 old=(D/c['file']).read_text();assert sha(old)==c['oldSHA']
 z,_=m['patch'](old);s,n=m['seed_patch'](z);assert sha(s)==c['newSHA']
 target=c['target'];par=target.rsplit('.',1)[0];hnum=target[-1]
 parent=(D/c['ancestors'][-1][0]).read_text()
 h=re.search(r'^def H'+hnum+r' : Prop :=\n(.*?)(?=^def H[1-4] : Prop :=|^theorem main)',parent,re.M|re.S)[1].strip()
 h=h.replace('Classical.choose packet','Classical.choose '+par+'.packet')
 count=int(re.search(r'theorem outEq \(i : Nat\) \(hi : i<(\d+)\)',s)[1])
 outref=s[s.index('def outRef (i'):s.index('noncomputable def wantedMask')]
 pages=[int(v,16) for v in re.findall(r'0x([0-9a-fA-F]+)',outref)]
 vals=[(pages[i//64]>>(15*(i%64)))&32767 for i in range(count)]
 outR=s[s.index('noncomputable def outRhs'):s.index('set_option maxRecDepth',s.index('noncomputable def outRhs'))]
 lim=int(re.search(r'else if r<(\d+) then prevDec',outR)[1]);endstore=re.search(r'else get4 (s\d+) \(r-'+str(lim)+r'\)',outR)[1]
 fresh=[i for i,r in enumerate(vals) if r>=lim];assert fresh and len(fresh)<count
 bitmask=sum(1<<i for i in fresh);N=len(fresh);ordmap={i:j for j,i in enumerate(fresh)};newAt=[ordmap.get(i,0) for i in range(count)]
 ns=target.replace('.','_',0).replace('.H'+hnum,'_H'+hnum+'_R1')
 # target OMA.R_... .H<n>, new ns OMA.R_..._H<n>_R1
 assert ns.startswith('OMA.R_') and ns.endswith('_R1')
 insert=f'(∀ j < {count}, ∃ k,'
 assert h.count(insert)==1
 hs=[h.replace(insert,f'(∀ j < {count}, (Classical.choose newIndexMask).testBit j = {b} → ∃ k,') for b in ['false','true']]
 assert all(len(v)<=2000 for v in hs)
 root='import '+par.replace('OMA.','OMAReductions.')+'\nimport Mathlib\n\nnamespace '+ns+'\n\ntheorem newIndexMask : ∃ m : Nat, m = '+hex(bitmask)+' := ⟨_, rfl⟩\n\n'
 root+='\n\n'.join('def H'+str(i+1)+' : Prop :=\n  '+v for i,v in enumerate(hs))
 root+='\n\ntheorem main : H1 → H2 → '+target+' := by\n  intro h1 h2\n  unfold '+target+'\n  intro f\n  dsimp only\n  intro hr hi j hj\n  by_cases h : (Classical.choose newIndexMask).testBit j = true\n  · exact h2 f hr hi j hj h\n  · exact h1 f hr hi j hj (Bool.eq_false_iff.mpr h)\n\nend '+ns+'\n'
 oldmain=s[s.index('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem OMA.solution'):]
 newimport='import '+ns.replace('OMA.','OMAReductions.')+'\nimport Mathlib\n'
 mask=f'(Classical.choose {ns}.newIndexMask)'
 mask_spec=f'(Classical.choose_spec {ns}.newIndexMask)'
 rwd=re.search(r'^  rw \[(.*)\]\n  decide \+kernel',s[s.index('theorem outPg0'):],re.M)[1]
 # Preserve all exact decoder/ancestor specification equalities from original accepted backend.
 rw='  rw ['+rwd+']\n  decide +kernel\n'
 wanted=s[s.index('noncomputable def wantedMask'):s.index('noncomputable def outRhs')]
 outdec=s[s.index('def outDec (w'):s.index('def outRef (i')]
 rootdec=s[s.index('def rootDec (w'):s.index('def refAt (i')]
 sat=s[s.index('def Sat (f'):s.index('def merge (x')]
 inheritedR=outR.replace('noncomputable def outRhs','noncomputable def inheritedRhs')
 inheritedR=re.sub(r'else if r<'+str(lim)+r' then (.*?) else get4 '+endstore+r' \(r-'+str(lim)+r'\)',r'else \1',inheritedR,flags=re.S)
 assert 'get4' not in inheritedR and 'else if' not in inheritedR
 inh=newimport+'namespace ReplayFast\n'+sat+'end ReplayFast\n\nnamespace CollectiveLeaf\nopen ReplayFast\n'+rootdec+outdec+outref+wanted+inheritedR+'\n'
 for k in range((count+63)//64):
  a=64*k;nn=min(64,count-a)
  inh+=scoped(f'theorem outPg{k} : ∀ i : Fin {nn}, {mask}.testBit ({a}+i.val) = false → (wantedMask ({a}+i.val)=inheritedRhs ({a}+i.val) ∧ outRef ({a}+i.val)<{lim}) := by\n  unfold wantedMask inheritedRhs\n  rw [{mask_spec}, {rwd}]\n  decide +kernel\n\n')
 inh+=scoped(f'theorem outEq (i : Nat) (hi : i<{count}) (hm : {mask}.testBit i = false) : wantedMask i=inheritedRhs i ∧ outRef i<{lim} := by\n')+tree_cases(count,64,'outPg',' hm')+'\nend CollectiveLeaf\n\n'
 inh+=scoped(f'theorem OMA.solution : {ns}.H1 := by\n  unfold {ns}.H1\n  intro f\n  dsimp only\n  intro hr hi i hiOut hm\n  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)\n  have eq := CollectiveLeaf.outEq i hiOut hm\n  rw [eq.1]\n  unfold CollectiveLeaf.inheritedRhs\n  dsimp only\n  by_cases hroot : CollectiveLeaf.outRef i < 5054\n  · rw [if_pos hroot]\n    exact hr _ hroot\n  · rw [if_neg hroot]\n    exact hi _ (by have e := eq.2; omega)\n')
 # Keep original corrected chronological replay exactly up through wantedMask. Remove only mixed output check.
 freshsrc=s[:s.index('noncomputable def outRhs')].replace(s.split('\n')[0]+'\nimport Mathlib\n',newimport,1)
 assert freshsrc.startswith(newimport)
 freshsrc+='\ndef freshAt (i : Nat) : Nat := '+indexexpr(fresh,13)+'\ndef newAt (i : Nat) : Nat := '+indexexpr(newAt,max(1,(N-1).bit_length()))+'\n'
 for k in range((count+63)//64):
  a=64*k;nn=min(64,count-a)
  freshsrc+=scoped(f'theorem routePg{k} : ∀ i : Fin {nn}, {mask}.testBit ({a}+i.val) = true → (newAt ({a}+i.val)<{N} ∧ freshAt (newAt ({a}+i.val))={a}+i.val) := by\n  rw [{mask_spec}]\n  decide +kernel\n\n')
 freshsrc+=scoped(f'theorem routeEq (i : Nat) (hi : i<{count}) (hm : {mask}.testBit i = true) : newAt i<{N} ∧ freshAt (newAt i)=i := by\n')+tree_cases(count,64,'routePg',' hm')+'\n'
 simp=re.search(r'^  simp only \[(s\d+.*?), seedValue, rhs\]\n  rw \[',s[s.index('theorem outPg0'):],re.M)
 assert simp
 simptext=simp[1]+']'
 for k in range((N+15)//16):
  a=16*k;nn=min(16,N-a)
  freshsrc+=scoped(f'theorem newPg{k} : ∀ i : Fin {nn}, wantedMask (freshAt ({a}+i.val))=get4 {endstore} (outRef (freshAt ({a}+i.val))-{lim}) := by\n  unfold wantedMask\n  simp only [{simptext}\n  rw [seedExpand, {rwd}]\n  decide +kernel\n\n')
 freshsrc+=scoped(f'theorem newEq (i : Nat) (hi : i<{N}) : wantedMask (freshAt i)=get4 {endstore} (outRef (freshAt i)-{lim}) := by\n')+tree_cases(N,16,'newPg')+'\nend CollectiveLeaf\n\n'
 freshsrc+=scoped(f'theorem OMA.solution : {ns}.H2 := by\n  unfold {ns}.H2\n  intro f\n  dsimp only\n  intro hr hi\n  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)\n  intro i hiOut hm\n  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)\n  have route := CollectiveLeaf.routeEq i hiOut hm\n  have e := CollectiveLeaf.newEq (CollectiveLeaf.newAt i) route.1\n  rw [route.2] at e\n  rw [e]\n  exact h _\n')
 assert all(len(q.encode())<=524288 for q in [root,inh,freshsrc])
 return {'root':root,'inherited':inh,'new':freshsrc,'stats':{'count':count,'new':N,'inherited':count-N,'threshold':lim,'maskSHA':sha(hex(bitmask)),'rootBytes':len(root.encode()),'inhBytes':len(inh.encode()),'newBytes':len(freshsrc.encode()),'oldSHA':c['newSHA'],'rootSHA':sha(root),'inheritedSHA':sha(inh),'newSHA':sha(freshsrc),'hypChars':[len(x) for x in hs]}}
if __name__=='__main__':print(json.dumps(emit(json.loads(pathlib.Path(sys.argv[2]).read_text()))))
