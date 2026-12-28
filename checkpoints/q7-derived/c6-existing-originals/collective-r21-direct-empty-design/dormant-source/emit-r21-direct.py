from pathlib import Path
from array import array
import json,hashlib,re,subprocess,os
p=Path.cwd();b=p/'shared-R7-recovery';prior=b/'higher-sib23-private/direct-empty-h2-only-fixed';A=p/'R21-restore';out=b/'higher-sib23-private/collective-r21-direct-empty';assert not out.exists();out.mkdir()
import sys,shutil
orig=out/'R21-original-pinned.lean';shutil.copyfile(Path(sys.argv[1]),orig)
assert hashlib.sha256(orig.read_bytes()).hexdigest()=='8068c94fa2f230a26ec690fe0b6cfa996ef160142ce40918cb7b3361125831ce'
def ext(a,f):return subprocess.check_output(['tar','--zstd','-xOf',str(A/a),f])
m=json.loads(ext('Q7-C6-R21-compact-recovery.tar.zst','R21-compact/meta.json'));N,base,goal=m['nodes'],m['base'],m['goal'];L,R,P=(array('I')for _ in range(3))
for arr,k in ((L,'left'),(R,'right'),(P,'pivot')):
 z=ext('Q7-C6-R21-compact-recovery.tar.zst','R21-compact/'+k);assert hashlib.sha256(z).hexdigest()==m['sha256'][k];arr.frombytes(z);assert len(arr)==N
del z
cut=5988160;bank=set();tail=set();todo=[goal]
while todo:
 i=todo.pop()
 if i<=cut:bank.add(i);continue
 if i in tail:continue
 tail.add(i);todo.extend((L[i],R[i]))
learn=sorted(i for i in bank if i>=base);roots=sorted(i for i in bank if i<base);assert (len(learn),len(roots),len(tail))==(70,10,100)
cnf=ext('Q7-six-R21-regenerated-LRAT.tar.zst','exactR21.cnf');assert hashlib.sha256(cnf).hexdigest()=='9acab414dc84257b2dd05387e2055fff0763e8468bb1d0f16657e0961ac68a62'
mask=lambda xs:sum(1<<(2*abs(x)+(x<0))for x in set(xs))
lines=cnf.splitlines();n,k=map(int,lines[0].split()[2:]);mm=[0]+[mask(map(int,l.split()[:-1])) for l in lines[1:]];assert len(mm)==base
for i in range(base,goal+1):
 l,r,k=L[i],R[i],P[i];u,v=mm[l],mm[r];x=1<<(2*k);y=x<<1
 if not(u&x and v&y):assert u&y and v&x;u,v=v,u
 mm.append((u^x)|(v^y))
assert mm[goal]==0
def ls(m):
 a=[]
 while m:
  k=(m&-m).bit_length()-1;m^=1<<k;a.append(-(k//2)if k%2 else k//2)
 return a
groups=[learn[:35],learn[35:],roots];lits=[[ls(mm[i])for i in g]for g in groups];assert max(abs(x)for cs in lits for c in cs for x in c)<=176
def litlist(c):return '['+','.join(map(str,c))+']'
def member(cs):return '∀ c∈(['+','.join(litlist(c)for c in cs)+']:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs'
s=orig.read_text();prefix=s[s.index('def H1 : Prop :=\n')+len('def H1 : Prop :=\n'):s.index('else n-193 ∈ d',s.index('def H1 : Prop :=\n'))+len('else n-193 ∈ d')];prefix=prefix.replace(' ∧','∧').replace(' ∨','∨').replace(' ↔ ','↔').replace(' ≤ ','≤')
hs=[prefix+'\n '+member(cs)for cs in lits];assert len(hs)==3 and all(len(h)<=2000 for h in hs)
old_ns=re.search(r'(?m)^namespace (\S+)',s).group(1);assert old_ns.endswith('_R1');ns=old_ns[:-1]+'2';target='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H3';orig_decl=re.search(r'^theorem main : H1 → H2 → H3 → H4 → (\S+) := by',s,re.M).group(1);assert orig_decl.endswith('.H3')
helper_type='∀ (f : Nat → Prop), '+' → '.join('('+member(c)+')'for c in lits)+' → False';lines=['private theorem tail : '+helper_type+' := by','  classical','  intro f hA hB hC']
def assumption(x):return ('¬f 'if x>0 else 'f ')+str(abs(x))
def clause(c):return '('+' → '.join([assumption(x)for x in c]+['False'])+')'
for prov,ids,cs in zip(['hA','hB','hC'],groups,lits):
 for i,c in zip(ids,cs):
  us=['u'+str(j)for j in range(len(c))];lines+=['  have p'+str(i)+' : '+clause(c)+' := by','    intro '+' '.join(us),'    obtain ⟨n,hn,hv⟩ := '+prov+' ('+litlist(c)+' : List Int) (by decide)','    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn']
  if len(c)>1:lines+=['    rcases hn with '+'|'.join('rfl'for _ in c)]
  else:lines+=['    subst n']
  for j,x in enumerate(c):
   typ=('f 'if x>0 else '¬f ')+str(abs(x));indent='      'if len(c)>1 else '    '
   lines+=[('    · 'if len(c)>1 else indent)+'change '+typ+' at hv',indent+'exact '+(us[j]+' hv'if x>0 else 'hv '+us[j])]
seen=set(bank)
for i in sorted(tail):
 a0,b0,k=L[i],R[i],P[i];u,v=mm[a0],mm[b0];x=1<<(2*k);y=x<<1
 if not(u&x and v&y):a0,b0=b0,a0;u,v=v,u
 assert a0 in seen and b0 in seen and mm[i]==(u^x)|(v^y)
 c=ls(mm[i]);ca,cb=ls(u),ls(v);um={x:'u'+str(j)for j,x in enumerate(c)};left=['hn'if x==k else um[x]for x in ca];right=['hn'if x==-k else um[x]for x in cb]
 lines+=['  have p'+str(i)+' : '+clause(c)+' := by'];lines+=['    intro '+' '.join(um.values())]if c else [];lines+=['    by_cases hn : f '+str(k),'    · exact p'+str(b0)+' '+' '.join(right),'    · exact p'+str(a0)+' '+' '.join(left)];seen.add(i)
lines+=['  exact p'+str(goal)]
helper='\n'.join(lines)+'\n'
# Same explicit f as already accepted R7 alternate reduction (semantic expression exact, no new assumption).
r7red=next((prior/'reductions').glob('*R3.lean')).read_text()
fbody=r7red[r7red.index('  let f :=',r7red.index('theorem main')):r7red.index('  exact tail f',r7red.index('theorem main'))]
red=s.splitlines()[0]+'\nimport Mathlib\nnamespace '+ns+'\n'+helper+''.join('def H'+str(i+1)+' : Prop :=\n'+h+'\n'for i,h in enumerate(hs))+'theorem main : H1 → H2 → H3 → '+orig_decl+' := by\n  intro ha hb hr ex\n  obtain ⟨z,w,d,h⟩ := ex\n'+fbody+'  exact tail f (ha z w d h) (hb z w d h) (hr z w d h)\nend '+ns+'\n'
# Use exactly proven typed physical header, generic root parameter substitution only.
he=next((prior/'proofs').glob('*.lean')).read_text().split('theorem OMA.solution : ')[0];assert he.count('[0,12,48,7]')==3
header='import OMAReductions.'+ns.removeprefix('OMA.')+'\n'+'\n'.join(he.splitlines()[1:])+'\n';header=header.replace('[0,12,48,7]','[0,12,48,21]')
desc=json.loads((b/'descriptors/R21-descriptors.json').read_text());a=['theorem OMA.solution : '+ns+'.H3 := by','  classical','  intro z w d h','  obtain ⟨w\',d\',hs,hcross,sub⟩ := C6Projection.sheetZ z w d h','  intro f c hc','  change c ∈ (['+','.join(litlist(c)for c in lits[2])+'] : List (List Int)) at hc','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc','  rcases hc with '+'|'.join('rfl'for _ in roots)]
for i,c in zip(roots,lits[2]):
 desc_i=desc[i-1];vs=[2*abs(x)+(x<0)for x in c];mi=mm[i];assert mi==sum(1<<x for x in vs)
 a+=['  · let r : DonorSeed.Rule := '+desc_i,'    have hr := DonorSeed.Rule.sound hs hcross sub (by decide) (by decide) rfl r (by decide +kernel)','    change Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d\' w\') '+hex(mi)+' at hr','    obtain ⟨k,hk,he⟩ := hr','    rw [show ('+hex(mi)+' : Nat) = '+' ||| '.join('(2^'+str(x)+')'for x in vs)+' by decide +kernel] at hk','    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk','    rcases hk with '+'|'.join('rfl'for _ in c)]
 for x in c:
  n=abs(x);v='Higher.Six.model (C6Projection.ofZ z) d\' w\' '+str(n);a+=['    · refine ⟨('+str(x)+' : Int), by decide, ?_⟩','      change '+v+' = '+('true'if x>0 else 'false')+' at he']
  if n<=128:
   if x>0:a+=['      change C6Projection.seenZ z '+str(n),'      exact (C6Projection.modelSeenZ z d\' w\' '+str(n)+' (by decide)).mp he']
   else:a+=['      change ¬ C6Projection.seenZ z '+str(n),'      intro hv','      have eq := (C6Projection.modelSeenZ z d\' w\' '+str(n)+' (by decide)).mpr hv','      have bad : true = false := eq.symm.trans he','      cases bad']
  else:
   assert 129<=n<=192 and x<0;v0=n-129;a+=['      change ¬ ('+str(v0)+' = (z 0).2.val ∨ '+str(v0)+' = (z 51).2.val)','      intro hv','      have ep : Higher.isSixEnd (C6Projection.ofZ z) '+str(v0)+' := by','        unfold Higher.isSixEnd','        simpa only [C6Projection.colOfZ] using hv','      have eq := (Higher.Six.endE (p:=C6Projection.ofZ z) (d:=d\') (w:=w\') (x:='+str(v0)+') (by decide)).mpr ep','      change '+v+' = true at eq','      have bad : true = false := eq.symm.trans he','      cases bad']
proof=header+'\n'.join(a)+'\n'
for f,text in [(out/'reductions'/(target+'.R2.lean'),red),(out/'proofs'/(target+'.R2.H3.lean'),proof)]:
 f.parent.mkdir(exist_ok=True);f.write_text(text);assert f.stat().st_size<=524288
# Exact pinned ancestry and static merged lint, never start Lean.
mirror=out/'lint-mirror';shutil.copytree(b/'higher-sib23-private/collective-direct-r7-empty/lint-mirror',mirror)
for old in (mirror/'reductions').glob('*H2.R3.lean'):old.unlink()
for typ in ['reductions','proofs']:
 for f in (out/typ).glob('*.lean'):(mirror/typ/f.name).write_bytes(f.read_bytes())
env=dict(os.environ,OMA_LINT_BASE_FILES=str(mirror/'base-paths'),OMA_LINT_MERGED='1');lint={}
for typ in ['reductions','proofs']:
 for f in (out/typ).glob('*.lean'):
  r=subprocess.run(['python','-I',str(p/'tools/lint.py'),typ+'/'+f.name,str(p/'data/catalog.json')],cwd=mirror,env=env,capture_output=True,text=True);j=json.loads(r.stdout);lint[typ+'/'+f.name]=j;print(typ,'lint',r.returncode,j.get('errors'),flush=True);assert r.returncode==0 and j['ok']
(out/'LINT-AUDIT.json').write_text(json.dumps(lint,indent=2)+'\n')
(out/'R21-DIRECT-AUDIT.json').write_text(json.dumps(dict(cut=cut,learned_groups=groups[:2],learned_clauses=lits[:2],physical_ids=roots,physical_clauses=lits[2],root_descriptors={str(i):desc[i-1]for i in roots},suffix_ops=len(tail),suffix_ids=sorted(tail),h_chars=[len(h)for h in hs],source_bytes=[len(red.encode()),len(proof.encode())],target=orig_decl,scope='Dormant exact direct alternate R21 R2. Earlier70 bank unresolved; no kernel check or original credit.'),indent=2)+'\n')
print('Sizes',list(map(len,hs)),len(red.encode()),len(proof.encode()),flush=True)
