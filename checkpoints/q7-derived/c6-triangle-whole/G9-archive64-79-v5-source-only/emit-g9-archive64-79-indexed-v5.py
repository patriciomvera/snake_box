from pathlib import Path
import json,hashlib,os,zipfile,sys
key=sys.argv[1];assert key in ('g9_v5_p64', 'g9_v5_p65', 'g9_v5_p66', 'g9_v5_p67', 'g9_v5_p68', 'g9_v5_p69', 'g9_v5_p70', 'g9_v5_p71', 'g9_v5_p72', 'g9_v5_p73', 'g9_v5_p74', 'g9_v5_p75', 'g9_v5_p76', 'g9_v5_p77', 'g9_v5_p78', 'g9_v5_p79')
p=Path.cwd();D=json.load(open(key+'-META.json'));C=json.load(open(key+'-exact-packet.json'));S=C['summary'];sha=lambda b:hashlib.sha256(b).hexdigest()
old=Path('G9039-accepted-new.lean').read_text();assert sha(old.encode())=='f592bb567e6edc99f8922c221ab1d44bc37d639189eeb214217f49cf2d3f55cc';engine=old[old.index('namespace Replay\n'):old.index('namespace C6NextNew')]
target=D['target'];hidx=target.rsplit('.H',1)[1];par=target.rsplit('.H',1)[0];split=target+'.R1';R=lambda s:'OMA.R_'+s.replace('.','_');header=lambda s:'import OMAReductions.R_'+s.replace('.','_')+'\nimport Mathlib\n'
ri=R(D['input_ns']);ro=R(D['output_ns']);rs=R(split);rn=R(par);N=C['input_count'];M=C['output_count'];seeds=S['seed_count'];slots=S['max_slot'];steps=S['blocks'];depth=S['depth'];assert depth==6 and S['all_actual_block_masks_exact']
def tree(xs):
 if len(xs)==1:return xs[0]
 def f(a,b):
  if b-a==1:return xs[a]
  m=(a+b)//2;return f'(if page < {m} then {f(a,m)} else {f(m,b)})'
 return f(0,len(xs))
def idx(xs,bits):
 pages=[sum(v<<(bits*j)for j,v in enumerate(xs[i:i+64]))for i in range(0,len(xs),64)];assert max(xs)<1<<bits and all(((pages[i//64]>>(bits*(i%64)))&((1<<bits)-1))==x for i,x in enumerate(xs))
 return f'let page := i/64\n  let v : Nat := {tree(list(map(hex,pages)))}\n  (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def pagecase(a,b,pre,n=2,sub='he'):
 t=' '*n
 if b-a==1:
  k=a*64;return t+f'have h := {pre}{a} ⟨i-{k},by omega⟩\n'+t+f'rw [show {k}+(i-{k})=i by omega] at h\n'+t+'exact h\n'
 m=(a+b)//2;return t+f'by_cases {sub}{a}_{b if sub=="hs" else m} : i<{64*m}\n'+t+'· '+pagecase(a,m,pre,n+2,sub).lstrip()+t+'· '+pagecase(m,b,pre,n+2,sub).lstrip()
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
inp=C['input_expr']
wanted=C['output_expr'];inrw=f'(Classical.choose_spec {ri}.{D["input_bank"]}).1';outrw=f'(Classical.choose_spec {ro}.c6MidBank).1'
hcommon=f'∀ f : Nat → Bool, (∀ j<{N}, ∃ k, ({inp.replace(" i"," j")} : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<{M}, '
end=f' → ∃ k, ({wanted} : Nat).testBit k ∧ f (k/2)=(k%2==0)'
h1=hcommon+'(Classical.choose c6OutRefBank) i%2=0'+end;h2=hcommon+'(Classical.choose c6OutRefBank) i%2≠0'+end
assert max(len(h1),len(h2))<2000
root=header(par)+f'''namespace {rs}
{opt}theorem c6OutRefBank : ∃ b : Nat → Nat, b=(fun i : Nat => {idx(C['outrefs'],15)}) := ⟨_,rfl⟩
def H1 : Prop := {h1}
def H2 : Prop := {h2}
theorem main : H1 → H2 → {rn}.H{hidx} := by
  intro h1 h2 f h i hi
  by_cases e : (Classical.choose c6OutRefBank) i%2=0
  · exact h1 f h i hi e
  · exact h2 f h i hi e
end {rs}
'''
oldred=split+'.H1.R1';ons=R(oldred);pages=(M+63)//64;per=(pages+3)//4;ranges=[(64*i*per,min(M,64*(i+1)*per))for i in range(4)];a,b,c=(ranges[i][1]for i in range(3))
hb=h1.replace('Classical.choose c6OutRefBank','Classical.choose '+rs+'.c6OutRefBank');H=[hb.replace(f'∀ i<{M},',f'∀ i : Nat, {lo} ≤ i → i < {hi} →')for lo,hi in ranges]
rangeRoot=header(split)+f'\nnamespace {ons}\n'+''.join(f'def H{i+1} : Prop := {h}\n'for i,h in enumerate(H))+f'''theorem main : H1 → H2 → H3 → H4 → {rs}.H1 := by
  intro h1 h2 h3 h4 f hf i hi e
  by_cases hlt1 : i < {a}
  · exact h1 f hf i (Nat.zero_le _) hlt1 e
  · by_cases hlt2 : i < {b}
    · exact h2 f hf i (by omega) hlt2 e
    · by_cases hlt3 : i < {c}
      · exact h3 f hf i (by omega) hlt3 e
      · exact h4 f hf i (by omega) hi e
end {ons}
'''
files=[('reductions/'+split+'.lean',root),('reductions/'+oldred+'.lean',rangeRoot)]
for n,(lo,hi) in enumerate(ranges,1):
 s=header(oldred)+f'''\nnamespace C6NextOld
noncomputable def outRef (i : Nat) : Nat := (Classical.choose {rs}.c6OutRefBank) i
noncomputable def rootMask (i : Nat) : Nat := {inp}
noncomputable def wantedMask (i : Nat) : Nat := {wanted}
'''
 for j in range(lo//64,(hi+63)//64):
  ll=j*64;num=min(64,M-ll)
  s+=f'''\n{opt}theorem oldPg{j} : ∀ i : Fin {num}, outRef ({ll}+i.val)%2=0 → outRef ({ll}+i.val)/2<{N} ∧ wantedMask ({ll}+i.val)=rootMask (outRef ({ll}+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec {rs}.c6OutRefBank,{inrw},{outrw}]
  decide +kernel
'''
 s+=f'''\n{opt}theorem oldRoute (i : Nat) (hl : {lo} ≤ i) (hi : i<{hi}) : outRef i%2=0 → outRef i/2<{N} ∧ wantedMask i=rootMask (outRef i/2) := by
'''+pagecase(lo//64,(hi+63)//64,'oldPg',sub='hs')
 s+=f'''\nend C6NextOld
open C6NextOld
{opt}theorem OMA.solution : {ons}.H{n} := by
  intro f h i hl hi e
  have rr := oldRoute i hl hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  rw [rr.2]
  exact h _ rr.1
'''
 files.append(('proofs/'+oldred+f'.H{n}.lean',s))
codes=[]
for v in C['seed_masks']:
 m=int(v,16);bits=[x for x in range(m.bit_length())if m>>x&1];assert len(bits)<=64 and min(bits,default=2)>=2
 w=sum(b<<(13*j)for j,b in enumerate(bits));assert sum(1<<((w>>(13*j))&8191)for j in range(len(bits)))==m;codes.append(w)
pairs=[]
for z in range(0,len(codes),64):
 b=o=k=0;cs=codes[z:z+64]
 for j,w in enumerate(cs):
  o|=k<<(16*j);b|=w<<k;k+=max(1,w.bit_length());assert k<65536
 o|=k<<(16*len(cs));pairs.append((b,o))
 for j,w in enumerate(cs):
  a=(o>>(16*j))&65535;e=(o>>(16*(j+1)))&65535;assert (b>>a)&((1<<(e-a))-1)==w
seedExpr=tree([f'({hex(b)},{hex(o)})'for b,o in pairs])
newAt=[M]*slots
for i,r in enumerate(C['outrefs']):
 if r%2:
  j=r//2;assert newAt[j]==M;newAt[j]=i
assert sum(x<M for x in newAt)==S['new_outputs']
s=header(split)+engine+f'''\nnamespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  {idx(C['seed_ids'],14)}
noncomputable def outRef (i : Nat) : Nat := (Classical.choose {rs}.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  {idx(newAt,14)}
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := {seedExpr}
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<{seeds} then i else 0)
'''+old[old.index('def build4 :'):old.index('noncomputable def rootMask')]+f'''noncomputable def rootMask (i : Nat) : Nat := {inp}
noncomputable def wantedMask (i : Nat) : Nat := {wanted}
'''
def pages(cnt,prefix,fbody):
 return ''.join(f'\n{opt}theorem {prefix}{j} : ∀ i : Fin {min(64,cnt-j*64)}, '+fbody(j*64) for j in []) # reserved
for j in range((seeds+63)//64):
 lo=j*64;num=min(64,seeds-lo)
 s+=f'''\n{opt}theorem seedPg{j} : ∀ i : Fin {num}, refAt ({lo}+i.val)<{N} ∧ rawSeed ({lo}+i.val)=rootMask (refAt ({lo}+i.val)) := by
  unfold rootMask
  rw [{inrw}]
  decide +kernel
'''
s+=f'''\n{opt}theorem seedEq (i : Nat) (hi : i<{seeds}) : refAt i<{N} ∧ rawSeed i=rootMask (refAt i) := by
'''+pagecase(0,(seeds+63)//64,'seedPg')
s+=old[old.index('theorem seedOk'):old.index('set_option maxRecDepth',old.index('theorem seedInit'))].replace('3648',str(N)).replace('857',str(seeds))
def rawcode(x):
 m=int(x,16);v=[]
 while m:
  x=m&8191;assert 3<=x<=8191;v.append(x-1);m>>=13
 return hex(sum(x<<(13*j)for j,x in enumerate(v)))
for j,row in enumerate(C['blocks']):
 carry='['+', '.join(f'({k},{rawcode(m)})'for k,m in row['carry'])+']'
 s+=f'''\n{opt}def p{j} : Prog := {row['program']}
def a{j} : List (Nat × Nat) := {carry}
def s{j+1} := carry4 {depth} s{j} a{j}
{opt}theorem ok{j} : fits4 (runProg {depth} (evenMask 34) (s{j},get4 s{j} 0) p{j}).1 a{j} = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step{j} {{f : Nat → Bool}} (h : Good4 f s{j}) : Good4 f s{j+1} := splice4 h ok{j}
'''
s+=f'\ntheorem allReplay {{f : Nat → Bool}} (h : Good4 f s0) : Good4 f s{steps} := by\n';prev='h'
for j in range(steps):s+=f'  have h{j+1} := step{j} {prev}\n';prev=f'h{j+1}'
s+=f'  exact {prev}\n'
for j in range((M+63)//64):
 lo=j*64;num=min(64,M-lo)
 s+=f'''\n{opt}theorem routePg{j} : ∀ i : Fin {num}, outRef ({lo}+i.val)%2≠0 → outRef ({lo}+i.val)/2<{slots} ∧ newAt (outRef ({lo}+i.val)/2)=({lo}+i.val) := by
  unfold outRef
  rw [Classical.choose_spec {rs}.c6OutRefBank]
  decide +kernel
'''
s+=f'''\n{opt}theorem routeNew (i : Nat) (hi : i<{M}) : outRef i%2≠0 → outRef i/2<{slots} ∧ newAt (outRef i/2)=i := by
'''+pagecase(0,(M+63)//64,'routePg')
for j in range((slots+63)//64):
 lo=j*64;num=min(64,slots-lo)
 s+=f'''\n{opt}theorem newPg{j} : ∀ i : Fin {num}, newAt ({lo}+i.val)<{M} → wantedMask (newAt ({lo}+i.val))=get4 s{steps} ({lo}+i.val) := by
  unfold wantedMask
  rw [{outrw}]
  decide +kernel
'''
s+=f'''\n{opt}theorem newEq (i : Nat) (hi : i<{slots}) : newAt i<{M} → wantedMask (newAt i)=get4 s{steps} i := by
'''+pagecase(0,(slots+63)//64,'newPg')
s+=f'''\nend C6NextNew
open Replay ReplayFast C6NextNew
{opt}theorem OMA.solution : {rs}.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
'''
files.append(('proofs/'+split+'.H2.lean',s));out=p/(key.upper()+'-indexed-v5-source-only');out.mkdir(exist_ok=True)
records=[]
for f,s in files:
 b=s.encode();assert len(b)<=524288;z=out/f;z.parent.mkdir(exist_ok=True,parents=True);z.write_bytes(b);records.append(dict(path=f,bytes=len(b),sha256=sha(b)))
(out/'SOURCE-AUDIT.json').write_text(json.dumps({'status':'new explicit v5 exact archive-based emitter; static lint pending; not historical byte identity','target':target,'exact_archive_packet':S,'ranges':ranges,'H_chars':[len(h1),len(h2)]+list(map(len,H)),'records':records},indent=2)+'\n')
print([(r['bytes'],r['sha256'])for r in records])
