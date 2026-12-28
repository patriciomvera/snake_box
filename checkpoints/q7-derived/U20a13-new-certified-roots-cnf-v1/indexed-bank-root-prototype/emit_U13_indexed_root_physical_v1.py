#!/usr/bin/env python3
"""Generate genuine root, first balanced ancestry and one exact bank transition;
source-only; no SAT, no official dispatch."""
import pathlib,math,re,hashlib,heapq
# Import audited parse, ordered replay, packing, and partition without executing plan write.
p=pathlib.Path('plan_U13_indexed_bank_v1.py')
exec(p.read_text().split('# Check ordered LRAT exact hint replay')[0])
plan=json.loads(pathlib.Path('U13-indexed-bank-plan-v1.json').read_text())
out=pathlib.Path('U13-indexed-bank-complete-source-v1')
(out/'reductions').mkdir(exist_ok=True,parents=True);(out/'proofs').mkdir(exist_ok=True)
base='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1'
parent=base.rsplit('.H',1)[0]
g=pathlib.Path('U13-genuine-static-v1/reductions',parent+'.lean').read_text()
physical=g.split('def H1 : Prop :=\n',1)[1].split('\ndef H2 : Prop :=',1)[0].strip()
assert physical.endswith('→ False')
def module(t):return 'OMA.R_'+t.replace('.','_')
def imp(t):return 'import OMAReductions.R_'+t.replace('.','_')
def options():return 'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
def src(t,content,kind):
    path=out/kind/(t+'.lean');path.write_text(content+'\n')
    b=path.read_bytes();print(kind,t[-26:],len(b),hashlib.sha256(b).hexdigest(),flush=True)
    assert len(b)<=524288,(t,len(b))
    return path
def decoder(c):
    ids=bank(c);pages=[pack([data[i] for i in ids[j:j+64]]) for j in range(0,len(ids),64)]
    def branch(a,b):
        if b-a==1:return '(0x%x,%d)'%(int.from_bytes(pages[a],'little'),len(pages[a]))
        m=(a+b)//2
        return f'(if page<{m} then {branch(a,m)} else {branch(m,b)})'
    return '''(fun j : Nat =>
    let page := j/64
    let k := j%%64
    let pair : Nat × Nat := if page<%d then %s else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0)'''%(len(pages),branch(0,len(pages)))
def witness(c):return 'u13Bank'+str(c)
def statement(c,mod):
    return f'∀ i<{len(bank(c))}, ∃ k, ((Classical.choose {mod}.{witness(c)}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'
def theorem_bank(c):
    return options()+f'theorem {witness(c)} : ∃ b : Nat → Nat, b = {decoder(c)} := ⟨_,rfl⟩'
root=base+'.R1';rootmod=module(root)
init=statement(0,rootmod)
h1=physical[:-len('False')]+f'∃ f : Nat → Bool, {init}'
h2=f'∀ f : Nat → Bool, ({init}) → False'
s='\n'.join([imp(parent),'import Mathlib',f'namespace {rootmod}',theorem_bank(0),'def H1 : Prop :=',h1,'def H2 : Prop :=',h2,options()+f'theorem main : H1 → H2 → {module(parent)}.H1 := by','  intro h1 h2 d mem z inj adj ends l holes seen dbl _localSeen _localN orient','  obtain ⟨f,h⟩ := h1 d mem z inj adj ends l holes seen dbl orient','  exact h2 f h',f'end {rootmod}'])
src(root,s,'reductions')

def dispatch(a,b,indent):
    if b-a==1:
        j=a*64;return [' '*indent+f'have h := outPg{j} ⟨i-{j},by omega⟩',' '*indent+f'rw [show {j}+(i-{j})=i by omega] at h',' '*indent+'exact h']
    m=(a+b)//2
    return [' '*indent+f'by_cases hh{m} : i<{m*64}', ' '*indent+'· '+dispatch(a,m,indent+2)[0].lstrip(), *dispatch(a,m,indent+2)[1:], ' '*indent+'· '+dispatch(m,b,indent+2)[0].lstrip(),*dispatch(m,b,indent+2)[1:]]

def emit_leaf(tree,targ,prev,bankmod):
    a,b=tree["input"],tree["output"];inids=bank(a);outids=bank(b)
    # Exact live slot recycling, no altered hints. Preserve output index map.
    slots={i:j for j,i in enumerate(inids)};free=[];nextslot=len(slots);steps=[]
    for step,(i,m,hh) in enumerate(nodes[a:b],a+1):
        hs=[slots[x] for x in hh];code=sum(v<<(15*j) for j,v in enumerate(hs))
        for x in set(hh):
            if last[x]==step:heapq.heappush(free,slots.pop(x))
        slot=heapq.heappop(free) if free else nextslot
        if slot==nextslot:nextslot+=1
        slots[i]=slot
        w=sum(v<<(13*j) for j,v in enumerate(m));assert len(m)<=64 and max(m,default=0)<8192
        steps.append((slot,w,len(hh),code))
    assert set(slots)==set(outids);assert nextslot<=32768
    depth=math.ceil(math.log(max(nextslot,2),4))
    # Exact backend header from pilot, isolate pure replay engine for small transition.
    head=pathlib.Path('U13-direct-rup-projected-pilot-v1/header.leanfrag').read_text()
    engine=pathlib.Path('U13-direct-rup-projected-pilot-v1/engine.leanfrag').read_text()
    header=imp(prev)+'\nimport Mathlib\n'+head[head.index('namespace Replay\ndef Sat'):]
    # header ends clean ReplayFast, validated in original pilot.
    header=header.strip()
    mod=module(prev)
    leaf=[header,engine,'namespace U13CarryPilot','open Replay ReplayFast',f'def bankIn : Nat → Nat := {decoder(a)}',
    f'theorem bankInEq : bankIn = Classical.choose {bankmod[a]}.{witness(a)} := (Classical.choose_spec {bankmod[a]}.{witness(a)}).symm',
    f'def seedValue (i : Nat) : Nat := bankIn (if i<{len(inids)} then i else 0)',
    '''def build4 : Nat → (Nat → Nat) → Store4
      | 0,v => .tip (v 0)
      | n+1,v => .node (build4 n (fun j=>v (4*j))) (build4 n (fun j=>v (4*j+1))) (build4 n (fun j=>v (4*j+2))) (build4 n (fun j=>v (4*j+3)))
    def Claims4 (f : Nat → Bool) : Store4 → Prop
      | .tip m => Replay.Sat f m
      | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d
    theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
      induction s with
      | tip m => exact fun _ => h
      | node a b c d iha ihb ihc ihd =>
        obtain ⟨ha,hb,hc,hd⟩ := h
        intro i
        rw [get4]
        split <;> split
        · exact iha ha _
        · exact ihb hb _
        · exact ihc hc _
        · exact ihd hd _
    theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
      induction n generalizing v with
      | zero => exact h 0
      | succ n ih => exact ⟨ih _ (fun j=>h (4*j)),ih _ (fun j=>h (4*j+1)),ih _ (fun j=>h (4*j+2)),ih _ (fun j=>h (4*j+3))⟩''',
    f'def s0 : Store4 := build4 {depth} seedValue',
    f'''theorem seedInit (f : Nat → Bool) (h : ∀ j<{len(inids)}, Replay.Sat f ((Classical.choose {bankmod[a]}.{witness(a)}) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)''']
    chunks=[];ch=[];cnt=0
    for t in steps:
        if ch and cnt+t[2]>800:chunks.append(ch);ch=[];cnt=0
        ch.append(t);cnt+=t[2]
    if ch:chunks.append(ch)
    for j,ch in enumerate(chunks,1):
        leaf.extend([f'def p{j} : List Q7RupNew.Step := [\n'+',\n'.join(f'⟨{s},{hex(w)},{n},{hex(c)}⟩' for s,w,n,c in ch)+']',options()+f'def s{j} : Store4 := (Q7RupNew.run {depth} s{j-1} p{j}).2',options()+f'theorem ok{j} : (Q7RupNew.run {depth} s{j-1} p{j}).1 = true := by rfl'])
    
    if b==len(nodes):
        assert outids==[308152]
        leaf += [options()+f'theorem exactCore (f : Nat → Bool) (h : ∀ j<{len(inids)}, Replay.Sat f ((Classical.choose {bankmod[a]}.{witness(a)}) j)) : False := by','  have g0 := seedInit f h']
        for j in range(1,len(chunks)+1):leaf.append(f'  have g{j} := Q7RupNew.run_good {depth} s{j-1} g{j-1} p{j} ok{j}')
        leaf+= [options().strip() if False else f'  have fin : get4 s{len(chunks)} {slots[308152]} = 0 := by rfl',f'  have done := g{len(chunks)} {slots[308152]}','  rw [fin] at done','  exact Replay.refute done','end U13CarryPilot',options()+f'theorem OMA.solution : {mod}.{targ.rsplit(".",1)[1]} := by','  exact U13CarryPilot.exactCore']
    else:
        # Packed 15-bit output slot references; page extraction checked by exact finite range.
        oslots=[slots[i] for i in outids]
        def select(xs):
            pages=[xs[j:j+64] for j in range(0,len(xs),64)]
            def rec(a,b):
                if b-a==1:return hex(sum(x<<(15*j) for j,x in enumerate(pages[a])))
                m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
            return f'fun i : Nat => let page:=i/64; let w : Nat := if page<{len(pages)} then {rec(0,len(pages))} else 0; (w >>> (15*(i%64))) &&& 32767'
        leaf+= [f'def outRef : Nat → Nat := {select(oslots)}',
        f'noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {bankmod[b]}.{witness(b)}) i',
        f'def outRhs (i : Nat) : Nat := get4 s{len(chunks)} (outRef i)']
        for j in range(0,len(outids),64):
            n=min(64,len(outids)-j)
            leaf.append(options()+f'theorem outPg{j} : ∀ i : Fin {n}, wantedMask ({j}+i.val)=outRhs ({j}+i.val) := by\n  unfold wantedMask\n  rw [Classical.choose_spec {bankmod[b]}.{witness(b)}]\n  decide +kernel')
        leaf.append(options()+f'theorem outEq (i : Nat) (hi : i<{len(outids)}) : wantedMask i=outRhs i := by')
        leaf+=dispatch(0,math.ceil(len(outids)/64),2)
        leaf += [options()+f'theorem exactCore (f : Nat → Bool) (h : ∀ j<{len(inids)}, Replay.Sat f ((Classical.choose {bankmod[a]}.{witness(a)}) j)) : ∀ i<{len(outids)}, Replay.Sat f (wantedMask i) := by','  have g0 := seedInit f h']
        for j in range(1,len(chunks)+1):leaf.append(f'  have g{j} := Q7RupNew.run_good {depth} s{j-1} g{j-1} p{j} ok{j}')
        leaf+=['  intro i hi','  rw [outEq i hi]',f'  exact g{len(chunks)} (outRef i)','end U13CarryPilot',options()+f'theorem OMA.solution : {mod}.{targ.rsplit(".",1)[1]} := by','  exact U13CarryPilot.exactCore']
    src(targ,'\n'.join(leaf),'proofs')

def visit(tree,targ,prev,bankmod):
    if tree["kind"]=="proof":
        emit_leaf(tree,targ,prev,bankmod);return
    cut=tree['mid'];r=targ+'.R1';mod=module(r);bankmod=dict(bankmod);bankmod[cut]=mod
    lhs=statement(tree['input'],bankmod[tree['input']])
    mid=statement(cut,mod)
    output='False' if tree['output']==len(nodes) else statement(tree['output'],bankmod[tree['output']])
    s='\n'.join([imp(prev),'import Mathlib',f'namespace {mod}',theorem_bank(cut),'def H1 : Prop :=',f'∀ f : Nat → Bool, ({lhs}) → {mid}','def H2 : Prop :=',f'∀ f : Nat → Bool, ({mid}) → {output}',options()+f'theorem main : H1 → H2 → {module(prev)}.{targ.rsplit(".",1)[1]} := by','  intro h1 h2 f h','  exact h2 f (h1 f h)',f'end {mod}'])
    src(r,s,'reductions')
    for num,child in enumerate(tree["children"],1):
        visit(child,r+".H"+str(num),r,bankmod)

# Full exact postorder tree.
# Full tree deferred pending one actual source gate
# Physical model proof, same historical exact root terms, no duplicate RUP clauses.
head=pathlib.Path('U13-direct-rup-projected-pilot-v1/header.leanfrag').read_text()
inids=bank(0)
terms={x['id']:x['term'] for x in map(json.loads,pathlib.Path('U13-all-root-terms-v1.jsonl').read_text().splitlines())}
assert len(terms)==3628
header=re.sub(r'^import OMAReductions\.[^\n]+',imp(root),head.split('namespace Replay.Compact')[0],count=1)
BASE='[0,20,40,48,13]';PAIRS='[(14,25),(14,31),(14,60),(14,61),(19,25),(19,31),(25,26),(25,31),(25,37),(25,47),(25,60),(25,61),(26,31),(26,60),(31,47),(31,61),(31,62)]'
def balanced(a):
    if len(a)==1:return a[0]
    return (balanced(a[::2]),balanced(a[1::2]))
def seed(t):
    if isinstance(t,tuple):return '(f '+seed(t[0])+' '+seed(t[1])+')'
    return '(v '+hex(sum(v<<(13*j) for j,v in enumerate(data[t])))+')'
def proof(t):
    if isinstance(t,tuple):return '⟨'+proof(t[0])+','+proof(t[1])+'⟩'
    return terms[t]
defs=[]
def bind(t,tag,depth):
    if depth==0 or not isinstance(t,tuple):
        name='b'+tag;st='st'+tag
        defs.append(f'private def {st} : Store := {seed(t)}')
        defs.append(options()+f'''private theorem {name} {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p)
    (sub : {BASE} ⊆ d) (fit : Fit {BASE} {PAIRS} d) : Claims (plus t p d) {st} :=
  {proof(t)}''')
        return st,f'({name} h ori sub fit)'
    ls,lp=bind(t[0],tag+'L',depth-1);rs,rp=bind(t[1],tag+'R',depth-1)
    return f'(.fork {ls} {rs})',f'⟨{lp},{rp}⟩'
sd,pc=bind(balanced(inids),'',5)
phys=[header,'namespace U13PhysicalBank','open CertV Q7.Orbit001247 Q7.VReach Replay','def v (x : Nat) : Replay.Store := .tip (Replay.readBits 64 x)\ndef f := Replay.Store.fork',*defs,f'def s0 : Store := {sd}',options()+f'''theorem link {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p)
    (sub : {BASE} ⊆ d) (fit : Fit {BASE} {PAIRS} d) : Claims (plus t p d) s0 :=
  {pc}''']
for j in range(0,len(inids),64):
    n=min(64,len(inids)-j);phys.append(options()+f'theorem rootPg{j} : ∀ i : Fin {n}, ((Classical.choose {rootmod}.{witness(0)}) ({j}+i.val))=Replay.get s0 ({j}+i.val) := by\n  rw [Classical.choose_spec {rootmod}.{witness(0)}]\n  decide +kernel')
phys.append(options()+f'theorem rootEq (i : Nat) (hi : i<{len(inids)}) : ((Classical.choose {rootmod}.{witness(0)}) i)=Replay.get s0 i := by')
phys += [x.replace('outPg','rootPg') for x in dispatch(0,math.ceil(len(inids)/64),2)]
phys += ['end U13PhysicalBank','open CertV Q7.Orbit001247 Q7.VReach',options()+f'theorem OMA.solution : {rootmod}.H1 := by','  intro d mem z inj adj ends l holes seen dbl _localSeen _localN orient',f'''  have incl : {BASE} ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ {BASE} by decide) hx))⟩
  have fit : Fit {BASE} {PAIRS} d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(14,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(14,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(14,60),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(14,61),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(19,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(19,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,26),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,47),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,60),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,61),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(26,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(26,60),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(31,47),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(31,61),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(31,62),by decide,fun _ => Iff.rfl⟩
  refine ⟨plus l z d,?_⟩
  intro i hi
  rw [U13PhysicalBank.rootEq i hi]
  exact Replay.init (U13PhysicalBank.link hp orient incl fit) i''']
src(root+'.H1','\n'.join(phys),'proofs')
