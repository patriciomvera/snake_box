import pathlib,re,json,hashlib,math
from collections import defaultdict
D=pathlib.Path('/tmp/q7-u9-readback.Z02MIETK/u19-first-path-source-v1')
O=D.parent/'u19-complementary-carry-v2'
s=max((D/'proofs').glob('*.lean'),key=lambda x:len(x.name)).read_text();T=max((D/'proofs').glob('*.lean'),key=lambda x:len(x.name)).stem
P=T.removesuffix('.H1');R=T+'.R1'; ns=lambda t:'OMA.R_'+t.replace('.','_'); N=ns(R); PN=ns(P)
assert hashlib.sha256(s.encode()).hexdigest().startswith('769b864f')
par=(D/'reductions'/(P+'.lean')).read_text()
base,tail=re.search(r'def H1 : Prop :=\n(.*?)\ndef H2',par,re.S)[1].rsplit(' → ∀ i<3372, ',1)
def unpack_decoder(txt):
    pages=re.findall(r'\((0x[0-9a-f]+),(\d+)\)',txt)
    rows=[]
    for h,n in pages:
        raw=int(h,16).to_bytes(int(n),'little');v=sh=0;ws=[]
        for b in raw:
            v+=(b&127)<<sh;sh+=7
            if b<128:ws.append(v);v=sh=0
        assert sh==0
        it=iter(ws);prev=[]
        for prefix in it:
            count=next(it);cur=prev[:prefix];k=cur[-1] if cur else 0
            for _ in range(count):k+=next(it);cur.append(k)
            rows.append(sum(1<<j for j in cur));prev=cur
    return rows
bankdef=re.search(r'def bankIn : Nat → Nat := .*?(?=\ndef seedValue)',s,re.S)[0]
seed=unpack_decoder(bankdef);assert len(seed)==3320
wanted=re.search(r'^noncomputable def wantedMask .*$',s,re.M)[0]
targetBank=re.search(r'Classical.choose ([^)]*u19Bank2176)',wanted)[1]
targetmod=targetBank.rsplit('.',1)[0]
targetfile=next(f for f in (D/'reductions').glob('*.lean') if ns(f.stem)==targetmod)
goal=unpack_decoder(targetfile.read_text());assert len(goal)==3372
programs=re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)
chunks=[]
def val(w):
    m=0
    while w:
        k=w&8191;assert k>0;m|=1<<k;w>>=13
    return m
for prog in programs:
    ch=[]
    for a,b,c,d in re.findall(r'⟨(\d+),(0x[0-9a-f]+),(\d+),(0x[0-9a-f]+)⟩',prog):
        ix,w,n,code=int(a),int(b,16),int(c),int(d,16)
        hints=[]
        for _ in range(n):hints.append(code%32768);code//=32768
        assert code==0;ch.append((ix,w,hints))
    chunks.append(ch)
assert sum(map(len,chunks))==2176 and sum(len(h) for ch in chunks for _,_,h in ch)==15999
oldref=re.search(r'^def outRef : Nat → Nat := (.*)$',s,re.M)[1]
pp=[int(h,16) for h in re.findall(r'0x[0-9a-f]+',oldref)]
oslots=[(pp[i//64]>>(15*(i%64)))&32767 for i in range(3372)]
assert len(set(oslots))==3372
writes={i for ch in chunks for i,_,_ in ch};slots=max(max(writes),max(oslots),3319)+1
isnew=[i in writes for i in oslots]
assert all(i<3320 for i,new in zip(oslots,isnew)if not new)
def replay(init,ks=None):
    state=dict(init);last=[]
    for j,ch in enumerate(chunks):
        for ix,w,hints in ch:
            a=val(w);conflict=False
            for num,h in enumerate(hints):
                assert h in state,(j,ix,h)
                d=state[h]&~a
                if d==0:assert num==len(hints)-1;conflict=True;break
                assert d&(d-1)==0,(j,ix,h)
                a|=1<<((d.bit_length()-1)^1)
            assert conflict
            state[ix]=val(w)
        if ks is not None:
            before=last[-1] if last else init
            state={**before,**{i:state[i] for i in ks[j]}}
        last.append(state.copy())
    return last
full=replay(dict(enumerate(seed)))
assert [full[-1][i] for i in oslots]==goal
assert all(seed[ix]==goal[i] for i,ix in enumerate(oslots) if not isnew[i])
need={ix for ix,new in zip(oslots,isnew) if new};carry=[]
for ch in reversed(chunks):
    keep=need&{ix for ix,_,_ in ch};carry.append(keep)
    for ix,w,hints in reversed(ch):
        need.discard(ix);need.update(hints)
carry.reverse()
assert need<=set(range(3320))
sparse=replay({i:seed[i] for i in need},carry)
assert all(sparse[-1][ix]==goal[i] for i,ix in enumerate(oslots) if isnew[i])
def selector(values,bits):
    pp=[sum(x<<(bits*i) for i,x in enumerate(values[j:j+64])) for j in range(0,len(values),64)]
    def rec(a,b):
        if b-a==1:return hex(pp[a])
        m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
    assert [(pp[i//64]>>(bits*(i%64)))&((1<<bits)-1) for i in range(len(values))]==values
    return f'fun i : Nat => let page:=i/64; let w : Nat := if page<{len(pp)} then {rec(0,len(pp))} else 0; (w >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
outref=selector([2*i+int(n) for i,n in zip(oslots,isnew)],16)
ref='(Classical.choose u19TaggedBank) i % 2'
opts='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
head=f'import OMAReductions.R_{R.replace(".","_")}\nimport Mathlib\n'
red=f'import OMAReductions.R_{P.replace(".","_")}\nimport Mathlib\nnamespace {N}\n{opts}theorem u19TaggedBank : ∃ v : Nat → Nat, v = ({outref}) := ⟨_,rfl⟩\ndef H1 : Prop := {base} → ∀ i<3372, {ref} = 0 → {tail}\ndef H2 : Prop := {base} → ∀ i<3372, {ref} ≠ 0 → {tail}\ntheorem main : H1 → H2 → {PN}.H1 := by\n  intro h1 h2 f hf i hi\n  by_cases e : {ref} = 0\n  · exact h1 f hf i hi e\n  · exact h2 f hf i hi e\nend {N}\n'
outdefs=f'def outRef : Nat → Nat := {outref}\ntheorem outRefEq : outRef = Classical.choose {N}.u19TaggedBank := (Classical.choose_spec {N}.u19TaggedBank).symm\n{wanted}\n'
def page_dispatch(prefix,count,condition,proof):
    pages=[]
    for j in range(0,count,64):pages.append(opts+f'theorem {prefix}Pg{j} : ∀ k : Fin {min(64,count-j)}, {condition(str(j)+"+k.val")} := by\n'+proof)
    def go(a,b,indent):
        if b-a==1:
            j=a*64;return [' '*indent+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*indent+f'rw [show {j}+(i-{j})=i by omega] at h',' '*indent+'exact h']
        m=(a+b)//2;l=go(a,m,indent+2);r=go(m,b,indent+2)
        return [' '*indent+f'by_cases hh{m} : i<{m*64}',' '*indent+'· '+l[0].lstrip(),*l[1:],' '*indent+'· '+r[0].lstrip(),*r[1:]]
    return '\n'.join(pages)+'\n'+opts+f'theorem {prefix}Eq (i : Nat) (hi : i<{count}) : {condition("i")} := by\n'+'\n'.join(go(0,math.ceil(count/64),2))+'\n'
cond=lambda x:f'outRef ({x})%2=0 → outRef ({x})/2<3320 ∧ wantedMask ({x})=bankIn (outRef ({x})/2)'
proof=f'  unfold wantedMask\n  rw [Classical.choose_spec {targetBank}]\n  decide +kernel'
inherit=head+'namespace U19Inherited\n'+bankdef+'\n'+outdefs+page_dispatch('inh',3372,cond,proof)+'end U19Inherited\n'+opts+f'theorem OMA.solution : {N}.H1 := by\n  intro f h i hi e\n  have ee : U19Inherited.outRef i%2=0 := by rwa [U19Inherited.outRefEq]\n  obtain ⟨b,q⟩ := U19Inherited.inhEq i hi ee\n  change ∃ k, (U19Inherited.wantedMask i).testBit k = true ∧ f (k/2) = (k%2 == 0)\n  rw [q,U19Inherited.bankInEq]\n  exact h _ b\n'
new=s[:s.index('def outRef : Nat → Nat :=')]
new=re.sub(r'^import OMAReductions\.R_.*$',head.splitlines()[0],new,count=1,flags=re.M)
helper=pathlib.Path('/workspace/scratch/756ef7190fc4/u60retry-evidence/U25-first-transition-complementary-carry-v5/carry-helper.leanfrag').read_text()
new=new.replace('end Q7RupNew',helper+'\nend Q7RupNew',1)
bitmap=sum(1<<i for i in need); assert bitmap.bit_count()==len(need)
needle='def seedValue (i : Nat) : Nat := bankIn (if i<3320 then i else 0)'
assert needle in new;new=new.replace(needle,f'def seedNeed : Nat := {hex(bitmap)}\ndef seedValue (i : Nat) : Nat := bankIn (if i<3320 then if seedNeed.testBit i then i else 0 else 0)')
old='      split\n      · exact h _ (by assumption)\n      · exact h 0 (by decide)';assert new.count(old)==1
new=new.replace(old,'      split\n      · split\n        · exact h _ (by assumption)\n        · exact h 0 (by decide)\n      · exact h 0 (by decide)',1)
for j,(ch,keep) in enumerate(zip(chunks,carry),1):
    words={ix:w for ix,w,h in ch}
    a='['+','.join(f'({i},{hex(words[i])})' for i in sorted(keep))+']'
    old=f'def s{j} : Store4 := Q7RupNew.writes 6 s{j-1} p{j}';assert new.count(old)==1
    new=new.replace(old,f'def a{j} : List (Nat × Nat) := {a}\n{opts}def s{j} : Store4 := Q7RupNew.carry 6 s{j-1} a{j}')
    old=f'theorem ok{j} : (Q7RupNew.run 6 s{j-1} p{j}).1 = true := by rfl';assert new.count(old)==1
    new=new.replace(old,f'theorem ok{j} : Q7RupNew.checkCarry 6 s{j-1} p{j} a{j} = true := by decide +kernel')
assert re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',new,re.S)==programs
reverse=[3372]*slots
for i,(ix,k) in enumerate(zip(oslots,isnew)):
    if k:assert reverse[ix]==3372;reverse[ix]=i
new+=outdefs+f'def newAt : Nat → Nat := {selector(reverse,12)}\n'
route=lambda x:f'outRef ({x})%2≠0 → outRef ({x})/2<{slots} ∧ newAt (outRef ({x})/2)=({x})'
new+=page_dispatch('route',3372,route,'  decide +kernel')
eq=lambda x:f'newAt ({x})<3372 → wantedMask (newAt ({x}))=get4 s21 ({x})'
new+=page_dispatch('new',slots,eq,proof)
new+='end U19CarryPilot\nopen U19CarryPilot\n'+opts+f'theorem OMA.solution : {N}.H2 := by\n  intro f h i hi e\n  have g0 := seedInit f h\n'+''.join(f'  have g{j} := Q7RupNew.checkedCarry 6 s{j-1} g{j-1} p{j} a{j} ok{j}\n'for j in range(1,22))+'''  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := routeEq i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
'''
O.mkdir(exist_ok=True);(O/'reductions').mkdir(exist_ok=True);(O/'proofs').mkdir(exist_ok=True)
files={f'reductions/{R}.lean':red,f'proofs/{R}.H1.lean':inherit,f'proofs/{R}.H2.lean':new}
for f,t in files.items():(O/f).write_text(t)
m=dict(status='SOURCE_ONLY_UNTESTED_FULL_KERNEL',old_sha=hashlib.sha256(s.encode()).hexdigest(),target=T,originalAdds=2176,orderedHints=15999,exact21PackedProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(programs).encode()).hexdigest(),seedRows=len(need),carryRows=sum(map(len,carry)),inherited=3372-sum(isnew),new=sum(isnew),slots=slots,independentForwardReplayExact=True,files={f:dict(bytes=len(t.encode()),sha=hashlib.sha256(t.encode()).hexdigest())for f,t in files.items()})
(O/'SOURCE-AUDIT.json').write_text(json.dumps(m,indent=2)+'\n');print(json.dumps(m,indent=2))
assert all(len(t.encode())<=524288 for t in files.values())
