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

# Recover exact immutable row IDs from the prior verified source slot history; all old packed words and ordered antecedents unchanged.
def lits(m):return tuple(i for i in range(m.bit_length()) if (m>>i)&1)
data={i:lits(x) for i,x in enumerate(seed)}
state={i:i for i in range(3320)};nodes=[]
for ch in chunks:
 for slot,w,hints in ch:
  nid=3320+len(nodes);rr=tuple(state[i] for i in hints);m=lits(val(w));data[nid]=m;nodes.append((nid,m,rr));state[slot]=nid
assert len(nodes)==2176
outids=[state[i] for i in oslots];newids=[i for i,k in zip(outids,isnew) if k];assert len(newids)==1388
rootids=sorted(need);idx={i:i for i in rootids}
assert len(rootids)==1985
a=0;b=len(nodes)
assert [sum(1<<k for k in data[i])for i in outids]==goal
def word(ids):return sum(k<<(13*j)for j,k in enumerate(data[ids]))
def val(w):
 m=0
 while w:m|=1<<(w%8192);w//=8192
 return m
def exactmask(i):return sum(1<<k for k in data[i])
assert all(val(word(i))==exactmask(i) for i in rootids+newids)
# C5 formatter requires conflict at last exact hint, local fresh bank preserves ordered proof rows.
blocks=[];lo=hs=0;localnodes=nodes[a:b]
for i,(nid,m,rr) in enumerate(localnodes):
 if (hs+len(rr)>1200 or i-lo>=200) and i>lo:blocks.append((lo,i));lo=i;hs=0
 hs+=len(rr)
blocks.append((lo,len(localnodes)))
provider={i:(0,j)for j,i in enumerate(rootids)};banks=[[word(i)for i in rootids]];final=set(newids);stats=[];progs=[];outsRows=[];src=[]
def fmt(xs,f):return '['+','.join(f(x)for x in xs)+']'
def pairs(x):return f'({x[0]},{x[1]})'
def wpairs(x):return f'({x[0]},{hex(x[1])})'
def allgood(name,b):
 names=['ws']+[f'outWords{i}'for i in range(b)]
 return f'  have ag : ∀ b ∈ {name}, ∀ w ∈ b, Sat f (val w) := by\n    intro b hb\n    simp only [{name}, List.mem_cons, List.not_mem_nil, or_false] at hb\n'+('    subst b\n    exact rg\n'if b==0 else '    rcases hb with '+'|'.join('rfl'for _ in names)+'\n    · exact rg\n'+''.join(f'    · exact good{i} f rg\n'for i in range(b)))
options='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
for z,(lo,hi) in enumerate(blocks):
 rows=localnodes[lo:hi];blockids={n for n,m,hints in rows}
 external=sorted({j for n,m,hints in rows for j in hints if j not in blockids})
 assert all(j in provider for j in external)
 carry=sorted(({j for n,m,hints in localnodes[hi:]for j in hints if j in blockids}) | (final&blockids))
 refs=[provider[j]for j in external];local={j:i for i,j in enumerate(external)};local.update({n:len(external)+i for i,(n,m,hints)in enumerate(rows)})
 seed=[word(j)for j in external];assert seed and [banks[x][y]for x,y in refs]==seed
 prog=[(word(n),len(hints),sum(local[j]<<(15*i)for i,j in enumerate(hints)))for n,m,hints in rows];ms=list(map(val,seed))
 for (nid,m,hints),(w,n,c) in zip(rows,prog):
  assert val(w)==exactmask(nid);aMask=val(w);r=[]
  for pos in range(n):
   ref=c%32768;c//=32768;assert ref<len(ms);assert ms[ref]==exactmask(hints[pos]);r.append(ref);d=ms[ref]&~aMask
   if d==0:assert pos==n-1;break
   assert d&(d-1)==0;aMask|=1<<(d.bit_length()-1^1)
  else:raise RuntimeError('no conflict')
  assert c==0;ms.append(val(w))
 out=[(local[j],word(j))for j in carry];assert all(ms[i]==val(w)for i,w in out)
 for i,j in enumerate(carry):provider[j]=(z+1,i)
 banks.append([w for _,w in out]);stats.append(dict(chunk=z,rows=hi-lo,hints=sum(len(h)for _,_,h in rows),seeds=len(seed),outputs=len(out)))
 names=['ws']+[f'outWords{i}'for i in range(z)]
 src.append(f"\ndef prior{z} : List (List Nat) := [{', '.join(names)}]\ndef refs{z} : List (Nat × Nat) := {fmt(refs,pairs)}\ndef seed{z} : List Nat := {fmt(seed,hex)}\ndef prog{z} : List Step := {fmt(prog,lambda t:f'⟨{hex(t[0])},{t[1]},{hex(t[2])}⟩')}\ndef out{z} : List (Nat × Nat) := {fmt(out,wpairs)}\ndef outWords{z} : List Nat := (out{z}).map Prod.snd\n{options}theorem seedMatch{z} : seed{z} = gather prior{z} refs{z} := by decide +kernel\n{options}theorem refsOK{z} : indexOK prior{z} refs{z} = true := by decide +kernel\n{options}theorem checked{z} : check seed{z} prog{z} out{z} = true := by decide +kernel\ntheorem good{z} (f : Nat → Bool) (rg : ∀ w ∈ ws, Sat f (val w)) : ∀ w ∈ outWords{z}, Sat f (val w) := by\n"+allgood(f'prior{z}',z)+f"  have sg : ∀ w ∈ seed{z}, Sat f (val w) := by\n    rw [seedMatch{z}]\n    exact gather_sound prior{z} refs{z} ag refsOK{z}\n  have og := check_sound seed{z} prog{z} out{z} sg checked{z}\n  intro w hw\n  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hw\n  exact og o ho\n")
# New outputs in exact increasing original output ordinal. Use list index rather than mutable slot.
words=[word(i)for i in newids];frefs=[provider[i]for i in newids];assert [banks[x][y]for x,y in frefs]==words
names=['ws']+[f'outWords{i}'for i in range(len(blocks))]
src.append(f"\ndef finalBanks : List (List Nat) := [{', '.join(names)}]\ndef finalRefs : List (Nat × Nat) := {fmt(frefs,pairs)}\ndef finalWords : List Nat := {fmt(words,hex)}\n{options}theorem finalMatch : finalWords = gather finalBanks finalRefs := by decide +kernel\n{options}theorem finalOK : indexOK finalBanks finalRefs = true := by decide +kernel\ntheorem allOutputsGood (f : Nat → Bool) (rg : ∀ w ∈ ws, Sat f (val w)) : ∀ w ∈ finalWords, Sat f (val w) := by\n"+allgood('finalBanks',len(blocks))+"  rw [finalMatch]\n  exact gather_sound finalBanks finalRefs ag finalOK\n")

v3=s;bankInName=re.search(r'Classical.choose ([^ )]*u19Bank0)',bankdef)[1]
outBankName=targetBank
v5=next((O/'proofs').glob('*.H2.lean')).read_text();outref=re.search(r'^def outRef : Nat → Nat := (.*)$',v5,re.M)[1]
def packed_ref(name,refs,bits):
 mask=(1<<bits)-1;assert all(0<=r<=mask for r in refs)
 ps=[refs[j:j+64]for j in range(0,len(refs),64)];ints=[sum(r<<(bits*k)for k,r in enumerate(p))for p in ps]
 assert [((ints[j//64]>>(bits*(j%64)))&mask)for j in range(len(refs))]==refs
 def go(a,b):
  if b-a==1:return hex(ints[a])
  m=(a+b)//2;return f'(if page<{m} then {go(a,m)} else {go(m,b)})'
 return f'def {name} (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(ps)} then {go(0,len(ps))} else 0; (w >>> ({bits}*(i%64))) &&& {mask}\n'
def paged(prefix,count,decl):
 ps=[options+decl(j,min(64,count-j))for j in range(0,count,64)]
 def go(a,b,t):
  if b-a==1:
   j=a*64;return [' '*t+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*t+f'rw [show {j}+(i-{j})=i by omega] at h',' '*t+'exact h']
  m=(a+b)//2;l=go(a,m,t+2);r=go(m,b,t+2)
  return [' '*t+f'by_cases hh{m} : i<{64*m}',' '*t+'· '+l[0].lstrip(),*l[1:],' '*t+'· '+r[0].lstrip(),*r[1:]]
 return '\n'.join(ps),'\n'.join(go(0,math.ceil(count/64),2))
s=f'import OMAReductions.R_{R.replace(".","_")}\nimport Mathlib\n'+pathlib.Path('/workspace/scratch/756ef7190fc4/u60retry-evidence/U25-C5-actual-Q7Rup-engine.leanfrag').read_text()+'\nnamespace U19AppendBounded\nopen Q7Rup\n'+bankdef+'\n'
s+=f'def ws : List Nat := {fmt([word(i)for i in rootids],hex)}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(rootids)} := by decide +kernel\n'+packed_ref('rootRef',[idx[i]for i in rootids],12)
cond=lambda i:f'rootRef ({i})<3320 ∧ seedMask ({i})=bankIn (rootRef ({i}))'
ps,go=paged('seed',len(rootids),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel')
s+=ps+'\n'+options+f'theorem seedEq (i : Nat) (hi : i<{len(rootids)}) : {cond("i")} := by\n'+go+'\n'
s+=f'''{options}theorem seedGood (f : Nat → Bool) (h : ∀ j<3320, Sat f ((Classical.choose {bankInName}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨b,q⟩ := seedEq i hn
  have v := h (rootRef i) b
  rw [← bankInEq, ← q] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
'''
s+=''.join(src)
newOrd={i:j for j,i in enumerate(newids)}
s+=f'def outRef : Nat → Nat := {outref}\ntheorem outRefEq : outRef = Classical.choose {N}.u19TaggedBank := (Classical.choose_spec {N}.u19TaggedBank).symm\n'+wanted+'\n'+packed_ref('newIndex',[newOrd.get(i,len(newids))for i in outids],12)
s+=f'def newMask (i : Nat) : Nat := val (finalWords[i]?.getD 0)\ntheorem finalLen : finalWords.length = {len(newids)} := by decide +kernel\n'
cond=lambda i:f'outRef ({i})%2≠0 → newIndex ({i})<{len(newids)} ∧ wantedMask ({i})=newMask (newIndex ({i}))'
ps,go=paged('out',3372,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {outBankName}]\n  decide +kernel')
s+=ps+'\n'+options+f'theorem outEq (i : Nat) (hi : i<3372) : {cond("i")} := by\n'+go+'\n'
s+=f'''{options}theorem newValid (f : Nat → Bool) (hs : ∀ w ∈ finalWords, Sat f (val w)) (i : Nat) (hi : i<{len(newids)}) : Sat f (newMask i) := by
  have hb : i<finalWords.length := by rw [finalLen]; exact hi
  unfold newMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact hs _ (List.getElem_mem hb)
end U19AppendBounded
open U19AppendBounded Q7Rup
{options}theorem OMA.solution : {N}.H2 := by
  intro f h i hi e
  have ee : outRef i%2≠0 := by rwa [outRefEq]
  have hs := allOutputsGood f (seedGood f h)
  obtain ⟨b,q⟩ := outEq i hi ee
  change Sat f (wantedMask i)
  rw [q]
  exact newValid f hs _ b
'''
out=D.parent/'u19-appendonly-bounded-v6-source-only';(out/'proofs').mkdir(parents=True,exist_ok=True);f=out/'proofs'/(R+'.H2.lean');f.write_text(s)
meta=dict(status='SOURCE_ONLY_UNTESTED_FULL_KERNEL',sameV5NewOnlyTarget=R+'.H2',sourceSHA=hashlib.sha256(f.read_bytes()).hexdigest(),sourceBytes=f.stat().st_size,within512KiB=f.stat().st_size<=524288,C5ActualEngineRef='b83b11a5cd7a4e702e6cde5e1cbdeea2322f9339',C5ActualEngineSHA=hashlib.sha256(pathlib.Path('/workspace/scratch/756ef7190fc4/u60retry-evidence/U25-C5-actual-Q7Rup-engine.leanfrag').read_bytes()).hexdigest(),blocks=stats,rows=len(localnodes),hints=sum(len(hh)for _,_,hh in localnodes),rootSeeds=len(rootids),finalOutputs=len(newids),allExactGlobalHintMasksAndOrder=True,allRemappedLocalChecksIndependent=True,allFinalProviderMasksExact=True,abi='C5 actual append-only triples, not V5 mutable slot; same new-only target and inherited V5 reduction')
(out/'SOURCE-AUDIT.json').write_text(json.dumps(meta,indent=2)+'\n');print({k:v for k,v in meta.items()if k!='blocks'})
