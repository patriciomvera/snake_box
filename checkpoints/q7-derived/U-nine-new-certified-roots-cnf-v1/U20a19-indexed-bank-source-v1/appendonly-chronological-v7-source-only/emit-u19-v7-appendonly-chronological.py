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

def varint(n):
    b=bytearray()
    while n>=128:b.append(n%128+128);n//=128
    b.append(n);return b
def pack(rows):
    buf=bytearray();prev=()
    for cur in rows:
        j=0
        while j<min(len(prev),len(cur)) and prev[j]==cur[j]:j+=1
        buf.extend(varint(j));buf.extend(varint(len(cur)-j));last=cur[j-1] if j else 0
        for k in cur[j:]:buf.extend(varint(k-last));last=k
        prev=cur
    return bytes(buf)
def unpack(buf):
    v=sh=0;words=[]
    for b in buf:
        v+=(b&127)<<sh;sh+=7
        if b<128:words.append(v);v=sh=0
    assert sh==0
    it=iter(words);out=[];prev=[]
    for j in it:
        n=next(it);cur=prev[:j];k=cur[-1] if cur else 0
        for _ in range(n):k+=next(it);cur.append(k)
        out.append(tuple(cur));prev=cur
    return out
H=lambda x:hashlib.sha256(x).hexdigest()
rootids=list(range(3320));old=len(rootids);local=nodes;assert old==3320 and len(outids)==3372
ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
# Deterministic packet cap respects measured C5 direct RUP positive-only ABI. No proof changes.
packets=[];a=0;hints=0
for i,(nid,m,hh) in enumerate(local):
 if i>a and (i-a>=400 or hints+len(hh)>1800):packets.append((a,i));a=i;hints=0
 hints+=len(hh)
packets.append((a,len(local)))
assert len(packets)<=20
source=O;meta=json.loads((source/'SOURCE-AUDIT.json').read_text());base=meta['target']+'.R1';target=base+'.H2';v5=(source/'reductions'/(base+'.lean')).read_text();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_')
rootNs=re.search(r'Classical.choose ([^ )]*u19Bank0)',v5)[1]
statement=re.search(r'^def H2 : Prop := (.*)$',v5,re.M)[1].replace('Classical.choose u19TaggedBank','Classical.choose '+ns(base)+'.u19TaggedBank');tail=statement.split(' → ∀ i<3372,',1)[1];tail='∀ i<3372,'+tail
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
engine=pathlib.Path('/workspace/scratch/756ef7190fc4/u60retry-evidence/U25-C5-actual-Q7Rup-engine.leanfrag').read_text();assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
output=D.parent/'u19-v7-appendonly-chronological-source-only';(output/'reductions').mkdir(parents=True,exist_ok=True);(output/'proofs').mkdir(exist_ok=True);files={};records=[]
def emit(kind,t,s):
 f=output/kind/(t+'.lean');f.write_text(s);b=f.read_bytes();assert len(b)<=524288,(t,len(b));files[str(f.relative_to(output))]=dict(sha256=H(b),bytes=len(b));return f
def decode(rows):
 pages=[pack([data[i]for i in rows[j:j+64]])for j in range(0,len(rows),64)];assert [r for b in pages for r in unpack(b)]==[data[i]for i in rows]
 def branch(a,b):
  if b-a==1:return '(0x%x,%d)'%(int.from_bytes(pages[a],'little'),len(pages[a]))
  m=(a+b)//2;return f'(if page<{m} then {branch(a,m)} else {branch(m,b)})'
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
def valid(b,n):return f'∀ i<{n}, ∃ k, ((Classical.choose {b}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'
def word(i):return sum(k<<(13*j)for j,k in enumerate(data[i]))
def val(w):
 m=0
 while w:m|=1<<(w%8192);w//=8192
 return m
def mask(i):return sum(1<<k for k in data[i])
def fmt(xs,f):return '['+','.join(f(x)for x in xs)+']'
def packed_ref(name,refs,bits):
 assert all(0<=r<1<<bits for r in refs)
 ps=[refs[j:j+64]for j in range(0,len(refs),64)];ints=[sum(r<<(bits*k)for k,r in enumerate(p))for p in ps]
 assert [((ints[j//64]>>(bits*(j%64)))&((1<<bits)-1))for j in range(len(refs))]==refs
 def go(a,b):
  if b-a==1:return hex(ints[a])
  m=(a+b)//2;return f'(if page<{m} then {go(a,m)} else {go(m,b)})'
 return f'def {name} (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(ps)} then {go(0,len(ps))} else 0; (w >>> ({bits}*(i%64))) &&& {(1<<bits)-1}\n'
def paged(prefix,start,end,decl):
 starts=list(range(start,end,64));pp=[opt+decl(j,min(64,end-j))for j in starts]
 def dispatch(a,b,t):
  if b-a==1:
   j=starts[a];return [' '*t+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*t+f'rw [show {j}+(i-{j})=i by omega] at h',' '*t+'exact h']
  m=(a+b)//2;l=dispatch(a,m,t+2);r=dispatch(m,b,t+2);return [' '*t+f'by_cases hh{starts[m]} : i<{starts[m]}',' '*t+'· '+l[0].lstrip(),*l[1:],' '*t+'· '+r[0].lstrip(),*r[1:]]
 return '\n'.join(pp),'\n'.join(dispatch(0,len(starts),2))
prev=base;prevBank=rootNs;bankExpr=decode(rootids);rewrites=[rootNs];stateW=[];count=old
for q,(a,b) in enumerate(packets,1):
 assert count==old+a;rows=local[a:b];r=target+'.R1';N=ns(r);fresh=N+'.u19Fresh';state=N+'.u19State';freshids=[i for i,m,h in rows];freshExpr=decode(freshids);size=b-a;assert size<=400
 # Actual H1 only NEW bank; H2 tail asks final output from direct append of old accepted membership + H1.
 parentDecl=ns(prev)+'.H'+target.rsplit('.H',1)[1]
 root=f'''{imp(prev)}\nimport Mathlib\nnamespace {N}\n{opt}theorem u19Fresh : ∃ b : Nat → Nat, b = {freshExpr} := ⟨_,rfl⟩
{opt}theorem u19State : ∃ b : Nat → Nat, b = (fun i => if i<{count} then (Classical.choose {prevBank}) i else (Classical.choose u19Fresh) (i-{count})) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, ({valid(prevBank,count)}) → {valid('u19Fresh',size)}
def H2 : Prop := ∀ f : Nat → Bool, ({valid('u19State',count+size)}) → {tail}
{opt}theorem main : H1 → H2 → {parentDecl} := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : {valid('u19State',count+size)} := by
    intro j hj
    rw [Classical.choose_spec u19State]
    by_cases h : j<{count}
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-{count}) (by omega)
  exact h2 f hstate i hi he
end {N}
'''
 rootpath=emit('reductions',r,root)
 # One bounded C5 append-only program per genuine packet. All prior root/added clauses have global ordinal.
 rowset=set(freshids);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<count for x in external)
 localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)})
 seed=[word(x)for x in external];assert seed and all(val(w)==mask(x)for w,x in zip(seed,external))
 prog=[];ms=list(map(val,seed));hintcount=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hintcount+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32832;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('No exact conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hintcount<=1800
 outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)
 rec=dict(packet=q,range=[a,b],rows=size,hints=hintcount,seeds=len(seed),previousBank=count,newBank=count+size,root=str(rootpath.relative_to(output)),exactOrderedMasks=True,newOutputs=size)
 # Single leaf uses direct exact input map, one independently verified local RUP packet, and fresh output map only.
 s=f'{imp(r)}\nimport Mathlib\n'+engine+f'\nnamespace U19ChronPacket\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {prevBank} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rewrites)+']\n'
 s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
 cond=lambda i:f'seedRef ({i})<{count} ∧ seedMask ({i})=bankIn (seedRef ({i}))'
 pp,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel')
 s+=pp+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{count}, Sat f ((Classical.choose {prevBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨b,q⟩ := seedEq i hn
  have v := h (seedRef i) b
  rw [← bankInEq, ← q] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
{opt}theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = {size} := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) i
'''
 cond=lambda i:f'wantedMask ({i})=outMask ({i})'
 pp,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel')
 s+=pp+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U19ChronPacket
open U19ChronPacket Q7Rup
{opt}theorem OMA.solution : {N}.H1 := by
  intro f hf i hi
  have good := check_sound ws ts os (seedGood f hf) checkOK
  have q := outEq i hi
  change Sat f (wantedMask i)
  rw [q]
  exact outGood f good i hi
'''
 leafpath=emit('proofs',r+'.H1',s);rec.update(leaf=str(leafpath.relative_to(output)),bytes=leafpath.stat().st_size);records.append(rec)
 # Next witness is direct append of exact old + new bank, never compared as a mixed output list.
 bankExpr=f'(fun i : Nat => if i<{count} then ({bankExpr}) i else ({freshExpr}) (i-{count}))';rewrites=[state,*rewrites,fresh];prev=r;target=r+'.H2';prevBank=state;count+=size
assert count==len(ids);assert all(ix[x]>=old for x in outids if x not in rootids)
# Final output map exact; final RUP result still requires 4 genuine range proofs (source generation separately).
outref=[ix[x]for x in outids];assert all(mask(ids[j])==mask(x)for x,j in zip(outids,outref));new_count=sum(j>=old for j in outref);assert new_count==1388
(output/'FINAL-MAP.json').write_text(json.dumps(dict(status='independent exact output index mapping only; final Lean range sources pending',target=target,previous=prev,prevBank=prevBank,count=count,globalOrdinal=outref,newOutputs=new_count,fullOutputRows=len(outids)),indent=2)+'\n')
(output/'SOURCE-AUDIT.json').write_text(json.dumps(dict(status='SOURCE_ONLY_NO_FULL_LEAN',target=base+'.H2',packetCount=len(records),rows=sum(r['rows']for r in records),hints=sum(r['hints']for r in records),maxPacketHints=max(r['hints']for r in records),maxPacketBytes=max(r['bytes']for r in records),exactAllRowsOutputsAndOrderedHintMasks=True,noInheritedReplay=True,records=records,files=files,remainingFinalMap=target),indent=2)+'\n');print([(r['packet'],r['rows'],r['hints'],r['seeds'],r['bytes'])for r in records]);print('final',target,'count',count,'packets',len(records))
# Four final exact output-index ranges (no RUP): transfer already-proved append state to the existing quoted target.
r=target+'.R1';N=ns(r);parentDecl=ns(prev)+'.H2';ranges=[(0,832),(832,1664),(1664,2496),(2496,3372)]
parts=[f'∀ f : Nat → Bool, ({valid(prevBank,count)}) → '+tail.replace('∀ i<3372,',f'∀ i : Nat, {a} ≤ i → i < {b} →')for a,b in ranges];assert all(len(x)<=2000 for x in parts)
root=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'+''.join(f'def H{i+1} : Prop := {x}\n'for i,x in enumerate(parts))+opt+f'''theorem main : H1 → H2 → H3 → H4 → {parentDecl} := by
  intro a b c d f h i hi e
  by_cases q1 : i < 832
  · exact a f h i (by omega) q1 e
  by_cases q2 : i < 1664
  · exact b f h i (by omega) q2 e
  by_cases q3 : i < 2496
  · exact c f h i (by omega) q3 e
  exact d f h i (by omega) hi e
end {N}
''';emit('reductions',r,root)
v3=next((O/'proofs').glob('*.H2.lean')).read_text();tag=re.search(r'^def outRef : Nat → Nat := (.*)$',v3,re.M)[1];wanted=re.search(r'^noncomputable def wantedMask .*$',v3,re.M)[0];wantBank=re.search(r'Classical.choose ([^)]*u19Bank2176)',wanted)[1]
for k,(a,b)in enumerate(ranges,1):
 s=f'{imp(r)}\nimport Mathlib\nnamespace U19FinalMap\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {prevBank} := by\n  unfold bankIn\n  rw ['+', '.join('Classical.choose_spec '+x for x in rewrites)+']\n'+f'def outRef : Nat → Nat := {tag}\ntheorem outRefEq : outRef = Classical.choose {ns(base)}.u19TaggedBank := (Classical.choose_spec {ns(base)}.u19TaggedBank).symm\n'+wanted+'\n'+packed_ref('finalRef',outref,13)
 cond=lambda i:f'outRef ({i})%2≠0 → finalRef ({i})<{count} ∧ wantedMask ({i})=bankIn (finalRef ({i}))'
 pp,dp=paged('out',a,b,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {wantBank}]\n  decide +kernel')
 s+=pp+'\n'+opt+f'theorem outEq (i : Nat) (hl : {a} ≤ i) (hi : i < {b}) : {cond("i")} := by\n'+dp+'\n'+f'''end U19FinalMap
open U19FinalMap
{opt}theorem OMA.solution : {N}.H{k} := by
  intro f hf i hl hi e
  have ee : outRef i%2≠0 := by rwa [outRefEq]
  obtain ⟨b,q⟩ := outEq i hl hi ee
  change ∃ j, (wantedMask i).testBit j = true ∧ f (j/2) = (j%2 == 0)
  rw [q,bankInEq]
  exact hf _ b
''';emit('proofs',r+f'.H{k}',s)
obj=json.loads((output/'SOURCE-AUDIT.json').read_text());obj.update(status='SOURCE_ONLY_COMPLETE_PACKET_CHAIN_AND_FINAL_MAP_NO_FULL_LEAN',files=files,finalMapRoot=r,finalMapRanges=ranges,totalFiles=len(files),maxSourceBytes=max(x['bytes']for x in files.values()),noRemainingSource=True);(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print('complete source-only',len(files),'max',obj['maxSourceBytes'])
