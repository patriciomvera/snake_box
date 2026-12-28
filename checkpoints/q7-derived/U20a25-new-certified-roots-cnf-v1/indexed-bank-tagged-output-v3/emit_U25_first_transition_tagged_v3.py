#!/usr/bin/env python3
"""Exact source-only optimization of the single first transition; preserve v2 hint programs, avoid repeated Store4 output lookup for unchanged input rows."""
import pathlib,hashlib,re,json,heapq,math
plan=pathlib.Path('plan_U25_indexed_bank_v1.py')
exec(plan.read_text().split('# Check ordered LRAT exact hint replay')[0])
p=json.loads(pathlib.Path('U25-indexed-bank-plan-v1.json').read_text());a,b=p['cuts'][0]['cut'],p['cuts'][1]['cut'];assert a==0 and b==1773
inids=bank(a);outids=bank(b);idx={i:j for j,i in enumerate(inids)}
slots=dict(idx);free=[];nextslot=len(slots);steps=[]
for step,(i,m,hh) in enumerate(nodes[a:b],a+1):
    hs=[slots[x] for x in hh];code=sum(v<<(15*j)for j,v in enumerate(hs));assert all(v<32768 for v in hs)
    for x in set(hh):
        if last[x]==step:heapq.heappush(free,slots.pop(x))
    slot=heapq.heappop(free) if free else nextslot
    if slot==nextslot:nextslot+=1
    slots[i]=slot;w=sum(v<<(13*j)for j,v in enumerate(m));steps.append((slot,w,len(hh),code))
assert set(slots)==set(outids)
refs=[2*idx[i] if i in idx else 2*slots[i]+1 for i in outids];assert max(refs)<32768
roots=sum(i in idx for i in outids);new=len(outids)-roots
for i,r in zip(outids,refs):
    if r%2==0:assert inids[r//2]==i
    else:assert slots[i]==r//2
# Packed 15-bit page selector roundtrip.
pages=[refs[j:j+64]for j in range(0,len(refs),64)]
packed=[sum(x<<(15*j)for j,x in enumerate(pg))for pg in pages]
assert [((packed[i//64]>>(15*(i%64)))&32767)for i in range(len(refs))]==refs
def rec(a,b):
    if b-a==1:return hex(packed[a])
    m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
newRef=f'def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<{len(pages)} then {rec(0,len(pages))} else 0; (w >>> (15*(i%64))) &&& 32767'
src=next(pathlib.Path('U25-indexed-bank-writes-only-v2/proofs').glob('*.lean'));s=src.read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='c7367cc5fe282442afc1df4d030198ffff41abcaed08f926759ab313ddbcf22a'
oldPrograms=re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)
# Confirm packed step rows exactly match original trim replay and slot recycling.
pattern=r'⟨(\d+),(0x[0-9a-f]+),(\d+),(0x[0-9a-f]+)⟩'
actual=[(int(x),int(w,16),int(n),int(c,16))for pg in oldPrograms for x,w,n,c in re.findall(pattern,pg)]
assert actual==steps
oldRef=re.search(r'^def outRef : Nat → Nat := .*$',s,re.M);assert oldRef
s=s[:oldRef.start()]+newRef+s[oldRef.end():]
n=re.search(r'^def outRhs \(i : Nat\) : Nat := get4 (s\d+) \(outRef i\)$',s,re.M);assert n
store=n[1];s=s[:n.start()]+f'def outRhs (i : Nat) : Nat :=\n  let r := outRef i\n  if r%2=0 then bankIn (r/2) else get4 {store} (r/2)'+s[n.end():]
options='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
bounds=[]
for j in range(0,len(outids),64):
    bounds.append(options+f'theorem boundPg{j} : ∀ i : Fin {min(64,len(outids)-j)}, outRef ({j}+i.val)%2=0 → outRef ({j}+i.val)/2<{len(inids)} := by decide +kernel')
def dispatch(a,b,indent):
    if b-a==1:
        j=a*64;return [' '*indent+f'have h := boundPg{j} ⟨i-{j},by omega⟩',' '*indent+f'rw [show {j}+(i-{j})=i by omega] at h',' '*indent+'exact h']
    m=(a+b)//2
    return [' '*indent+f'by_cases hh{m} : i<{m*64}', ' '*indent+'· '+dispatch(a,m,indent+2)[0].lstrip(), *dispatch(a,m,indent+2)[1:], ' '*indent+'· '+dispatch(m,b,indent+2)[0].lstrip(),*dispatch(m,b,indent+2)[1:]]
bounds.append(options+f'theorem outBound (i : Nat) (hi : i<{len(outids)}) : outRef i%2=0 → outRef i/2<{len(inids)} := by\n'+'\n'.join(dispatch(0,math.ceil(len(outids)/64),2)))
needle=options+'theorem exactCore';assert s.count(needle)==1
s=s.replace(needle,'\n'.join(bounds)+'\n'+needle)
old='  rw [outEq i hi]\n  exact g21 (outRef i)';assert s.count(old)==1
s=s.replace(old,'''  rw [outEq i hi]
  unfold outRhs
  dsimp only
  by_cases e : outRef i%2=0
  · rw [if_pos e, bankInEq]
    exact h _ (outBound i hi e)
  · rw [if_neg e]
    exact g21 _''')
assert re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)==oldPrograms
d=pathlib.Path('U25-first-transition-tagged-v3');(d/'proofs').mkdir(parents=True,exist_ok=True);out=d/'proofs'/src.name;out.write_text(s)
assert len(s.encode())<=524288
meta=dict(schema='q7.U25.first-transition.tagged-output-v3.source-only',inputCount=len(inids),outputCount=len(outids),unchangedInputRows=roots,derivedRows=new,exactOutputMapRoundtrip=True,exact21PackedProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(oldPrograms).encode()).hexdigest(),sourceSHA=hashlib.sha256(out.read_bytes()).hexdigest(),bytes=out.stat().st_size,peakSlots=nextslot,maxTaggedRef=max(refs),ancestorStatementUnchanged=True,status='SOURCE ONLY. No checker or runtime.')
(d/'TAGGED-OUTPUT-SOURCE-AUDIT.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta)
