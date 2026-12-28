#!/usr/bin/env python3
"""Source-only exact final Store4 snapshot feasibility; no Lean execution."""
import pathlib,hashlib,re,json
exec(pathlib.Path('plan_U25_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
import heapq
p=json.loads(pathlib.Path('U25-indexed-bank-plan-v1.json').read_text());a,b=p['cuts'][0]['cut'],p['cuts'][1]['cut'];assert (a,b)==(0,1773)
inids=bank(a);outids=bank(b);idx={i:j for j,i in enumerate(inids)}
slots=dict(idx);free=[];nextslot=len(slots);steps=[]
capacity=4**6
slotrows=[data[i] for i in inids]+[data[inids[0]]]*(capacity-len(inids));assert len(slotrows)==capacity
for step,(i,m,hh) in enumerate(nodes[a:b],a+1):
 hs=[slots[x] for x in hh];code=sum(v<<(15*j) for j,v in enumerate(hs))
 for x in set(hh):
  if last[x]==step:heapq.heappush(free,slots.pop(x))
 n=heapq.heappop(free) if free else nextslot
 if n==nextslot:nextslot+=1
 slots[i]=n;slotrows[n]=m;steps.append((n,sum(v<<(13*j) for j,v in enumerate(m)),len(hh),code))
assert set(slots)==set(outids) and all(slotrows[slots[i]]==data[i]for i in outids)
# Explicit fully populated depth-6 tree, including dead/stale and padding slots, not merely live output.
pages=[pack(slotrows[i:i+64])for i in range(0,capacity,64)]
assert len(pages)==64 and [x for p in pages for x in unpack(p)]==slotrows
vals=[int.from_bytes(p,'little') for p in pages]
def rec(a,b):
 if b-a==1:return f'({hex(vals[a])},{len(pages[a])})'
 m=(a+b)//2;return f'(if page<{m} then {rec(a,m)} else {rec(m,b)})'
src=next(pathlib.Path('U25-first-transition-tagged-v3/proofs').glob('*.lean'));s=src.read_text();assert hashlib.sha256(s.encode()).hexdigest()=='afe7f393dcde75b6ae1f1fe930a69170797a01812e66cbf1a4e3eeb368ae1804'
programs=re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)
actual=[(int(x),int(w,16),int(n),int(c,16)) for pg in programs for x,w,n,c in re.findall(r'⟨(\d+),(0x[0-9a-f]+),(\d+),(0x[0-9a-f]+)⟩',pg)]
assert actual==steps
# Reuse exact proven source decoder syntax with new packed slot-order pages.
m=re.search(r'def bankIn : Nat → Nat := .*?(?=\ntheorem bankInEq)',s,re.S);assert m
decoder=m.group(0).replace('def bankIn','def finalSlotValue',1)
decoder,n=re.subn(r'    let pair : Nat × Nat := .*?\n',f'    let pair : Nat × Nat := if page<64 then {rec(0,64)} else (0,0)\n',decoder,count=1);assert n==1
insert=decoder+'\ndef finalSnapshot : Store4 := build4 6 finalSlotValue\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem finalSnapshotEq : s21 = finalSnapshot := by rfl\n'
assert s.count('def outRef : Nat → Nat :=')==1
s=s.replace('def outRef : Nat → Nat :=',insert+'def outRef : Nat → Nat :=',1)
old='if r%2=0 then bankIn (r/2) else get4 s21 (r/2)';assert s.count(old)==1;s=s.replace(old,'if r%2=0 then bankIn (r/2) else get4 finalSnapshot (r/2)')
old='  · rw [if_neg e]\n    exact g21 _';assert s.count(old)==1;s=s.replace(old,'  · rw [if_neg e, ← finalSnapshotEq]\n    exact g21 _')
assert re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)==programs
out=pathlib.Path('U25-first-transition-snapshot-v4-source-only');(out/'proofs').mkdir(parents=True,exist_ok=True);f=out/'proofs'/src.name;f.write_text(s)
meta=dict(status='SOURCE_ONLY_UNTESTED_KERNEL_EQUALITY_NO_RUNTIME',sourceSHA=hashlib.sha256(f.read_bytes()).hexdigest(),bytes=f.stat().st_size,snapshotSlots=capacity,packedSnapshotBytes=sum(map(len,pages)),insertBytes=len(insert.encode()),slotRoundtrip=True,activeOutputs=len(outids),exact21ProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(programs).encode()).hexdigest(),fullDepth=6,ancestorStatementUnchanged=True,scope='single first transition only')
(out/'SNAPSHOT-FEASIBILITY.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta);assert f.stat().st_size<=524288
