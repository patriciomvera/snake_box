#!/usr/bin/env python3
"""Source-only compare C6 successful complementary live carry to same exact U13 first transition."""
import pathlib,json,re,hashlib,heapq,collections
exec(pathlib.Path('plan_U13_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
p=json.loads(pathlib.Path('U13-indexed-bank-plan-v1.json').read_text());a,b=p['cuts'][0]['cut'],p['cuts'][1]['cut'];assert (a,b)==(0,1738)
inids=bank(a);outids=bank(b);idx={i:j for j,i in enumerate(inids)}
slots=dict(idx);free=[];nextslot=len(slots);steps=[]
for step,(i,m,hh) in enumerate(nodes[a:b],a+1):
 hs=[slots[x]for x in hh];code=sum(v<<(15*j)for j,v in enumerate(hs))
 for x in set(hh):
  if last[x]==step:heapq.heappush(free,slots.pop(x))
 n=heapq.heappop(free)if free else nextslot
 if n==nextslot:nextslot+=1
 slots[i]=n;steps.append((n,sum(v<<(13*j)for j,v in enumerate(m)),len(hh),code,tuple(hs),m))
assert set(slots)==set(outids)
src=max(pathlib.Path('U13-indexed-bank-complete-source-v1/proofs').glob('*.lean'),key=lambda x:len(x.name));s=src.read_text();assert hashlib.sha256(s.encode()).hexdigest()=='dc42783c88b9fe23d9217965c98f1c1b76b655324c232f63f88d16ff411a2f55'
programs=re.findall(r'def p\d+ : List Q7RupNew.Step := \[.*?\]',s,re.S)
chunks=[];i=0
for pg in programs:
 rows=[(int(x),int(w,16),int(n),int(c,16)) for x,w,n,c in re.findall(r'⟨(\d+),(0x[0-9a-f]+),(\d+),(0x[0-9a-f]+)⟩',pg)]
 assert rows==[x[:4]for x in steps[i:i+len(rows)]];chunks.append(steps[i:i+len(rows)]);i+=len(rows)
assert i==len(steps)
newids=[i for i in outids if i not in idx];inherit=[i for i in outids if i in idx];live=set(slots[i]for i in newids);livebacks=[]
for ch in reversed(chunks):
 liveout=set(live);lastwrites={}
 for r in ch:lastwrites[r[0]]=r[5]
 keep={j:lastwrites[j]for j in liveout if j in lastwrites}
 for slot,w,c,code,hints,m in reversed(ch):
  live.discard(slot);live.update(hints)
 livebacks.append((set(live),liveout,keep))
livebacks.reverse()
assert live<=set(range(len(inids)))
# Independent forward replay using only live checkpoint carry, with fallback valid root row.
base=[data[inids[i]] if i in live else data[inids[0]]for i in range(4096)]
full=[data[inids[i]] if i<len(inids)else data[inids[0]]for i in range(4096)]
counts=[]
for j,(ch,(li,lo,keep))in enumerate(zip(chunks,livebacks),1):
 assert all(base[i]==full[i]for i in li)
 tmp=base.copy()
 for slot,w,c,code,hints,m in ch:
  assert all(tmp[i]==full[i]for i in hints)
  tmp[slot]=m;full[slot]=m
 for i,r in keep.items(): assert tmp[i]==r;base[i]=r
 assert all(base[i]==full[i]for i in lo)
 counts.append({'chunk':j,'rows':len(ch),'hints':sum(r[2]for r in ch),'liveIn':len(li),'liveOut':len(lo),'carryChanged':len(keep)})
assert all(base[slots[i]]==data[i]for i in newids)
obj=dict(status='SOURCE_ONLY_FEASIBILITY_NO_KERNEL_EXECUTION',sourceCurrentSHA=hashlib.sha256(s.encode()).hexdigest(),exact21ProgramsUnchanged=True,programSHA=hashlib.sha256('\n'.join(programs).encode()).hexdigest(),initialRows=len(inids),requiredSeedRows=len(live),unusedSeedRows=len(inids)-len(live),derivedOutputs=len(newids),inheritedOutputs=len(inherit),allWrites=len(steps),carryChangedRows=sum(z['carryChanged']for z in counts),chunks=counts,deterministicReplayExactAllHintValues=True,allNewOutputsExact=True,mechanism='C6 actual complementary inherited/new separation + sparse live changed carry; RUP-specific certificate let z=run ...; z.1 && fits z.2 rows. Kernel must prove every bool, then writes/put4 soundness.')
out=pathlib.Path('U13-live-carry-v5-feasibility.json');out.write_text(json.dumps(obj,indent=2)+'\n');print({k:v for k,v in obj.items()if k!='chunks'})
