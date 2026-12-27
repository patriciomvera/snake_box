"""Source-only compact LRAT RUP proof modules with exact cross-block assembly.

The input is a DIMACS CNF and positive-hint text LRAT (optionally .gz/.xz).
No solver call. Each chunk's Lean proof independently checks its actual RUP
steps, exact output words, and exact prior-clause references via Q7Rup.
"""
import argparse, gzip,lzma,hashlib,json,sys,time
from pathlib import Path
from array import array
def mask(ls):return sum(1<<(2*abs(x)+(x<0)) for x in set(ls))
def word(m):
 w=0;j=0
 while m:
  b=m&-m;k=b.bit_length()-1
  assert 1<k<8192
  w|=k<<(13*j);m-=b;j+=1
 return w
def pack15(xs):
 c=0
 for x in reversed(xs):
  assert 0<=x<32768;c=(c<<15)|x
 return c
def reader(p):
 if p.suffix=='.gz':return gzip.open(p,'rt')
 if p.suffix=='.xz':return lzma.open(p,'rt')
 return p.open()
def parse(cnf,lrat):
 with cnf.open() as f:
  _,_,n,m=next(f).split(); n,m=int(n),int(m)
  roots=[0]+[word(mask(map(int,l.split()[:-1])))for l in f]
 assert len(roots)==m+1
 ids=array('I'); offsets=array('I',[0]);refs=array('I');targets=[]
 with reader(lrat) as f:
  for row in f:
   a=row.split()
   if a[1]=='d':continue
   i=int(a[0]);j=a.index('0');rr=list(map(int,a[j+1:-1]))
   assert rr and min(rr)>0 and max(rr)<i,(i,'not ordered RUP')
   ids.append(i); targets.append(word(mask(map(int,a[1:j]))))
   refs.extend(rr);offsets.append(len(refs))
 assert targets[-1]==0
 use=bytearray(ids[-1]+1);use[ids[-1]]=1
 for j in reversed(range(len(ids))):
  if use[ids[j]]:
   for x in refs[offsets[j]:offsets[j+1]]:use[x]=1
 # Retain the exact target mask and ordered antecedents; adding all refs is
 # sound even after original deletions because every earlier clause was valid.
 rows=[(int(ids[j]),targets[j],refs[offsets[j]:offsets[j+1]])for j in range(len(ids))if use[ids[j]]]
 words=dict(enumerate(roots));words.update((i,w)for i,w,_ in rows)
 last={}
 for j,(i,w,rr) in enumerate(rows):
  for x in rr:last[x]=j
 last[rows[-1][0]]=len(rows)
 return roots,rows,words,last

def source_block(tag,k,inputs,ts,outs):
 name=f'{tag}B{k:05d}'
 ns=f'Q7Direct.{name}'
 s=f'import RupReplay5\nnamespace {ns}\nopen Q7Rup\n'
 s+='def inputs : List Nat := ['+', '.join(map(hex,inputs))+']\n'
 s+='def steps : List Step := [\n'+',\n'.join(f'  ⟨{hex(w)}, {n}, {hex(c)}⟩' for w,n,c in ts)+'\n]\n'
 s+='def outputs : List (Nat × Nat) := ['+', '.join(f'({i}, {hex(w)})'for i,w in outs)+']\n'
 s+='def outputWords : List Nat := outputs.map Prod.snd\n'
 s+='''set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem verified : check inputs steps outputs = true := by decide +kernel
theorem sound {f : Nat → Bool} (h : ∀ w ∈ inputs, Sat f (val w)) :
    ∀ w ∈ outputWords, Sat f (val w) := by
  intro w hw
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hw
  exact check_sound inputs steps outputs h verified o ho
'''
 s+=f'end {ns}\n'
 return name,s

def source_assembly(tag,k,provider,inputs):
 b=f'{tag}B{k:05d}';name=f'{tag}A{k:05d}';ns=f'Q7Direct.{name}';bns=f'Q7Direct.{b}'
 deps=sorted(set(provider[i][0]for i in inputs))
 dMap={j:i for i,j in enumerate(deps)}
 srcs=[f'Q7Direct.{tag}Roots.words'if j<0 else f'Q7Direct.{tag}B{j:05d}.outputWords'for j in deps]
 routes=[(dMap[provider[i][0]],provider[i][1])for i in inputs]
 s=f'import {tag}Roots\nimport {b}\n'+''.join(f'import {tag}A{j:05d}\n'for j in deps if j>=0)
 s+=f'namespace {ns}\nopen Q7Rup\n'
 s+='def sources : List (List Nat) := ['+', '.join(srcs)+']\n'
 s+='def route : List (Nat × Nat) := ['+', '.join(f'({a}, {b})'for a,b in routes)+']\n'
 s+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem indices : indexOK sources route = true := by decide +kernel\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem mapping : {bns}.inputs = gather sources route := by decide +kernel\n'
 s+=f'theorem sound {{f : Nat → Bool}} (h : ∀ w ∈ Q7Direct.{tag}Roots.words, Sat f (val w)) :\n    ∀ w ∈ {bns}.outputWords, Sat f (val w) := by\n'
 s+=f'  apply {bns}.sound\n  rw [mapping]\n  apply gather_sound sources route _ indices\n  intro s hs\n  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
 if len(deps)==1:
  s+='  subst s\n'
  s+='  exact '+('h' if deps[0]<0 else f'Q7Direct.{tag}A{deps[0]:05d}.sound h')+'\n'
 else:
  s+='  rcases hs with '+'|'.join(['rfl']*len(deps))+'\n'
  for j in deps:s+='  · exact '+('h'if j<0 else f'Q7Direct.{tag}A{j:05d}.sound h')+'\n'
 s+=f'end {ns}\n'
 return name,s

def generate(tag,cnf,lrat,dest,maxadds,maxhints,maxbytes):
 roots,rows,words,last=parse(cnf,lrat)
 print(tag,'reachable RUP additions',len(rows),'root count',len(roots)-1,'ordered hints',sum(len(rr)for _,_,rr in rows),flush=True)
 dest.mkdir(parents=True,exist_ok=True)
 # RootWords order exactly the original CNF clause order (IDs 1..m).
 rootName=f'{tag}Roots'
 rootSrc='import RupReplay5\nnamespace Q7Direct.'+rootName+'\n'
 vals=roots[1:]
 for i in range(0,len(vals),32):
  rootSrc+=f'def r{i} : List Nat := ['+', '.join(hex(w)for w in vals[i:i+32])+']\n'
 rootSrc+='set_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\ndef words : List Nat := '+' ++ '.join(f'r{i}'for i in range(0,len(vals),32))+'\nend Q7Direct.'+rootName+'\n'
 (dest/f'{rootName}.lean').write_text(rootSrc)
 provider={i:(-1,i-1)for i in range(1,len(roots))}
 j=0;k=0;meta=[]
 while j<len(rows):
  end=j;seen=set();inp=set();hc=0
  while end<len(rows) and end-j<maxadds:
   i,w,rr=rows[end]
   if end>j and hc+len(rr)>maxhints:break
   inp.update(x for x in rr if x not in seen);seen.add(i);hc+=len(rr);end+=1
  assert end>j
  while True:
   seen=set();inp=set()
   for i,w,rr in rows[j:end]:inp.update(x for x in rr if x not in seen);seen.add(i)
   I=sorted(inp)
   if len(I)+end-j>=32768:
    end=j+max(1,(end-j)//2);continue
   slots={i:k for k,i in enumerate(I)}
   ts=[]
   for i,w,rr in rows[j:end]:
    ts.append((w,len(rr),pack15([slots[x]for x in rr])))
    slots[i]=len(slots)
   O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
   outs=[(slots[i],words[i])for i in O]
   name,s=source_block(tag,k,[words[i]for i in I],ts,outs)
   if len(s.encode())<=maxbytes:break
   if end==j+1:raise ValueError(('single RUP step too large',tag,j,len(s)))
   end=j+max(1,(end-j)*3//4)
  assert all(i in provider for i in I)
  asm,asrc=source_assembly(tag,k,provider,I)
  assert len(asrc.encode())<=maxbytes
  (dest/f'{name}.lean').write_text(s);(dest/f'{asm}.lean').write_text(asrc)
  meta.append(dict(block=k,start=j,end=end,inputs=len(I),outputs=len(O),hints=sum(t[1]for t in ts),source_bytes=len(s.encode()),assembly_bytes=len(asrc.encode()),input_ids=I,output_ids=O,block_sha256=hashlib.sha256(s.encode()).hexdigest(),assembly_sha256=hashlib.sha256(asrc.encode()).hexdigest()))
  for oi,i in enumerate(O):provider[i]=(k,oi)
  j=end;k+=1
 # The final exact group refutation from independently checked all root clauses.
 assert rows[-1][1]==0 and provider[rows[-1][0]][0]==k-1
 lastName=f'{tag}A{k-1:05d}';lastB=f'{tag}B{k-1:05d}'
 s=f'import {lastName}\nnamespace Q7Direct.{tag}\nopen Q7Rup\n'
 s+=f'theorem refutes {{f : Nat → Bool}} (h : ∀ w ∈ Q7Direct.{tag}Roots.words, Sat f (val w)) : False := by\n  have z := Q7Direct.{lastName}.sound h 0 (by decide)\n  exact refute z\n'
 s+=f'end Q7Direct.{tag}\n#print axioms Q7Direct.{tag}.refutes\n'
 (dest/f'{tag}Refutation.lean').write_text(s)
 report=dict(tag=tag,cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),lrat_sha256=hashlib.file_digest(lrat.open('rb'),'sha256').hexdigest(),root_count=len(roots)-1,reachable_additions=len(rows),total_hints=sum(len(rr)for _,_,rr in rows),blocks=meta)
 (dest/'blocks.json').write_text(json.dumps(report,indent=2)+'\n')
 print(tag,'complete source modules',len(meta),'max block bytes',max(x['source_bytes']for x in meta),'total source bytes',sum(x['source_bytes']+x['assembly_bytes']for x in meta),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('dest',type=Path);p.add_argument('--adds',type=int,default=3000);p.add_argument('--hints',type=int,default=40000);p.add_argument('--bytes',type=int,default=500000)
 a=p.parse_args();generate(a.tag,a.cnf,a.lrat,a.dest,a.adds,a.hints,a.bytes)
