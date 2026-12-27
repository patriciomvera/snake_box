"""Emit source-only direct archived donor proof, optionally on isolated worker.

No solver. Explicit inputs: exact archived CNF/LRAT, private descriptor list
already mapped by donor_root_rules.py, and the public verified generic engines.
No proof is considered accepted until all generated sources compile and audit.
"""
from pathlib import Path
import argparse,hashlib,json,sys
from gen_rup_chunks import parse,source_block,source_assembly,pack15
from collections import defaultdict
def sha(p):
 with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def write(out,name,s):
 p=out/(name+'.lean');assert len(s.encode())<=512*1024,(name,len(s.encode()))
 p.write_text(s);return name
def make(a):
 g=a.group; t=int(g[1:]);r=[0,12,48,t]
 expected={'R7':('b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5','ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c','075289cd10ea4b2ef233e041cda60c62c72b2e1c2e0c55d9a8ae1a7573f0036a',262048,6420319,6654),'R21':('9acab414dc84257b2dd05387e2055fff0763e8468bb1d0f16657e0961ac68a62','c8ae80fd718fab5a4f491f61fc8ea2fa4bf3caf7804e58d61001a7242488c91a','9db009c87a3a1c53ac90a42828bf4a684e6ac9e512a686cd66ba790f5b661d9e',253271,6307446,7217)}[g]
 assert tuple(sha(x)for x in (a.cnf,a.lrat,a.descriptors))==expected[:3]
 roots,rows,words,last=parse(a.cnf,a.lrat)
 used=sorted({x for _,_,rr in rows for x in rr if x<len(roots)})
 assert (len(rows),sum(len(rr)for _,_,rr in rows),len(used))==expected[3:]
 rules=json.load(a.descriptors.open());assert len(rules)==len(roots)-1==53915
 out=a.dest;out.mkdir(parents=True,exist_ok=False);order=[];data=[];proof=[]
 # Explicit small 32-root groups; public proof links never import private data files.
 for k in range(0,len(used),32):
  rn=f'{g}RD{k//32:04d}';pn=f'{g}RP{k//32:04d}'
  ids=used[k:k+32];data.append(rn);proof.append(pn)
  s=f'import RupReplay5\nnamespace Q7Direct.{rn}\ndef words : List Nat := ['+', '.join(hex(roots[i])for i in ids)+f']\nend Q7Direct.{rn}\n'
  order.append(write(out,rn,s))
  v=f'import DonorSeed\nimport {rn}\nnamespace Q7Direct.{pn}\nopen DonorSeed Wedge Higher Higher.Glued Higher.Six\ndef root : List Nat := {r}\ndef rows : List (Rule × Nat) := [\n'
  v+=',\n'.join(f'  ({rules[i-1]}, {hex(roots[i])})'for i in ids)+']\n'
  v+=f'''set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked : DonorSeed.checked root rows = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wordEq : rows.map Prod.snd = Q7Direct.{rn}.words := by decide +kernel
theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) :
    ∀ u ∈ Q7Direct.{rn}.words, Q7Rup.Sat (model p d w) (Q7Rup.val u) := by
  rw [←wordEq]
  exact DonorSeed.sound h c sub (by decide) (by decide) rfl rows checked
end Q7Direct.{pn}
'''
  order.append(write(out,pn,v))
 # Group data and actual root proof theorem, keeping theorem joins bounded.
 while len(data)>1:
  newd=[];newp=[];level=len(order)
  for k in range(0,len(data),16):
   d1=data[k:k+16];p1=proof[k:k+16];rn=f'{g}RDJoin{level}_{k//16}';pn=f'{g}RPJoin{level}_{k//16}'
   s=''.join(f'import {n}\n'for n in d1)+f'namespace Q7Direct.{rn}\ndef words : List Nat := '+' ++ '.join(f'Q7Direct.{x}.words'for x in d1)+f'\nend Q7Direct.{rn}\n'
   order.append(write(out,rn,s))
   v=''.join(f'import {n}\n'for n in p1)+f'import {rn}\nnamespace Q7Direct.{pn}\nopen Wedge Higher Higher.Glued Higher.Six\ndef root : List Nat := {r}\n'
   v+=f'''theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) :
    ∀ u ∈ Q7Direct.{rn}.words, Q7Rup.Sat (model p d w) (Q7Rup.val u) := by
  intro u hu
  simp only [Q7Direct.{rn}.words,List.mem_append] at hu
'''
   if len(p1)>1:
    v+='  rcases hu with '+'|'.join('hu'for _ in p1)+'\n'
    for pn1 in p1:v+=f'  · exact Q7Direct.{pn1}.sound h c sub u hu\n'
   else:v+=f'  exact Q7Direct.{p1[0]}.sound h c sub u hu\n'
   v+=f'end Q7Direct.{pn}\n'
   order.append(write(out,pn,v));newd.append(rn);newp.append(pn)
  data,proof=newd,newp
 rootsName=g+'Roots';rootProof=g+'RootProof'
 order.append(write(out,rootsName,f'import {data[0]}\nnamespace Q7Direct.{rootsName}\ndef words : List Nat := Q7Direct.{data[0]}.words\nend Q7Direct.{rootsName}\n'))
 order.append(write(out,rootProof,f'''import {rootsName}
import {proof[0]}
namespace Q7Direct.{rootProof}
open Wedge Higher Higher.Six
theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : ({r}:List Nat) ⊆ d) :
    ∀ u ∈ Q7Direct.{rootsName}.words, Q7Rup.Sat (model p d w) (Q7Rup.val u) :=
  Q7Direct.{proof[0]}.sound h c sub
end Q7Direct.{rootProof}
'''))
 # The exact original order is preserved within every bounded RUP block.
 provider={i:(-1,j)for j,i in enumerate(used)};provvals={-1:[words[i]for i in used]};j=k=0;meta=[]
 while j<len(rows):
  end=j;hc=0
  while end<len(rows)and end-j<200:
   rr=rows[end][2]
   if end>j and hc+len(rr)>1800:break
   hc+=len(rr);end+=1
  while True:
   seen=set();external=set()
   for i,w,rr in rows[j:end]:external.update(x for x in rr if x not in seen);seen.add(i)
   I=sorted(external)
   if len(I)+end-j>=32768:end=j+max(1,(end-j)//2);continue
   slots={i:o for o,i in enumerate(I)};ts=[]
   for i,w,rr in rows[j:end]:
    ts.append((w,len(rr),pack15([slots[x]for x in rr])));slots[i]=len(slots)
   O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
   outs=[(slots[i],words[i])for i in O]
   bn,s=source_block(g,k,[words[i]for i in I],ts,outs)
   if len(s.encode())<=500000:break
   assert end>j+1;end=j+max(1,(end-j)*3//4)
  assert all(i in provider for i in I)
  assert [provvals[provider[i][0]][provider[i][1]]for i in I]==[words[i]for i in I]
  an,v=source_assembly(g,k,provider,I)
  order.append(write(out,bn,s));order.append(write(out,an,v))
  meta.append({'block':k,'start':j,'end':end,'hints':sum(t[1]for t in ts),'inputs':len(I),'outputs':len(O),'block_sha256':sha(out/(bn+'.lean')),'assembly_sha256':sha(out/(an+'.lean'))})
  provvals[k]=[words[i]for i in O]
  for o,i in enumerate(O):provider[i]=(k,o)
  j=end;k+=1
 assert rows[-1][1]==0 and provider[rows[-1][0]][0]==k-1
 lastName=f'{g}A{k-1:05d}'
 source=f'''import {lastName}
import {rootProof}
namespace Q7Direct.{g}
open Wedge Higher Higher.Six
theorem refutes {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : ({r}:List Nat) ⊆ d) : False := by
  have good := Q7Direct.{rootProof}.sound h c sub
  have z := Q7Direct.{lastName}.sound good 0 (by decide)
  exact Q7Rup.refute z
theorem done : Banned 6 {r} := by
  intro p g c ports
  obtain ⟨w,d,h⟩ := Higher.sheetOf g
  rw [c] at h
  exact refutes h c (fun x hx => (h.ports x).mpr (ports x hx))
end Q7Direct.{g}
#print axioms Q7Direct.{g}.done
'''
 order.append(write(out,g+'Done',source))
 files=sorted(out.glob('*.lean'))
 report={'group':g,'cnf_sha256':sha(a.cnf),'lrat_sha256':sha(a.lrat),'descriptor_sha256':sha(a.descriptors),'reachable_additions':len(rows),'root_count':len(used),'ordered_hints':sum(len(rr)for _,_,rr in rows),'blocks':meta,'source_count':len(files),'source_bytes':sum(p.stat().st_size for p in files),'source_sha256':{p.name:sha(p)for p in files},'build_order':order,'final_theorem':f'Q7Direct.{g}.done'}
 (out/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
 (out/'BUILD-ORDER.txt').write_text('\n'.join(order)+'\n')
 print(g,'source emission only',len(files),'modules',len(meta),'B blocks',report['source_bytes'],'bytes')
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('group',choices=['R7','R21']);p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('descriptors',type=Path);p.add_argument('dest',type=Path)
 make(p.parse_args())
