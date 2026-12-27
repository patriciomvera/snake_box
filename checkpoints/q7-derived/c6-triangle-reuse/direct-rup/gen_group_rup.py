"""Complete source-only modular proof of each existing G root formula.
Uses the original archived positive LRAT directly, exact typed root rules,
and model-agnostic Q7Rup checking. No solver/branch search. Each emitted block
carries its exact clause list, check, and explicit proof dependency map."""
from pathlib import Path
import sys,json,hashlib
sys.path.insert(0,str(Path('../c5triangle').resolve()))
from gen_rup_chunks import parse,source_block,source_assembly,pack15
from root_rules import constructors
def sha(p):
 with open(p,'rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def gen(g):
 n=int(g[1:]);R,_,pairs,_=json.load(open(f'private/source/tools/plan{n}.json'));support=[x for x in R if x.bit_count()%2==0]
 cap=9+2*len(support)-len({x^(1<<i)for x in support for i in range(6)})
 d=Path('private')/g;dest=Path('rup-groups')/g;dest.mkdir(parents=True,exist_ok=True)
 for l in (d/'hashes').read_text().splitlines():
  dig,file=l.split(maxsplit=1);assert sha(d/file.strip())==dig
 roots,rows,words,last=parse(d/'p.cnf',d/'p.lrat')
 used=sorted({x for _,_,rr in rows for x in rr if x<len(roots)})
 print(g,'exact reachable RUP',len(rows),'units/hints',sum(len(rr)for _,_,rr in rows),'used roots',len(used),flush=True)
 rules,C=constructors(g);assert len(roots)==1+len(rules)
 srcs=[];provider={i:(-1,k)for k,i in enumerate(used)}
 cfg=f'{g}Config';config=f'''import TriangleRup
namespace Q7Direct.{cfg}
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
def root : List Nat := {R}
def support : List Nat := {support}
def pairs : Higher.Family.Pairs := {str([tuple(t)for t in pairs])}
def cap : Nat := {cap}
end Q7Direct.{cfg}
'''
 (dest/f'{cfg}.lean').write_text(config)
 for k in range(0,len(used),256):
  name=f'{g}RootPart{k//256:03d}';srcs.append(name)
  source=f'''import {cfg}
namespace Q7Direct.{name}
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed Q7Direct.{cfg}
def rows : List (Rule × Nat) := [
'''+',\n'.join(f'  ({rules[i-1]}, {hex(roots[i])})'for i in used[k:k+256])+'''
]
def words : List Nat := rows.map Prod.snd
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem checked : TriangleRup.checked root root support pairs cap [] rows = true := by decide +kernel
theorem sound {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d)
    (fit : Higher.Family.Fits root pairs d) (lim : ((side true).map (penalty support w)).sum ≤ cap) :
    ∀ u ∈ words, Q7Rup.Sat (model p d w) (Q7Rup.val u) :=
  TriangleRup.sound h c sub sub (by decide) rfl fit lim (by simp) rows checked
'''+f'end Q7Direct.{name}\n'
  (dest/f'{name}.lean').write_text(source)
 source=''.join('import '+s+'\n'for s in srcs)+f'''namespace Q7Direct.{g}Roots
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed Q7Direct.{cfg}
def words : List Nat := '''+' ++ '.join(f'Q7Direct.{s}.words'for s in srcs)+'''
theorem sound {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d)
    (fit : Higher.Family.Fits root pairs d) :
    ∀ u ∈ words, Q7Rup.Sat (model p d w) (Q7Rup.val u) := by
  have lim : ((side true).map (penalty support w)).sum ≤ cap :=
    budget h (fun x hx => sub ((by decide : support ⊆ root) hx)) (by decide)
  intro u hu
  simp only [words,List.mem_append] at hu
'''
 if len(srcs)>1:
  source+='  rcases hu with '+ '|'.join(['hu']*len(srcs))+'\n'
  for s in srcs:source+=f'  · exact Q7Direct.{s}.sound h c sub fit lim u hu\n'
 else:source+=f'  exact Q7Direct.{srcs[0]}.sound h c sub fit lim u hu\n'
 source+=f'end Q7Direct.{g}Roots\n'
 (dest/f'{g}Roots.lean').write_text(source)
 # Exact prior-result mapping with compact 15-bit slots per bounded block.
 j=k=0;meta=[]
 while j<len(rows):
  end=j;seen=set();inp=set();hc=0
  while end<len(rows) and end-j<1500:
   i,w,rr=rows[end]
   if end>j and hc+len(rr)>20000:break
   inp.update(x for x in rr if x not in seen);seen.add(i);hc+=len(rr);end+=1
  assert end>j
  while True:
   seen=set();inp=set()
   for i,w,rr in rows[j:end]:inp.update(x for x in rr if x not in seen);seen.add(i)
   I=sorted(inp)
   if len(I)+end-j>=32768:end=j+max(1,(end-j)//2);continue
   slots={i:k for k,i in enumerate(I)};ts=[]
   for i,w,rr in rows[j:end]:ts.append((w,len(rr),pack15([slots[x]for x in rr])));slots[i]=len(slots)
   O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
   outs=[(slots[i],words[i])for i in O]
   name,s=source_block(g,k,[words[i]for i in I],ts,outs)
   if len(s.encode())<=400000:break
   assert end>j+1;end=j+max(1,(end-j)*3//4)
  assert all(i in provider for i in I)
  asm,asrc=source_assembly(g,k,provider,I);assert len(asrc.encode())<=512*1024
  (dest/f'{name}.lean').write_text(s);(dest/f'{asm}.lean').write_text(asrc)
  meta.append({'block':k,'start':j,'end':end,'hints':sum(t[1]for t in ts),'inputs':len(I),'outputs':len(O),'block_sha256':hashlib.sha256(s.encode()).hexdigest(),'assembly_sha256':hashlib.sha256(asrc.encode()).hexdigest()})
  for oi,i in enumerate(O):provider[i]=(k,oi)
  j=end;k+=1
 assert rows[-1][1]==0 and provider[rows[-1][0]][0]==k-1
 lastName=f'{g}A{k-1:05d}'
 source=f'''import {lastName}
namespace Q7Direct.{g}
open Q7Rup Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty Q7Direct.{cfg}
theorem refutes {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d)
    (fit : Higher.Family.Fits root pairs d) : False := by
  have good := Q7Direct.{g}Roots.sound h c sub fit
  have z := Q7Direct.{lastName}.sound good 0 (by decide)
  exact Q7Rup.refute z
theorem done : Higher.Family.Done root pairs := Higher.Family.doneOf (by decide) rfl refutes
end Q7Direct.{g}
#print axioms Q7Direct.{g}.done
'''
 (dest/f'{g}Done.lean').write_text(source)
 files=sorted(dest.glob('*.lean'));report={'group':g,'cnf_sha256':sha(d/'p.cnf'),'lrat_sha256':sha(d/'p.lrat'),'reachable_additions':len(rows),'root_count':len(used),'ordered_hints':sum(len(rr)for _,_,rr in rows),'root_parts':srcs,'blocks':meta,'source_bytes':sum(f.stat().st_size for f in files),'source_count':len(files),'source_sha256':{f.name:sha(f)for f in files}}
 (dest/'manifest.json').write_text(json.dumps(report,indent=2))
 print(g,'complete modular sources',len(files),'blocks',len(meta),'bytes',report['source_bytes'],flush=True)
if __name__=='__main__':
 for g in sys.argv[1:]:gen(g)
