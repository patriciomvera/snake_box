import re,sys,ast,json,hashlib
from pathlib import Path
def packed(mask):
 i=0;w=0
 while mask:
  b=mask&-mask;k=b.bit_length()-1;assert 1<k<8192
  w|=k<<(13*i);mask-=b;i+=1
 return w
def proof_terms(src):
 chunks=[]
 for t in re.split(r'(?m)^theorem linkRoots',src)[1:]:
  body=t.split(':=',1)[1].strip()
  if body.startswith('⟨linkRoots'):continue
  # Leaf conjunction expressions consist only of parenthesized exact archived link terms.
  stack=0;start=0
  for j,ch in enumerate(body):
   if ch=='(':
    if stack==0:start=j
    stack+=1
   elif ch==')':
    stack-=1
    assert stack>=0
    if stack==0:chunks.append(body[start:j+1])
 return chunks
def generate(group):
 p=Path('private-recovery')/group
 link=(p/(group+'Link.lean')).read_text()
 match=re.search(r'sub : (\[[^]]+\]) ⊆ d\) \(fit : Higher.KFifth.Fits (\[[^]]+\]) (\[[^]]+\]) d',link)
 assert match
 root,_,fifths=match.groups()
 terms=proof_terms(link)
 masks=[int(row.split()[1])for row in (p/'root_ids').read_text().splitlines()]
 assert len(terms)==len(masks),(len(terms),len(masks))
 # Preserve exact per-root clause order and use original checked physical term for each.
 terms=[x.replace('Higher.','Wedge.').replace('Q7.Orbit001247.','Wedge.')for x in terms]
 dest=Path('root-link-source')/group;dest.mkdir(parents=True,exist_ok=True)
 head='import TriangleModel5\nimport RupReplay5\nnamespace Q7.KReach.'+group+'Public\nopen CertK Wedge Q7.KReach\n'
 info=[]; chunk=32; groupsize=256
 for block in range(0,len(masks),groupsize):
  file=head.replace("import TriangleModel5","import TriangleMustExit5",1) if any("leavePort " in x for x in terms[block:block+groupsize]) else head
  for i in range(block,min(block+groupsize,len(masks)),chunk):
   vals=masks[i:i+chunk]; ps=terms[i:i+chunk]; tag=f'w{i}'
   ws=[hex(packed(x))for x in vals]
   file+=f'def {tag} : List Nat := ['+', '.join(ws)+']\n'
   file+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem link{i} {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) (sub : {root} ⊆ d) (fit : Wedge.KFifth.Fits {root} {fifths} d) :\n    ∀ w ∈ {tag}, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
   file+=f'  intro w hw\n  simp only [{tag},List.mem_cons,List.not_mem_nil,or_false] at hw\n  rcases hw with '+ '|'.join(['rfl']*len(vals))+'\n'
   for term in ps:file+='  · exact '+term+'\n'
  file+='end Q7.KReach.'+group+'Public\n'
  path=dest/f'{group}Links{block:05d}.lean';path.write_text(file)
  assert path.stat().st_size<512*1024;info.append((path.name,path.stat().st_size))
 print(group,len(masks),len(info),max(n for _,n in info),sum(n for _,n in info),flush=True)
 (dest/'SOURCE-SHA256.json').write_text(json.dumps({n:hashlib.sha256((dest/n).read_bytes()).hexdigest()for n,_ in info},indent=2)+'\n')
if __name__=='__main__':
 for group in sys.argv[1:]:generate(group)
