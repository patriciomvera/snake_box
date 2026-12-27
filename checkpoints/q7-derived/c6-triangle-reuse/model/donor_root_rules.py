"""Map exact archived R7/R21 donor CNF rows to existing six-crossing root
rule descriptors, without solver or search. Shared with C6 donor agent."""
from pathlib import Path
import re,itertools as I,sys,collections
from root_rules import constructors
def roots(t):
 base,C=constructors('G7');D=lambda x:193+x;slot=lambda x,s:1+x+64*s
 r=[0,12,48,t];allowed=[x for x in range(64)if all((x^y).bit_count()>1 for y in r)]
 table={}
 def add(desc,cs):table.setdefault(frozenset(cs),desc)
 # Exact base common physical clauses and counter/residue suffix.
 common=7048
 for desc,c in zip(base[8:common],C[8:common]):add(desc,c)
 for desc,c in zip(base[common:],C[common:]):
  if re.match(r'\(\.(hole|stayc|firstc|incc|capc|phasec|choose3|choose5|adj3|adj5|diff3|diff5) ',desc):add(desc,c)
 for x in r:
  for s in (0,1):add(f'(.pin {x} {s})',[slot(x,s)])
 for x in range(64):
  if x not in r and x not in allowed:add(f'(.absent {x})',[-slot(x,0),-slot(x,1)])
 for x in allowed:
  a=[y for y in allowed if y!=x];add(f'(.extra {x} {a})',[D(y)for y in a])
  for s in (0,1):add(f'(.dbl {x} {s})',[-D(x),slot(x,s)])
 for x,y,z in I.combinations(allowed,3):
  add(f'(.nth {x} {y} {z})',[-slot(u,s)for u in (x,y,z) for s in (0,1)])
 mult={x:sum((x^y).bit_count()==1 for y in [0,12,48])for x in range(64)}
 trouble=[x for x in range(64)if x.bit_count()%2==1 and mult[x]!=1]
 def fix(x,s):return [slot(x,0),slot(x,1)]if mult[x]==0 else [-slot(x,s)]
 for x,y in I.combinations(trouble,2):
  for s,a in I.product(range(2),repeat=2):add(f'(.pair {x} {s} {y} {a})',fix(x,s)+fix(y,a))
 path=Path(f'../c6-port-specialization/R{t}-inputs/exactR{t}.cnf')
 rows=[list(map(int,l.split()[:-1]))for l in path.read_text().splitlines()[1:]]
 missing=[];rules=[]
 for i,row in enumerate(rows,1):
  key=frozenset(row)
  if key not in table:missing.append((i,row));rules.append(None)
  else:rules.append(table[key])
 print(t,'exact rows',len(rows),'mapped',len(rows)-len(missing),'missing',len(missing),missing[:5])
 assert not missing
 return rules,rows
if __name__=='__main__':
 for t in (7,21):roots(t)
