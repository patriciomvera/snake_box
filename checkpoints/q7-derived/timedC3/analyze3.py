from pathlib import Path
import sys,collections
s=Path(sys.argv[1]).read_text().splitlines()
pairs=[tuple(map(int,x.split())) for x in Path('markers3').read_text().splitlines()]
grp=collections.Counter(); entries=[]
for (a,i),(b,j) in zip(pairs,pairs[1:]):
 ns=next((l.split()[1] for l in reversed(s[:i]) if l.startswith('namespace ')),'?')
 th=next((l.split()[1] for l in s[i-1:j-1] if l.startswith(('theorem ','def '))),'other')
 grp[ns]+=b-a
 entries.append((b-a,i,j,ns,th))
print(grp,sum(grp.values()))
for e in sorted(entries,reverse=True)[:12]:print(*e)
