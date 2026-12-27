import pathlib
s=pathlib.Path('ugraph.py').read_text().replace('/next/Seven','/next/FiveNew').replace("json.load(open('audit-'+group+'.json'))['trace']","(p/'solved').read_text().splitlines()[1].split()[0]").replace("3564 16780","2730 48602")
exec(s)
d={0,12,48,int(group[-2:]),60}
bits={281+x:int(x in d) for x in range(64)}
for x in d:bits[1+x]=bits[65+x]=1
for i in range(len(base),n):
 if not vis[i]:continue
 a,b,k=A[i],B[i],K[i]
 if k in bits:r=b if bits[k] else a
 elif not (masks[a]>>(2*k)&1):r=a
 elif not (masks[b]>>(2*k+1)&1):r=b
 else:
  masks[i]=(masks[a]^(1<<(2*k)))|(masks[b]^(2<<(2*k)))
  continue
 masks[i]=masks[r];A[i]=r;B[i]=0
assert not masks[goal]&~sum(1<<(2*k+t) for k,t in bits.items())
active=bytearray(n);active[goal]=1
steps=0
for i in reversed(range(len(base),n)):
 if active[i]:
  active[A[i]]=1
  if B[i]:active[B[i]]=1;steps+=1
print(group,'square60','roots',sum(active[:len(base)]),'resolution steps',steps,'boundary bits',masks[goal].bit_count())
