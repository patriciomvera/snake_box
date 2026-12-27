"""Cross-check saved component tags against the actual inline branch certificates."""
from pathlib import Path
import ast,json,re
root=Path(__file__).resolve().parent.parent
kit=root.parent/'q7-terminal'
src=(kit/json.loads((kit/'cases.json').read_text())['c2_len26']['file']).read_text()
bank=(root/'components26/Masks26.lean').read_text()
def get(k):
    return ast.literal_eval(re.search(k+r' : List Nat := (.*)',bank)[1])
tags=dict(zip(get('restored'),get('tags'),strict=True))
refs=json.loads((root/'geometry26/maps.json').read_text())
assert len(refs)==len(tags)==39
seen=set()
isolated=[]
def decode(code,lo,hi):
    op=code%128
    code>>=7
    if op<32:
        a,b=1<<op,1<<(op+32)
        code=decode(code,lo|a,hi&~b)
        return decode(code,lo|b,hi&~a)
    if op<96:
        z=op-32
        if all(not (hi>>(z^(1<<j)))&1 for j in range(6)):
            isolated.append((hi^lo).bit_count()//2)
        return code
    assert lo==hi
    if op==98:seen.add((lo,code%2**64))
    return code>>{97:30,98:64,99:128}[op]
entries=re.findall(r'\((\d+),(\d+),(\d+),(0x[\da-f]+)\)',src)
assert len(entries)==332
for row in entries:
    d,h,i,c=(int(x,0) for x in row)
    t=(2**32-1)^h
    assert decode(c,d|(d<<32)|(1<<i),(t|(t<<32))&~(1<<(i+32)))==0
used=set()
for m,t in tags.items():
    rows=refs[str(m)]
    if t<64:
        assert not rows and (m>>t)&1 and all(not ((m>>(t^(1<<j)))&1) for j in range(6))
        continue
    assert rows
    for p,z in rows:
        assert sorted(p)==list(range(6)) and 0<=z<64
        def send(a):
            return sum(1<<(z^sum(((i>>j)&1)<<p[j] for j in range(6))) for i in range(64) if a>>i&1)
        a,b=send(m),send(m&t)
        assert (a,b) in seen or (a,a^b) in seen
        used.add(a)
assert len(used)==48
print('39 archived masks reconciled. Two isolated sites, 37 component cuts matching 48 terminal masks.')

print('Zero-neighbor certificate terminals:',len(isolated),'with unfixed columns:',sum(i>0 for i in isolated))
for m,t in tags.items():
    def degree(z):
        return sum((m>>(z^(1<<j)))&1 for j in range(6))
    if t<64:
        print('Singleton donor',m,'isolated site',t,'endpoints',[z for z in range(64) if (m>>z)&1 and degree(z)==1])
    else:
        assert sorted(sum((m>>i)&(m>>(i^(1<<j)))&1 for i in range(64))//2 for j in range(6))[0] in (0,2)
print('Masks using no edge on at least one axis:',sum(any(all(not ((m>>i)&(m>>(i^(1<<j)))&1) for i in range(64)) for j in range(6)) for m,t in tags.items() if t>=64))
