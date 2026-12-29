#!/usr/bin/env python3
"""Python mirror of Coverage.ok on the emitted drafts. Not a Lean check."""
import re
from pathlib import Path
HERE=Path(__file__).resolve().parent
adj=lambda a,b:(a^b) in (1,2,4,8,16,32)
odd=lambda x:bin(x).count("1")%2
near=lambda s,x:any(adj(y,x) for y in s)
cnt=lambda s:sum(near(s,x) for x in range(64))
ov=lambda a,b:sum(adj(a,x) and adj(b,x) for x in range(64))
ax=lambda m,i:((m>>(3*i))&7)%6
def act(m,z):
    r,_,u=m
    return sum((((u>>ax(r,j))&1)^((z>>ax(r,j))&1))<<j for j in range(6))
for f in sorted(HERE.glob("UNVERIFIED_*.lean")):
    t=f.read_text()
    sec=t[t.index("namespace Coverage"):t.index("theorem baseLt")]
    def block(name):
        i=sec.index("def "+name+" ")
        j=sec.find("\ndef ",i+1)
        return sec[i:j if j>0 else None]
    base=[int(x) for x in re.findall(r"\d+",block("base").split(":=")[1])]
    maps=[tuple(map(int,m)) for m in re.findall(r"\((\d+), (\d+), (\d+)\)",block("maps"))]
    rows=[tuple(map(int,m)) for m in re.findall(r"\((\d+), (\d+), (\d+)\)",block("rows"))]
    tg=[[int(x) for x in m.split(", ")] for m in re.findall(r"\[([\d, ]+)\]",block("targets"))]
    assert len(rows)==64
    n=0
    for x in range(64):
        if x in base or near(base,x): continue
        k,a,b=rows[x]; n+=1
        if k==0: assert a in base and b in base and not(odd(a) or odd(b) or odd(x)) and cnt([a,b,x])>15
        elif k==1: assert a in base and b in base and a!=b and ov(a,b) and ov(a,x) and ov(b,x)
        elif k==2:
            m=maps[a]
            assert all(ax(m[1],ax(m[0],i))==i and ax(m[0],ax(m[1],i))==i for i in range(6))
            img={act(m,z) for z in [x]+base}
            assert all(y in img for y in tg[b])
        else: raise AssertionError(x)
    assert "sorry" not in t and "native_decide" not in t
    print(f.name[-7:], "rows ok", n, "bytes", f.stat().st_size)
