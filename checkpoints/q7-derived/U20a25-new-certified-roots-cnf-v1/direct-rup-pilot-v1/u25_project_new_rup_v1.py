#!/usr/bin/env python3
"""Project the independently verified NEW U20a25 LRAT, not a solver.
Only restrict exact clauses and existing hints. Trim proof graph and allocate liveness slots.
"""
import gzip,zipfile,collections,time,pathlib,json,hashlib,heapq,sys
src=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);assign=list(map(int,sys.argv[3:]))
assert hashlib.sha256(src.read_bytes()).hexdigest()=="0fa7eb51212744949908cac998dfabbf064a4f2e0bb038d226580cf237d200ae"
z=zipfile.ZipFile(src);assert z.testzip() is None
def bit(x):return 2*abs(x)+(x<0)
def mask(xs):return sum(1<<bit(x) for x in xs)
def swap(m):
    o=0
    while m:
        q=m&-m;i=q.bit_length()-1;o|=1<<(i^1);m^=q
    return o
def pack(m):
    bits=[]
    while m:q=m&-m;bits.append(q.bit_length()-1);m^=q
    assert len(bits)<=64 and all(0<i<8192 for i in bits)
    p=sum(i<<(13*j) for j,i in enumerate(bits))
    back=0;v=p
    while v:back|=1<<(v%8192);v//=8192
    assert back==sum(1<<i for i in bits)
    return p
roots=[mask(map(int,l.split()[:-1])) for l in z.read("U20a25-NEW-certified-roots.cnf").decode().splitlines()[1:]]
assert len(roots)==3573 and len(set(abs(x) for x in assign))==len(assign) and all(1<=abs(x)<=128 for x in assign)
true0=mask(assign);false0=swap(true0);assert not true0&false0
live={i+1:(None if m&true0 else m&~false0) for i,m in enumerate(roots)}
keep={};cnt=collections.Counter();start=time.monotonic()
hash=hashlib.sha256()
for line in gzip.GzipFile(fileobj=z.open("U20a25-NEW.lrat.gz")):
    hash.update(line);a=line.split()
    if not a:continue
    if a[1]==b"d":
        for x in map(int,a[2:-1]):del live[x]
        continue
    ix=int(a[0]);j=a.index(b"0",1);orig=mask(map(int,a[1:j]));hh=list(map(int,a[j+1:-1]));assert all(x>0 for x in hh)
    if orig&true0:live[ix]=None;cnt["satisfied"]+=1;continue
    c=orig&~false0;false=c;true=swap(c);hints=[h for h in hh if live[h] is not None];used=[];conf=False
    while hints:
        pending=[];changed=False
        for h in hints:
            m=live[h]
            if m&true:continue
            op=m&~(false|true)
            if not op:used.append(h);conf=True;break
            if op&(op-1):pending.append(h);continue
            used.append(h);true|=op;false|=1<<((op.bit_length()-1)^1);changed=True
        if conf:break
        assert changed,(assign,ix,pending);hints=pending;cnt["resweep"]+=1
    assert conf
    keep[ix]=(c,used);live[ix]=c;cnt["added"]+=1
assert hash.hexdigest()=="123eb06b623722ee41c7ae1bb800ea4de56c86d3ec3e260b9e279dc9e4251555"
need=set();stack=[115227]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in keep:stack.extend(keep[i][1])
nodes=sorted(i for i in need if i in keep);rids=sorted(i for i in need if i not in keep)
assert keep[nodes[-1]][0]==0
# Keep exactly the last use of each clause; no overwrite while referenced.
use=collections.Counter(h for n in nodes for h in keep[n][1]);slot={i:j for j,i in enumerate(rids)}
slots={j:(roots[i-1]&~false0) for i,j in slot.items()};free=[];high=len(rids)
root_data=[dict(id=i,slot=j,orig_mask=hex(roots[i-1]),mask=hex(slots[j]),packed=pack(slots[j])) for i,j in slot.items()]
steps=[];maxslot=max(slots)
for n in nodes:
    c,hints=keep[n];hs=[slot[h] for h in hints]
    # Independently check actual allocated bank and exact mask values.
    f=c;t=swap(c)
    for j,k in enumerate(hs):
        m=slots[k];op=m&~f
        if j+1==len(hs):assert op==0
        else:
            assert op and not op&(op-1) and not m&t
            t|=op;f|=1<<((op.bit_length()-1)^1)
    code=sum(k<<(15*j) for j,k in enumerate(hs))
    x=code
    for k in hs:assert x%32768==k;x//=32768
    assert x==0
    for h in hints:
        use[h]-=1
        if not use[h]:heapq.heappush(free,slot.pop(h))
    if free:k=heapq.heappop(free)
    else:k=high;high+=1
    slot[n]=k;slots[k]=c;maxslot=max(maxslot,k)
    steps.append(dict(id=n,slot=k,word=pack(c),count=len(hs),code=code))
assert slots[steps[-1]["slot"]]==0 and maxslot<32768
out.mkdir(exist_ok=False)
(out/"roots.json").write_text(json.dumps(root_data)+"\n")
(out/"steps.json").write_text(json.dumps(steps)+"\n")
m=dict(input_sha256=hash.hexdigest(),assign=assign,root_count=len(rids),adds=len(nodes),hints=sum(x["count"] for x in steps),maxslot=maxslot,final_slot=steps[-1]["slot"],false_mask=hex(false0),elapsed=time.monotonic()-start,projection_stats=cnt)
(out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
print(json.dumps(m));print("ROOT_IDS",json.dumps(rids))
